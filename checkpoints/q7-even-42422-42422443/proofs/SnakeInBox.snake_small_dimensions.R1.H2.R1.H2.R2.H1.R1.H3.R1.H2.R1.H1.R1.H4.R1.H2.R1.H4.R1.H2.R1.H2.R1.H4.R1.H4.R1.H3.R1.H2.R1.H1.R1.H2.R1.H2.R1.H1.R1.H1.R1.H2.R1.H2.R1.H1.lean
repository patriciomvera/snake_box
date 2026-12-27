import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s18921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298167905236374257692) (lf 90117) (lf 90117)) (node (lf 133603213598867) (lf 1044946171204288524) (lf 133603213598867) (lf 133603213598867)) (lf 1153045214564942032) (lf 3424585)) (node (node (lf 1140973575) (lf 1135009369000837178) (lf 1140973575) (lf 1140973575)) (node (lf 96718788228421268288176160) (lf 120960238452784) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1990771) (lf 79169938022416)) (node (node (lf 31337759285257) (lf 9150593980134220103758) (lf 31337759285257) (lf 31337759285257)) (node (lf 131405666967755) (lf 127558113624156) (lf 131405666967755) (lf 131405666967755)) (lf 8389615675) (lf 7822239221555506102288)) (node (node (lf 4362346513) (lf 14093639762) (lf 4362346513) (lf 4362346513)) (lf 1794139) (lf 3293449) (lf 5100863512))) (node (node (node (lf 2483101701) (lf 9298023799943902789678) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407757334) (lf 107762072190996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852597349) (lf 3490135)) (node (node (lf 10035244966473436872716) (lf 927847081589702720) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1613893) (lf 111063023042616) (lf 1613893) (lf 1613893)) (lf 68727597867093) (lf 954870336271843392)) (node (node (lf 14698111123) (lf 13960208396) (lf 14698111123) (lf 14698111123)) (lf 102158438020456222141603906) (lf 17249050869) (lf 954842291477479440)) (node (node (lf 1315106069256880132) (lf 9002677715489687502856) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 53332555817037) (lf 3490073) (lf 7084333436405832597532))) (node (node (node (lf 10134560903) (lf 837769591081353270) (lf 10134560903) (lf 10134560903)) (node (lf 16711622839) (lf 491556) (lf 16711622839) (lf 16711622839)) (lf 16040927463) (lf 3342691)) (node (node (lf 14161191059) (lf 117653516157000) (lf 14161191059) (lf 14161191059)) (node (lf 127008023109831) (lf 15570108476) (lf 127008023109831) (lf 127008023109831)) (lf 16980549861) (lf 1135023667417153620)) (node (node (lf 87971467575444) (lf 108864469516336) (lf 87971467575444) (lf 87971467575444)) (lf 51132995624981) (lf 2056439) (lf 864776894657298456)) (node (node (lf 12349390984) (lf 111059801817096) (lf 12349390984) (lf 12349390984)) (lf 68725718491165) (lf 3162407) (lf 7822257242551085383708))) (node (node (node (lf 1138699) (lf 954863182198439990) (lf 1138699) (lf 1138699)) (node (lf 68723839311931) (lf 882806686598234160) (lf 68723839311931) (lf 68723839311931)) (lf 136355080093924) (lf 3449251)) (node (node (lf 117108525670533) (lf 1135030259721961544) (lf 117108525670533) (lf 117108525670533)) (node (lf 99739700883462732043010058) (lf 1044949476047650886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 702640711539064848)) (node (node (lf 1269911) (lf 990899676537126980) (lf 1269911) (lf 1269911)) (lf 134704470204565) (lf 1056865) (lf 100060658843672)) (node (node (lf 16040452239) (lf 4026925068) (lf 16040452239) (lf 16040452239)) (lf 1135030266232471708) (lf 3522875) (lf 927827290380402716)))) (node (node (node (node (lf 1204357) (lf 819750794793762862) (lf 1204357) (lf 1204357)) (node (lf 16443138197) (lf 14764703756) (lf 16443138197) (lf 16443138197)) (lf 1153045214564843680) (lf 3391821)) (node (node (lf 9731956875) (lf 1135009369000869946) (lf 9731956875) (lf 9731956875)) (node (lf 1153027620231119008) (lf 1098993765584617520) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577896691) (lf 954870333855924252)) (node (node (lf 10330428896601853558792) (lf 9150593986731289870426) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8191291231262545068174) (lf 16980598971) (lf 7084387473004291375120)) (node (node (lf 12953329821) (lf 14764728412) (lf 12953329821) (lf 12953329821)) (lf 138003542139091) (lf 3326221) (lf 136347495497752))) (node (node (node (lf 4630618117) (lf 1116988373153153070) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925142) (lf 120956211920916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564517) (lf 3473755)) (node (node (lf 87970662170760) (lf 1116998268757835840) (lf 87970662170760) (lf 87970662170760)) (node (lf 97926681115941660810297348) (lf 115461069619256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104933028083) (lf 1135014321366990912)) (node (node (lf 1286173) (lf 81370236092436) (lf 1286173) (lf 1286173)) (lf 120410953392339) (lf 1056891) (lf 927820693310636048)) (node (node (lf 10847144912192639614982) (lf 114358336487432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 51133398294557) (lf 3522845) (lf 8264925057125391384604))) (node (node (node (lf 13355835527) (lf 864791189114060854) (lf 13355835527) (lf 13355835527)) (node (lf 16711688377) (lf 13288128548) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 3375473)) (node (node (lf 14161240211) (lf 138546787221576) (lf 14161240211) (lf 14161240211)) (node (lf 1035941177349128326) (lf 936859786321412164) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 837748699420622864)) (node (node (lf 120956816408724) (lf 12819251250) (lf 120956816408724) (lf 120956816408724)) (lf 64327672045637) (lf 2023615) (lf 1008892084880637976)) (node (node (lf 15570763912) (lf 115457848393736) (lf 15570763912) (lf 15570763912)) (lf 139103322218715) (lf 3162419) (lf 864776895462899740))) (node (node (node (lf 13624270987) (lf 9150593966940080570422) (lf 13624270987) (lf 13624270987)) (node (lf 516155) (lf 491568) (lf 516155) (lf 516155)) (lf 909419) (lf 3375485)) (node (node (lf 1237015) (lf 1008922871206674508) (lf 1237015) (lf 1237015)) (node (lf 981897982089117834) (lf 990906280787542090) (lf 981897982089117834) (lf 981897982089117834)) (lf 13872528070710259417144) (lf 6715398548333900709904)) (node (node (lf 1237135) (lf 909835989198389318) (lf 1237135) (lf 1237135)) (lf 1098995421161226388) (lf 17249050849) (lf 864793387331960856)) (node (node (lf 4362477585) (lf 393228) (lf 4362477585) (lf 4362477585)) (lf 778319) (lf 3440961) (lf 1008892084881031196)))) (node (node (node (node (lf 1597575) (lf 837765193034842158) (lf 1597575) (lf 1597575)) (node (lf 134152768077972) (lf 81367887380500) (lf 134152768077972) (lf 134152768077972)) (lf 1892581) (lf 3490127)) (node (node (lf 11745222795) (lf 9298276008120105762874) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 101167015591986) (lf 565315) (lf 565315)) (lf 16577880275) (lf 878307492667850806)) (node (node (lf 3959660571) (lf 12818907144) (lf 3959660571) (lf 3959660571)) (lf 123709085573265) (lf 2072701) (lf 864770298393133072)) (node (node (lf 15101075617) (lf 16375513183) (lf 15101075617) (lf 15101075617)) (lf 138003407855771) (lf 3522833) (lf 136347495530520))) (node (node (node (lf 10000343173) (lf 1116988373153185838) (lf 10000343173) (lf 10000343173)) (node (lf 35737953558553) (lf 4026925092) (lf 35737953558553) (lf 35737953558553)) (lf 15638241477) (lf 3375457)) (node (node (lf 114359947894920) (lf 9150539929242110165056) (lf 114359947894920) (lf 114359947894920)) (node (lf 125357547602052) (lf 114362363183164) (lf 125357547602052) (lf 125357547602052)) (lf 16443662549) (lf 117660831105096)) (node (node (lf 51131384569877) (lf 6375833636) (lf 51131384569877) (lf 51131384569877)) (lf 8929206034056162730178) (lf 974943) (lf 1116971880478769168)) (node (node (lf 12282290311) (lf 9127297032) (lf 12282290311) (lf 12282290311)) (lf 68725987057749) (lf 3490079) (lf 819740899189112860))) (node (node (node (lf 7305658333200028598407) (lf 9150449851752004452406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11584834534455804051482) (lf 14093533220) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15503777959) (lf 3506545)) (node (node (lf 15944596496389) (lf 1117009263874179144) (lf 15944596496389) (lf 15944596496389)) (node (lf 40136939708425) (lf 1044949475913433156) (lf 40136939708425) (lf 40136939708425)) (lf 16712130775) (lf 954842291477086224)) (node (node (lf 221207) (lf 12348809272) (lf 221207) (lf 221207)) (lf 121510330785989) (lf 2105473) (lf 864786790262095896)) (node (node (lf 12550791307) (lf 134149546344456) (lf 12550791307) (lf 12550791307)) (lf 139103053766813) (lf 3506487) (lf 85767007830044))) (node (node (node (lf 42333143965709) (lf 7822284280641524072506) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564859) (lf 13153894448) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 3359103)) (node (node (lf 5838921751) (lf 1135026961187029068) (lf 5838921751) (lf 5838921751)) (node (lf 42336231399437) (lf 134153975529546) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315284712) (lf 7822203192758487072784)) (node (node (lf 1318945) (lf 13556768842) (lf 1318945) (lf 1318945)) (lf 12618104422856248573974) (lf 17248821441) (lf 1135009369000722456)) (node (node (lf 11289920815357025861650) (lf 12348489740) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1827023) (lf 3547567) (lf 8043735265026314502172)))) (node (node (node (node (lf 873778601320824964) (lf 864786791067549742) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772796967) (lf 1098959680723877908) (lf 31339772796967) (lf 31339772796967)) (lf 1892547) (lf 3342675)) (node (node (lf 26939175854093) (lf 981890277923422272) (lf 26939175854093) (lf 26939175854093)) (node (lf 1614019) (lf 936856486981173304) (lf 1614019) (lf 1614019)) (lf 16309182643) (lf 107215269199936)) (node (node (lf 10537361547) (lf 81370235961356) (lf 10537361547) (lf 10537361547)) (lf 123159329751184) (lf 14020102025498824769596) (lf 8265006115321614434320)) (node (node (lf 417827) (lf 1098953083653816328) (lf 417827) (lf 417827)) (lf 9224371956933029609626) (lf 3375385) (lf 1117009263874179096))) (node (node (node (lf 1105927) (lf 9150593962542034059310) (lf 1105927) (lf 1105927)) (node (lf 1405189058732695606) (lf 134148203610148) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1892455) (lf 3490145)) (node (node (lf 5570453523) (lf 9298167925027583557696) (lf 5570453523) (lf 5570453523)) (node (lf 98531217821735768226848834) (lf 1703996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 136905641205973) (lf 138551552344136)) (node (node (lf 85837127663781805736280084) (lf 1564708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8929206034056095482002) (lf 2105591) (lf 9298167898639304491024)) (node (node (lf 12416508041) (lf 107761266884616) (lf 12416508041) (lf 12416508041)) (lf 68725987057693) (lf 3227941) (lf 9150404801462079504412))) (node (node (node (lf 9740205143286557491204) (lf 963870381587365942) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824091) (lf 101166210285606) (lf 12550824091) (lf 12550824091)) (lf 8121032777) (lf 3342709)) (node (node (lf 10537312403) (lf 1117010363385823304) (lf 10537312403) (lf 10537312403)) (node (lf 1477237857281671176) (lf 134153572876356) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16577781975) (lf 6420169578360718196752)) (node (node (lf 1319067) (lf 909834883244310596) (lf 1319067) (lf 1319067)) (lf 134704470319253) (lf 8658067521) (lf 1008901980485435416)) (node (node (lf 91277957943850287122137102) (lf 101158828146700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 139103053717661) (lf 3391803) (lf 981870486714122268))) (node (node (node (lf 9887797112474035109892) (lf 102259682246714) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35738222010417) (lf 13288128560) (lf 35738222010417) (lf 35738222010417)) (lf 202318730346600) (lf 13086818339)) (node (node (lf 14429642887) (lf 8265096221399022469198) (lf 14429642887) (lf 14429642887)) (node (lf 1695823) (lf 16376266868) (lf 1695823) (lf 1695823)) (lf 1153058410315186360) (lf 6863008529720864587792)) (node (node (lf 6509830173) (lf 1704031) (lf 6509830173) (lf 6509830173)) (lf 999917328870719638) (lf 3219847) (lf 954868679756480536)) (node (node (lf 12550824083) (lf 13153894412) (lf 12550824083) (lf 12550824083)) (lf 12987084341976450695200) (lf 3342661) (lf 9150548916650155622428))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298275991627431346204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376620322962) (lf 1703948) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1013431976714698912) (lf 3457353)) (node (node (lf 3154255887) (lf 954865381221695546) (lf 3154255887) (lf 3154255887)) (node (lf 96718788228421268019740704) (lf 127557308317744) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7852679251) (lf 13086818328)) (node (node (lf 84626873552489231146975240) (lf 8265105231896812109908) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 114912858300559) (lf 134155183489116) (lf 114912858300559) (lf 114912858300559)) (lf 8255135803) (lf 8264961079325340647440)) (node (node (lf 6509830161) (lf 990907379560972370) (lf 6509830161) (lf 6509830161)) (lf 51133398278219) (lf 3178765) (lf 116553870278680))) (node (node (node (lf 4630585349) (lf 95662612480046) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 13959856148) (lf 100617327796375) (lf 100617327796375)) (lf 7047258181) (lf 3539287)) (node (node (lf 10035244966473436872712) (lf 954868679756578880) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 46734412161093) (lf 13960151096) (lf 46734412161093) (lf 46734412161093)) (lf 13724936103172250681444) (lf 963877535526600768)) (node (node (lf 12550627467) (lf 1564684) (lf 12550627467) (lf 12550627467)) (lf 102157552558725185994768402) (lf 17249050845) (lf 1008885487811231760)) (node (node (lf 1315106069256880132) (lf 882780298319003656) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 68725987057755) (lf 3375389) (lf 783712101901647900))) (node (node (node (lf 11208302727) (lf 837769591349788726) (lf 11208302727) (lf 11208302727)) (node (lf 12953526455) (lf 114362363183140) (lf 12953526455) (lf 12953526455)) (lf 16577798375) (lf 3178857)) (node (node (lf 12013723795) (lf 119852807848008) (lf 12013723795) (lf 12013723795)) (node (lf 118211393151111) (lf 16375513148) (lf 118211393151111) (lf 118211393151111)) (lf 16980549845) (lf 702640708586242064)) (node (node (lf 990879889489084564) (lf 13960208432) (lf 990879889489084564) (lf 990879889489084564)) (lf 64327135158341) (lf 2056431) (lf 85766739034136)) (node (node (lf 15570763942) (lf 13959757832) (lf 15570763942) (lf 15570763942)) (lf 105180088500219139439820828) (lf 3359023) (lf 8264979100320919928860))) (node (node (node (lf 1006739467) (lf 1116992771199696950) (lf 1006739467) (lf 1006739467)) (node (lf 68723570860061) (lf 114361557778480) (lf 68723570860061) (lf 68723570860061)) (lf 2072805) (lf 3506553)) (node (node (lf 14295474325) (lf 1135043453861691464) (lf 14295474325) (lf 14295474325)) (node (lf 99740291233316286277107722) (lf 120959567364166) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 66528440295481) (lf 702640711807500304)) (node (node (lf 1269903) (lf 1044942878508122180) (lf 1269903) (lf 1269903)) (lf 1098999269653364932) (lf 1056833) (lf 927841584031383576)) (node (node (lf 1071961176664227982) (lf 107756703318028) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 794719) (lf 3350935) (lf 954848888547278876)))) (node (node (node (node (lf 1597573) (lf 8264961095818015064110) (lf 1597573) (lf 1597573)) (node (lf 16443187349) (lf 15570108428) (lf 16443187349) (lf 16443187349)) (lf 876645) (lf 3359055)) (node (node (lf 9731956871) (lf 9298113878533520130106) (lf 9731956871) (lf 9731956871)) (node (lf 140750441922720) (lf 14764703792) (lf 140750441922720) (lf 140750441922720)) (lf 16846332147) (lf 1008913529384468508)) (node (node (lf 10330428900450345598984) (lf 9298276025712291807322) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8781650092566125297806) (lf 16846315739) (lf 837748700360425488)) (node (node (lf 15100813469) (lf 15570821224) (lf 15100813469) (lf 15100813469)) (lf 121510733439131) (lf 3375377) (lf 138546787188760))) (node (node (node (lf 2483200005) (lf 1135002771931070510) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651826838) (lf 134150351650836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6778560549) (lf 3178845)) (node (node (lf 114358941237384) (lf 1135012667535753280) (lf 114358941237384) (lf 114358941237384)) (node (lf 97926681115943859833552900) (lf 120958627840056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712114419) (lf 13086851144)) (node (node (lf 33537319477269) (lf 12819005460) (lf 33537319477269) (lf 33537319477269)) (lf 120410819158163) (lf 1007735) (lf 954842291477512208)) (node (node (lf 12282355879) (lf 9127198728) (lf 12282355879) (lf 12282355879)) (lf 51133398229021) (lf 3359007) (lf 9150368772665060474908))) (node (node (node (lf 11208417415) (lf 7600923349557583544374) (lf 11208417415) (lf 11208417415)) (node (lf 2039993) (lf 114362765885476) (lf 2039993) (lf 2039993)) (lf 16040911015) (lf 3441009)) (node (node (lf 14161436819) (lf 1008919572671742024) (lf 14161436819) (lf 14161436819)) (node (lf 1035945575395639430) (lf 111063828348996) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986667575) (lf 864770297587499024)) (node (node (lf 120957017759892) (lf 882806688410271800) (lf 120957017759892) (lf 120957017759892)) (lf 51132995510293) (lf 1958111) (lf 1116978477548142616)) (node (node (lf 1532079) (lf 9002956938666584981512) (lf 1532079) (lf 1532079)) (lf 123709890977949) (lf 3326259) (lf 7822284264148849655836))) (node (node (node (lf 1269899) (lf 9298167919530025418806) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 120952453562416) (lf 516151) (lf 516151)) (lf 909391) (lf 3391869)) (node (node (lf 3691192343) (lf 1117009263874179148) (lf 3691192343) (lf 3691192343)) (node (lf 113263322349706) (lf 115462277578826) (lf 113263322349706) (lf 113263322349706)) (lf 136905775456441) (lf 6862972500923845558288)) (node (node (lf 1564823) (lf 13289119814) (lf 1564823) (lf 1564823)) (lf 1098999269653250196) (lf 17249050817) (lf 102259413696536)) (node (node (lf 1369129474381430800) (lf 120952453464076) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1843423) (lf 3473729) (lf 1116978477548535836)))) (node (node (node (node (lf 1204363) (lf 837765193303277614) (lf 1204363) (lf 1204363)) (node (lf 16376021140) (lf 114359141793812) (lf 16376021140) (lf 16376021140)) (lf 1990885) (lf 3162451)) (node (node (lf 11745222791) (lf 105558217130048) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 936856486578520114) (lf 581699) (lf 581699)) (lf 16577880243) (lf 107214598111286)) (node (node (lf 6107144219) (lf 9127583752) (lf 6107144219) (lf 6107144219)) (lf 15034097870) (lf 68727329235005) (lf 7822284257551779889168)) (node (node (lf 1008911880453062800) (lf 74769206706184) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9224371956933029675210) (lf 3277077) (lf 1008919572671741976))) (node (node (node (lf 13221568645) (lf 1135002771931103278) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023607) (lf 107756703318052) (lf 66524816023607) (lf 66524816023607)) (lf 2007269) (lf 3408225)) (node (node (lf 1204243) (lf 9298113881832055013440) (lf 1204243) (lf 1204243)) (node (lf 1026937276495052932) (lf 13153894460) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104933028069) (lf 119859854393416)) (node (node (lf 51131384569869) (lf 107764957872164) (lf 51131384569869) (lf 51131384569869)) (lf 8043744303020015894674) (lf 909407) (lf 1134986279256686608)) (node (node (lf 15503646887) (lf 7305793433487435923464) (lf 15503646887) (lf 15503646887)) (lf 53332555767837) (lf 3522847) (lf 7822239228152575868956))) (node (node (node (lf 1122313) (lf 9298023804341949300790) (lf 1122313) (lf 1122313)) (node (lf 11585104751533025091634) (lf 14764703780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9076870068535266164902) (lf 3539313)) (node (node (lf 46731190542357) (lf 1135023662652096584) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259986953) (lf 115461874925636) (lf 57729259986953) (lf 57729259986953)) (lf 16712130743) (lf 1008885487810838544)) (node (node (lf 221199) (lf 107758515421244) (lf 221199) (lf 221199)) (lf 134705007206611) (lf 8658067577) (lf 95662343831576)) (node (node (lf 12483674250) (lf 81367081844748) (lf 12483674250) (lf 12483674250)) (lf 139103322218709) (lf 3522871) (lf 927827290380369948))) (node (node (node (lf 9887580933094851559428) (lf 8043645209526441345082) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564855) (lf 990899676335603760) (lf 1564855) (lf 1564855)) (lf 16040911023) (lf 3383707)) (node (node (lf 12282159251) (lf 1117015860944044108) (lf 12282159251) (lf 12282159251)) (node (lf 51132458688525) (lf 14094565458) (lf 51132458688525) (lf 51132458688525)) (lf 9445854497302812360888) (lf 8264925050528321617936)) (node (node (lf 2214830105) (lf 990902981514461258) (lf 2214830105) (lf 2214830105)) (lf 135804116164807) (lf 1157563659344150720) (lf 105557948629016)) (node (node (lf 12550856883) (lf 13959135244) (lf 12550856883) (lf 12550856883)) (lf 1843297) (lf 3178821) (lf 8265096193911231774748)))) (node (node (node (node (lf 1089541) (lf 7822284274044454305838) (lf 1089541) (lf 1089541)) (node (lf 30239992635415) (lf 101165002326036) (lf 30239992635415) (lf 30239992635415)) (lf 1990851) (lf 3359063)) (node (node (lf 26939175854089) (lf 1008911876090298432) (lf 26939175854089) (lf 26939175854089)) (node (lf 1630403) (lf 107764488110136) (lf 1630403) (lf 1630403)) (lf 9224480056519836713138) (lf 105558217089088)) (node (node (lf 12550643867) (lf 6375637004) (lf 12550643867) (lf 12550643867)) (lf 15034097808) (lf 16980599029) (lf 9150449830861283524624)) (node (node (lf 160531180961796) (lf 7231790284410349322248) (lf 160531180961796) (lf 160531180961796)) (lf 9224371956382669815962) (lf 3408153) (lf 1135023662652096536))) (node (node (node (lf 4764803079) (lf 9298167915131978907694) (lf 4764803079) (lf 4764803079)) (node (lf 1405189058732695576) (lf 11945787428) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 7047274567) (lf 3514795)) (node (node (lf 10134659219) (lf 9298276011418640646208) (lf 10134659219) (lf 10134659219)) (node (lf 98531217785703672605851654) (lf 120960238452796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114405) (lf 116561319460940)) (node (node (lf 85837127663781805736280076) (lf 127556167467044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1744981) (lf 2105583) (lf 783712100156669976)) (node (node (lf 15637880999) (lf 9002893888271801679880) (lf 15637880999) (lf 15637880999)) (lf 68725718556749) (lf 3260709) (lf 9297978754052024352796))) (node (node (node (lf 9731907719) (lf 1008906378532159542) (lf 9731907719) (lf 9731907719)) (node (lf 16845856947) (lf 936856485773213734) (lf 16845856947) (lf 16845856947)) (lf 13282196222757368004680) (lf 3252619)) (node (node (lf 117108525670547) (lf 1008926169741606984) (lf 117108525670547) (lf 117108525670547)) (node (lf 50033081294923) (lf 111063962566726) (lf 50033081294923) (lf 50033081294923)) (lf 16577781943) (lf 6715317483540607893520)) (node (node (lf 1319063) (lf 945863680263340100) (lf 1319063) (lf 1319063)) (lf 134705007206597) (lf 1056889) (lf 1116988373152940056)) (node (node (lf 11142328850567594819598) (lf 107756703219724) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1008927827197329564) (lf 3440955) (lf 1008892084880998428))) (node (node (node (lf 9887797112474236461060) (lf 954865381221662778) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 70922862567473) (lf 13556596784) (lf 70922862567473) (lf 70922862567473)) (lf 1657395038999347248) (lf 878297594512916496)) (node (node (lf 14429905047) (lf 9150539936938691559502) (lf 14429905047) (lf 14429905047)) (node (lf 12322920488879339945998) (lf 1044956073788506204) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1153058410180968632) (lf 7084369458605781860368)) (node (node (lf 2214797329) (lf 1827024) (lf 2214797329) (lf 2214797329)) (lf 1108007568553951382) (lf 3293443) (lf 1008911876090232856)) (node (node (lf 16308986035) (lf 13288128524) (lf 16308986035) (lf 16308986035)) (lf 1585337444088922144) (lf 3162439) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 1106053) (lf 7084369475098456277038) (lf 1106053) (lf 1106053)) (node (lf 12416606357) (lf 120960238452748) (lf 12416606357) (lf 12416606357)) (lf 1153045214564941984) (lf 3162443)) (node (node (lf 5301739535) (lf 1008908577555447866) (lf 5301739535) (lf 5301739535)) (node (lf 106115624272032) (lf 134154378182704) (lf 106115624272032) (lf 106115624272032)) (lf 7852679219) (lf 878307490923020316)) (node (node (lf 10330320810210796666888) (lf 8265123246295321624660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131405666967751) (lf 134155988795496) (lf 131405666967751) (lf 131405666967751)) (lf 16980599027) (lf 9150404794865009737744)) (node (node (lf 6510092321) (lf 1098993770618060882) (lf 6510092321) (lf 6510092321)) (lf 104576584825608357357895706) (lf 3244301) (lf 117653516124184))) (node (node (node (lf 1409392645) (lf 954858784151896110) (lf 1409392645) (lf 1409392645)) (node (lf 7010591510958326464662) (lf 990906277163663380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258149) (lf 3359067)) (node (node (lf 114908697059465) (lf 963875879145537600) (lf 114908697059465) (lf 114908697059465)) (node (lf 97926090784102505085681668) (lf 990906279579582520) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13724918087124272316500) (lf 981891934036115520)) (node (node (lf 14698111115) (lf 778252) (lf 14698111115) (lf 14698111115)) (lf 102158438002440724053245970) (lf 16980549853) (lf 1116971880478736400)) (node (node (lf 1368103) (lf 9127100424) (lf 1368103) (lf 1368103)) (lf 53332555816989) (lf 3391773) (lf 783712102170083356))) (node (node (node (lf 13355786375) (lf 9297996782744185028662) (lf 13355786375) (lf 13355786375)) (node (lf 136902151184567) (lf 13153894436) (lf 136902151184567) (lf 136902151184567)) (lf 15638257863) (lf 3211625)) (node (node (lf 14161207443) (lf 123151745384520) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575865442498) (lf 936857587298123844) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9298276040563618513108) (lf 783705503086870544)) (node (node (lf 990879889489084564) (lf 778288) (lf 990879889489084564) (lf 990879889489084564)) (lf 46734814781461) (lf 2056383) (lf 85767007469592)) (node (node (lf 15570616456) (lf 990906276358357000) (lf 15570616456) (lf 15570616456)) (lf 105181121531399715726983196) (lf 3211569) (lf 9150422815860589019164))) (node (node (node (lf 5033271307) (lf 9150512902146787754038) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311901) (lf 12348489776) (lf 68723839311901) (lf 68723839311901)) (lf 2064612) (lf 3187075)) (node (node (lf 14295408773) (lf 1008919572671742028) (lf 14295408773) (lf 14295408773)) (node (lf 99740291233317385788735498) (lf 127556637229126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528306077753) (lf 8264843985735028801552)) (node (node (lf 1564827) (lf 1044942872669577284) (lf 1564827) (lf 1564827)) (lf 990909030104334484) (lf 8657838145) (lf 954863182198259736)) (node (node (lf 4362477615) (lf 111055640854540) (lf 4362477615) (lf 4362477615)) (lf 778331) (lf 3375425) (lf 963856087936237596)))) (node (node (node (node (lf 1138823) (lf 9150404811357684154414) (lf 1138823) (lf 1138823)) (node (lf 12349489300) (lf 16375513100) (lf 12349489300) (lf 12349489300)) (lf 942187) (lf 3408207)) (node (node (lf 11745239183) (lf 9150566947541339553850) (lf 11745239183) (lf 11745239183)) (node (lf 1153027620231119008) (lf 15570108464) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16443662547) (lf 878307492130979886)) (node (node (lf 10330428900450345582600) (lf 9298276029010826690656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8781650092566125265038) (lf 16846315707) (lf 837748700628860944)) (node (node (lf 12953329809) (lf 15570108511) (lf 12953329809) (lf 12953329809)) (lf 138003542139083) (lf 3457297) (lf 116553870311448))) (node (node (node (lf 4630683653) (lf 954858784151928878) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 11140382756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908965) (lf 3342685)) (node (node (lf 114359947894926) (lf 7822347334334842257472) (lf 114359947894926) (lf 114359947894926)) (node (lf 125358554259650) (lf 127555697705016) (lf 125358554259650) (lf 125358554259650)) (lf 139104664576213) (lf 113262784528456)) (node (node (lf 33537050976269) (lf 9932890132) (lf 33537050976269) (lf 33537050976269)) (lf 133605361377491) (lf 1007711) (lf 963849490866470928)) (node (node (lf 11745419399) (lf 97865662087176) (lf 11745419399) (lf 11745419399)) (lf 68725718605853) (lf 3408159) (lf 7084369465202851627036))) (node (node (node (lf 13355901063) (lf 7822284278442500816950) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 13556596772) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3457393)) (node (node (lf 1220629) (lf 1117005965339246664) (lf 1220629) (lf 1220629)) (node (lf 8486466157489704943750) (lf 13960249412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130803) (lf 79169669234704)) (node (node (lf 270359) (lf 114362028589112) (lf 270359) (lf 270359)) (lf 64327672045589) (lf 1958079) (lf 1134992876326060056)) (node (node (lf 1433739) (lf 120955406614536) (lf 1433739) (lf 1433739)) (lf 139103053766869) (lf 3359031) (lf 8265006121918684200988))) (node (node (node (lf 13624369291) (lf 864793387868880954) (lf 13624369291) (lf 13624369291)) (node (lf 516143) (lf 909834881834975280) (lf 516143) (lf 516143)) (lf 909359) (lf 3416479)) (node (node (lf 5838675991) (lf 1008923970718318668) (lf 5838675991) (lf 5838675991)) (node (lf 119860392116362) (lf 120959835799626) (lf 119860392116362) (lf 119860392116362)) (lf 136905641238713) (lf 783705504831881232)) (node (node (lf 1564815) (lf 13288333382) (lf 1564815) (lf 1564815)) (lf 1761367) (lf 17249018081) (lf 102259682131992)) (node (node (lf 1466419) (lf 11945787404) (lf 1466419) (lf 1466419)) (lf 1827035) (lf 3506497) (lf 1134992876326453276)))) (node (node (node (node (lf 1597579) (lf 9150422825756193669166) (lf 1597579) (lf 1597579)) (node (lf 16376070292) (lf 9932505108) (lf 16376070292) (lf 16376070292)) (lf 1876163) (lf 3195219)) (node (node (lf 13892968591) (lf 927847081589669952) (lf 13892968591) (lf 13892968591)) (node (lf 614467) (lf 107764085456946) (lf 614467) (lf 614467)) (lf 16846315731) (lf 878307492936286266)) (node (node (lf 6107389979) (lf 990896930509520904) (lf 6107389979) (lf 6107389979)) (lf 14027440272) (lf 14020102025499227619388) (lf 7896071233846752313360)) (node (node (lf 303139) (lf 882780298318807048) (lf 303139) (lf 303139)) (lf 8191345281055680184474) (lf 3293461) (lf 1117005965339246616))) (node (node (node (lf 13221666949) (lf 9150539919346505515054) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136281) (lf 13959036964) (lf 66524279136281) (lf 66524279136281)) (lf 1876165) (lf 3440993)) (node (node (lf 3422724115) (lf 8265105220901695832128) (lf 3422724115) (lf 3422724115)) (node (lf 1026937276495052932) (lf 13288128572) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104933028053) (lf 123158389325896)) (node (node (lf 85835946946058649289785356) (lf 107758515421220) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 8929188018558074372242) (lf 115457138689183988937637950) (lf 8265105194513416765456)) (node (node (lf 100617059360903) (lf 936856483759947784) (lf 100617059360903) (lf 100617059360903)) (lf 68725987057741) (lf 3178789) (lf 7896026204447548293148))) (node (node (node (lf 40133852274697) (lf 100060658991158) (lf 40133852274697) (lf 40133852274697)) (node (lf 94905178124558541550665754) (lf 15570108452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908841) (lf 3277173)) (node (node (lf 10182981044251920580612) (lf 981902372551442504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 57729259970569) (lf 120959433146436) (lf 57729259970569) (lf 57729259970569)) (lf 16577880279) (lf 1116971880478343184)) (node (node (lf 188431) (lf 1564732) (lf 188431) (lf 188431)) (lf 121510330785941) (lf 1056893) (lf 95662612267032)) (node (node (lf 1433647) (lf 114359141564428) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 3277113) (lf 954848888547246108))) (node (node (node (lf 9887797105876965343236) (lf 8265006138411358617658) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564847) (lf 1098986069003108400) (lf 1564847) (lf 1564847)) (lf 16040714415) (lf 3441023)) (node (node (lf 14429642899) (lf 1135030259721961548) (lf 14429642899) (lf 14429642899)) (node (lf 51132458639373) (lf 14765654108) (lf 51132458639373) (lf 51132458639373)) (lf 1153058410315284664) (lf 9150368766067990708240)) (node (node (lf 2214830097) (lf 990902975072010314) (lf 2214830097) (lf 2214830097)) (lf 118211661586583) (lf 3162371) (lf 105558217064472)) (node (node (lf 12282388627) (lf 491532) (lf 12282388627) (lf 12282388627)) (lf 1585337444088922204) (lf 3260741) (lf 9298113862040845713436)))) (node (node (node (node (lf 872488965) (lf 8265006131814288850990) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855654) (lf 114359141892116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 133056343867586) (lf 3424599)) (node (node (lf 26939175837705) (lf 1116998268757803072) (lf 26939175837705) (lf 26939175837705)) (node (lf 1663171) (lf 108863999754296) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 107215269232704)) (node (node (lf 14698127515) (lf 108864469516300) (lf 14698127515) (lf 14698127515)) (lf 63227757764691) (lf 139105067245789) (lf 9298023783451228373008)) (node (node (lf 160535408844834) (lf 7748299118475156291592) (lf 160535408844834) (lf 160535408844834)) (lf 1810525) (lf 3424537) (lf 1117015860944044056))) (node (node (node (lf 4765048839) (lf 9298276001523035996206) (lf 4765048839) (lf 4765048839)) (node (lf 12953526455) (lf 114361557778468) (lf 12953526455) (lf 12953526455)) (lf 7047274535) (lf 3539297)) (node (node (lf 10403094675) (lf 113254932774984) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821732469624815622) (lf 14093533244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712114389) (lf 981901280086278228)) (node (node (lf 121506572230805) (lf 12819152934) (lf 121506572230805) (lf 121506572230805)) (lf 51132995625029) (lf 2105567) (lf 819740897712504856)) (node (node (lf 15637733513) (lf 936857583271591944) (lf 15637733513) (lf 15637733513)) (lf 51132995575837) (lf 3309861) (lf 837755297430192156))) (node (node (node (lf 9731907717) (lf 1116992771199664182) (lf 9731907717) (lf 9731907717)) (node (lf 1126004372998078618) (lf 107763280150566) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16712016103) (lf 3375481)) (node (node (lf 14295408787) (lf 1117012562409111624) (lf 14295408787) (lf 14295408787)) (node (lf 58829174317131) (lf 8117477228414757322822) (lf 58829174317131) (lf 58829174317131)) (lf 16577650871) (lf 6862891436130552741904)) (node (node (lf 1319055) (lf 13154902084) (lf 1319055) (lf 1319055)) (lf 121510330671253) (lf 8658034785) (lf 864791188308672536)) (node (node (lf 11745419407) (lf 13958938636) (lf 11745419407) (lf 11745419407)) (lf 1135030266232520860) (lf 3473723) (lf 1116978477548503068))) (node (node (node (lf 1171471) (lf 1008908577555415098) (lf 1171471) (lf 1171471)) (node (lf 70922862534705) (lf 990902974870536240) (lf 70922862534705) (lf 70922862534705)) (lf 202318730346544) (lf 878307490117713936)) (node (node (lf 963870385950048390) (lf 8265105228598277226574) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12322920488879339913230) (lf 120960372670546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8389615723) (lf 819734301850910736)) (node (node (lf 4362346521) (lf 134154378797172) (lf 4362346521) (lf 4362346521)) (lf 1108007568553853078) (lf 3318163) (lf 1116998268757737496)) (node (node (lf 16308920467) (lf 114362765885452) (lf 16308920467) (lf 16308920467)) (lf 141302345474257) (lf 3211591) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 1138821) (lf 819750794525327406) (lf 1138821) (lf 1138821)) (node (lf 16443187379) (lf 14093533196) (lf 16443187379) (lf 16443187379)) (lf 9445746397716005126304) (lf 3244363)) (node (node (lf 5301985295) (lf 1116994970222952506) (lf 5301985295) (lf 5301985295)) (node (lf 140750441922744) (lf 14093533232) (lf 140750441922744) (lf 140750441922744)) (lf 7718199347) (lf 107212853280796)) (node (node (lf 10330428900450345598996) (lf 8265123247394833252438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 114912858267791) (lf 16980599003) (lf 9297978747454954586128)) (node (node (lf 10805813393) (lf 14765514844) (lf 10805813393) (lf 10805813393)) (lf 121510733439179) (lf 3293453) (lf 123151745351704))) (node (node (node (lf 2483134469) (lf 1008901980485648430) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651925158) (lf 115458653700116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564549) (lf 3391835)) (node (node (lf 114909770817673) (lf 1008911876090331200) (lf 114909770817673) (lf 114909770817673)) (node (lf 97926681079912863791333380) (lf 1044949475108126776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13724936101522781798484) (lf 1008913531800387648)) (node (node (lf 14698373275) (lf 127550328922124) (lf 14698373275) (lf 14698373275)) (lf 102158438020455122562727954) (lf 1153060609606975708) (lf 1134986279256653840)) (node (node (lf 10847144907794593103878) (lf 91268592222216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 51133398294605) (lf 3490077) (lf 7822203199355556839452))) (node (node (node (lf 11208351879) (lf 864791188845625398) (lf 11208351879) (lf 11208351879)) (node (lf 1581241) (lf 990899676335603748) (lf 1581241) (lf 1581241)) (lf 15638257831) (lf 3285391)) (node (node (lf 12013756563) (lf 136347495530568) (lf 12013756563) (lf 12013756563)) (node (lf 963883583311200390) (lf 108864805060676) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147479) (lf 819734300642705424)) (node (node (lf 120957017759898) (lf 114362028539954) (lf 120957017759898) (lf 120957017759898)) (lf 64327135158293) (lf 2023663) (lf 954848888546885656)) (node (node (lf 127555698213000) (lf 1044949471886901256) (lf 127555698213000) (lf 127555698213000)) (lf 123709890978005) (lf 3309873) (lf 864776895194464284))) (node (node (node (lf 1171595) (lf 9150539923744552026166) (lf 1171595) (lf 1171595)) (node (lf 532543) (lf 107756703416368) (lf 532543) (lf 532543)) (lf 1957999) (lf 3219847)) (node (node (lf 954848892909928580) (lf 981901273039798348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 119860593516738) (lf 13960298570) (lf 119860593516738) (lf 119860593516738)) (lf 13872528070710259515448) (lf 9297861653864642740240)) (node (node (lf 1826971) (lf 1098986074036666436) (lf 1826971) (lf 1826971)) (lf 1098999269653364884) (lf 17249050873) (lf 1008906378532012056)) (node (node (lf 3288719377) (lf 115454224236556) (lf 3288719377) (lf 3288719377)) (lf 778327) (lf 3408193) (lf 981870486714155036)))) (node (node (node (node (lf 1204359) (lf 7084387489496965791790) (lf 1204359) (lf 1204359)) (node (lf 16376070322) (lf 9932406804) (lf 16376070322) (lf 16376070322)) (lf 106994141370981130044981282) (lf 3457359)) (node (node (lf 13892722831) (lf 9298167921729048674362) (lf 13892722831) (lf 13892722831)) (node (lf 1597507) (lf 16375513136) (lf 1597507) (lf 1597507)) (lf 16443662515) (lf 107214061240366)) (node (node (lf 1269787) (lf 74773166129160) (lf 1269787) (lf 1269787)) (lf 8781650092016033906830) (lf 16846119099) (lf 864770298124697616)) (node (node (lf 15100813457) (lf 16376127604) (lf 15100813457) (lf 15100813457)) (lf 121510733373595) (lf 3490065) (lf 123151745384472))) (node (node (node (lf 4630814725) (lf 1008901980485681198) (lf 4630814725) (lf 4630814725)) (node (lf 1515577) (lf 101158828245028) (lf 1515577) (lf 1515577)) (lf 16443580645) (lf 3318163)) (node (node (lf 936836693155233928) (lf 9150512907644345892928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 116561454579844) (lf 134152767569976) (lf 116561454579844) (lf 116561454579844)) (lf 16980549875) (lf 116561319460936)) (node (node (lf 51129237020685) (lf 990873288258060308) (lf 51129237020685) (lf 51129237020685)) (lf 133605361344659) (lf 974959) (lf 1008885487811264528)) (node (node (lf 15503581351) (lf 101164197019656) (lf 15503581351) (lf 15503581351)) (lf 53332555767885) (lf 3440927) (lf 819740898920677404))) (node (node (node (lf 13356032135) (lf 8265006136212335362102) (lf 13356032135) (lf 13356032135)) (node (lf 67624059232307) (lf 1703972) (lf 67624059232307) (lf 67624059232307)) (lf 16577781927) (lf 3482023)) (node (node (lf 15944596496403) (lf 1008922871206674504) (lf 15944596496403) (lf 15944596496403)) (node (lf 57729259987013) (lf 990906280384888900) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 79169937670160)) (node (node (lf 270351) (lf 12819300408) (lf 270351) (lf 270351)) (lf 64327135043605) (lf 9445859000902036996286) (lf 819750793317302296)) (node (node (lf 1532043) (lf 127552476479496) (lf 1532043) (lf 1532043)) (lf 121510733455517) (lf 3424567) (lf 9150449837458353291292))) (node (node (node (lf 1663115) (lf 864793388137316410) (lf 1663115) (lf 1663115)) (node (lf 1581247) (lf 114362363183152) (lf 1581247) (lf 1581247)) (lf 7449731119) (lf 3539325)) (node (node (lf 5838659603) (lf 1008926169741606988) (lf 5838659603) (lf 5838659603)) (node (lf 51132458688581) (lf 127556905664586) (lf 51132458688581) (lf 51132458688581)) (lf 141303956185273) (lf 783705505100316688)) (node (node (lf 8191210140627507527822) (lf 13557555274) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 12618104422856248672278) (lf 17249018049) (lf 954865381221548056)) (node (node (lf 11289920813158002606098) (lf 114361557778444) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1827031) (lf 3522881) (lf 8265069172313467502620)))) (node (node (node (node (lf 1597587) (lf 864786790799114286) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 990873288056373268) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3227987)) (node (node (lf 1187857) (lf 954868679756546112) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 114361557811256) (lf 680003) (lf 680003)) (lf 16846315699) (lf 107214866546746)) (node (node (lf 10537361555) (lf 1098983321566609416) (lf 10537361555) (lf 10537361555)) (lf 123159329751184) (lf 14020102025499227422780) (lf 8043645186436697161744)) (node (node (lf 319523) (lf 9126903816) (lf 319523) (lf 319523)) (lf 9224371956933029675162) (lf 3326229) (lf 1008922871206674456))) (node (node (node (lf 107762072748165) (lf 9298113871936450363438) (lf 107762072748165) (lf 107762072748165)) (node (lf 66524816023577) (lf 393252) (lf 66524816023577) (lf 66524816023577)) (lf 16443547845) (lf 3473761)) (node (node (lf 5570207763) (lf 9150593972437638709312) (lf 5570207763) (lf 5570207763)) (node (lf 47834058006599) (lf 13556596796) (lf 47834058006599) (lf 47834058006599)) (lf 16980582645) (lf 136352529055816)) (node (node (lf 85837127537679366701088780) (lf 13960208420) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8929206032956583854226) (lf 2105595) (lf 9150593946049359642640)) (node (node (lf 1035927981531652230) (lf 7748515291257270468616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332555702301) (lf 3195173) (lf 8264961085922410414108))) (node (node (node (lf 9740205138888510980100) (lf 954863182198407222) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104751533025091610) (lf 16375513124) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8121032805) (lf 3309941)) (node (node (lf 10182981046450943836164) (lf 1008923970718318664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1477237857281687560) (lf 127556503011396) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16577880247) (lf 1134986279256260624)) (node (node (lf 86441664369572614215221262) (lf 778300) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 134704470319301) (lf 8658067553) (lf 954858784151683096)) (node (node (lf 11142328850567662002190) (lf 9932275724) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 139103322218653) (lf 3359035) (lf 963856087936204828))) (node (node (node (lf 9887797112474236461066) (lf 9150449853951027707962) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1581121) (lf 114362497417264) (lf 1581121) (lf 1581121)) (lf 131407076245678) (lf 3506559)) (node (node (lf 12282159239) (lf 1135043453861691468) (lf 12282159239) (lf 12282159239)) (node (lf 1495245658989871172) (lf 15570960488) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 1121531563521933496) (lf 9297942718657935556624)) (node (node (lf 4362346525) (lf 115462681124946) (lf 4362346525) (lf 4362346525)) (lf 1108007568553951430) (lf 3187075) (lf 927847081589604376)) (node (node (lf 16308953267) (lf 114362363183116) (lf 16308953267) (lf 16308953267)) (lf 12987084341976450695200) (lf 3293509) (lf 8265105201110486532124)))) (node (node (node (node (lf 1409359877) (lf 9150449847353957941294) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 9932603412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1876069) (lf 3473751)) (node (node (lf 10035172900632860393480) (lf 1135012667535720512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1728707) (lf 936859785516105784) (lf 1728707) (lf 1728707)) (lf 66528306159701) (lf 927848738507571264)) (node (node (lf 12550627475) (lf 108858027065356) (lf 12550627475) (lf 12550627475)) (lf 47834460741651) (lf 16980599005) (lf 79169938063376)) (node (node (lf 1315106069256880132) (lf 81372987424776) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 53332555817045) (lf 3473689) (lf 1135030259721961496))) (node (node (node (lf 9597689991) (lf 7084387493895012302902) (lf 9597689991) (lf 9597689991)) (node (lf 1515703) (lf 12348489764) (lf 1515703) (lf 1515703)) (lf 6912794663) (lf 3162467)) (node (node (lf 12013707411) (lf 116553870311496) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821735768159698950) (lf 14764703804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104664461525) (lf 1008922877850550356)) (node (node (lf 121506840682645) (lf 11140849702) (lf 121506840682645) (lf 121506840682645)) (lf 64327672045651) (lf 2105535) (lf 837755296490422296)) (node (node (lf 15637880969) (lf 108860778528776) (lf 15637880969) (lf 15637880969)) (lf 68725718556701) (lf 3326245) (lf 837755297698627612))) (node (node (node (lf 79174032212100) (lf 1135007169977581622) (lf 79174032212100) (lf 79174032212100)) (node (lf 35738222026781) (lf 11945787440) (lf 35738222026781) (lf 35738222026781)) (lf 16712016101) (lf 3424633)) (node (node (lf 10537312389) (lf 1117015860944044104) (lf 10537312389) (lf 10537312389)) (node (lf 43435877294091) (lf 13960265798) (lf 43435877294091) (lf 43435877294091)) (lf 9150697582724241866934) (lf 7084252365015470014480)) (node (node (lf 1564833) (lf 13154115652) (lf 1564833) (lf 1564833)) (lf 134705007206549) (lf 8658034753) (lf 100060390408216)) (node (node (lf 16040452263) (lf 294924) (lf 16040452263) (lf 16040452263)) (lf 1135028616763703452) (lf 3506491) (lf 1134992876326420508))) (node (node (node (lf 1140973579) (lf 1116994970222919738) (lf 1140973579) (lf 1140973579)) (node (lf 96718788228421268288241696) (lf 1703984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1657395038999347248) (lf 107212047974416)) (node (node (lf 31337759301641) (lf 8265123242996786741326) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912858300615) (lf 134154512400466) (lf 114912858300615) (lf 114912858300615)) (lf 8389615707) (lf 819734302119346192)) (node (node (lf 6509830169) (lf 14094426194) (lf 6509830169) (lf 6509830169)) (lf 9076798001593970114710) (lf 3211529) (lf 1135012667535654936)) (node (node (lf 102816619585683) (lf 13556596748) (lf 102816619585683) (lf 102816619585683)) (lf 123709890896033) (lf 3375433) (lf 9150593952646429409308))))))
set_option maxRecDepth 524288 in
private def p18921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba614e82e885cf0a74173430987e20c22186c3f10619089e1398226845709cc115422d84e608b2198c29f06610ce614f833886670a7c19942cb85360b2a1bfc3ef06fd0df61f7837c86f70fbc1bd422584e60892114c27304510b2614d82c8858b0a6c16242c785360b1a175c29d05d50bb614e82ec866f0a7c19b437787de0dda1bcc3ef06f10a1e1378286850b09bc142440587d610121cdc3ed07350e5e1f68396872b0fb41ca439987da0e62201c3eb080510061f58400880f0fac2034b3987de2ce25a0c27316810d8601a83609713041c5c3c6350b3b19842ce45ad8b5a055a5c2c02d0551188631d86208b9f19842e74047808e05ba5c1c11b02810a2e0c4828a8caf165432b444f889e111c27940918126024400c42a985220aa25c0c3e30aca0fda535c3d30809285e50b8a6b025a27aa5bfcb7f068e0d0c5104b7f944e0d3c5694b7d8a0e0f442934335853e0cd25bdc17704be044409c4b79811205ba2d4c5f10b510fee1f183fa856700cc1594b778c6a197e330865e96eb0f8c0bc83b307ed0cd624c8334951304640a04a1994ea28641a28a88866b032c19a4b73853a107212ec27104b92dc6060833696df294419e8a4483a3080c0e8801896db113c225854e83df06640f74b6b868a26e25b4c1e7103d2d9e14f80c106692d96284825c910f22a43f5825f110d0a262b5828896470a7c19a45818c5e16022e1cb230b85076604181d896c7046c0a34b61830e02b20f1c27503c52d7e13781890509116e211845a96bb11cc20e42a585220a92572cae515ae0b4c5634ae585aa0b445724b5b85aa108c15445f78c5e17da2cac62f0b29165e2f18596829709bc2b8814a96b318c45abc6730b86075a5aac57103220a2a0ebc46d04da079c04181d696a702340564b4f8ad60a2a5a6c55904fd0fe61f1856107f12d2e0c6828a96932cdc2b3854e89d713ac277854e8b93073417640b18cca1722055c0b102ba02aa5a3c41d0952119210fc26b043d2a461338a909687008c15342cd8536012404a82cc967f19cc2e145a58cda169259bc50508390a36137828c955f044c1c24aa98bda18e631d86389523061414143d587d60f54202460587da09c4287854e856300d4158414b83220a320a4c14902b2052a0d0c425034117ee035841903a6047c00c457f833e15f602b85778b6e199c2bf44fb969a10d430289af147e06542fd841f034218144d78a9b05aa17ec2bb8aa1052a107c2de857d0bee2aa415344f789f614e427b45fb804228fa2bbc06f082a15dc1498a9d16920baa2bbc06f0c0a26bc20f8415147e0bac0cf85b50aee17ec5518b4f05fe0b4c54e4a1b8c8a17ca302c435153618145488a1b15552a4617a89f09437107c5ab8a3f033e16f42be85f7086a2a6c1488a1b002600342198aaf082a104459b8aa115220aa41678b4715452cde302843515362aa617889f095231054209833b06862d2a302c41f143610d454d8605168617dc2be85bd147e06545ab81a094b3025c02f4a1b94362d520cec1950339068e0ca81a294372cfc2198aaf082a2d4c2da85770c26296401889f114360bc417a834f15422aac59b82ec94b32d4c2de857d0bee2cfc51f802f052229642198aaf083e105420880191522286c1a782a9059e2a8c54e82c905fe27c41788aa0952302cc2de857d0bee16d42bb8613052210cc557841f017e03045488aa9090a0d0c19282a906da2d625a9cb53147d2cfe51f802f052206542198aaf083e2d6c0188a1b16ba2cfa5adca3f005e065452c8433155e107c20a801916b62d762fb857d0b7a06825adc291167e0aac50d834301822aa25acc41508220b3c1658a9c94b329645abca3f005e2d5621a8a9a94b32d5451f804314b2065c20f81a096ab011454e843b0b6a15dc01c85bd0afa17dc2fd8293083e10d454d89f1059e0aec15382f905e202f45504b53805e107c0cf4b518bee15f42de819e969f0be417f8a9d087600ec15d4b4189ba03ec11446058c0a01bc55046059682107c30285f70afa16f45a846058c0a10cc55746058522107c155833b06862aa43028b4f1539181600a841300260cdc1c08291083e1044030800d05920be417086050aee16d45a8c19f147d2d3e1678b4d885a2ab25a5caa9070e0cda5a4c2ff15452d1e54e82ff0591068e01381a2968b0034003805e96870a441538b41805227c259fc427005a0d3c1554b3d868e02dc06b4b3b8852068a59cc4dd01f60dea59bc381070e2aa414b8483016e0c9a59ac0d7166716ec2c9c6470b252cc607684c7165f042c596c4e91657168431d8662965305740ad81e30a8e08aa593c26b01d6132411084e90b9a19cc32e4b258a0e0e5a204c3eb081102f614e806f05d502ee05e80bb02dd0c2e1f8830a964719cc3244b218cca1812322c5770bf5190e2fd86650c850d8614c83608af315e43224b1f88622c722fec5790bf92c7614c82b086c310dc1b082b49637156c27345c18cca17022c6c6370c9e163207cc0f501f2006258cc0f701e60062145c26f05152c5e283811d072d2c562eb86730cd10a0613382809627016c02e801896232a6c19e8aa88a7b14fc29e813d027e05ba587c011083206da586c2cf05aa26fa0cfc195033d19ee33d867d03ce1a32375c1e503d21baa33dc1e503d219ea585c047009605ba584c1e503d21bd2583c18504fd) (ReplayFast.packedGroup 6 0xa4a626c0450595312e2e885a1020d128e2dd864109453126139827504de311e40282350ea1311613882730b73032c24c82028b0b16142dc4b3385a610ec01d822081ab00ac06a8b33033d310e167843b08b50a5e24380b9052d310629f854909e930fe0cf84a50c8216ea61ec033163930ee2468b7097e311b45f84c3984d214042d944978b9a1792249c497092530de2808516986b073400c4c338056066a09dc07102ea04ea618c1e3035e1072617c3110a761022616c0590aef15dc0cf4c2b824e143c1cb4c298ada13d2613c089011600622c7c58f05053096088850104a9308e1d082db15d1132e0c183fa81e3132c07881a89843063460c4c1f81da131c1b74bb784c62edc60885cf0bb530760f6849d0425306e0c68284983309242b7828c982b05fc60a4c178c6a18dc32f864d182e13a22f0c5e11719305e2978478982b0fec60885d38ba618f258ccb19003207d41144c1383f20972607c18d10d7091c142479f8f3e21ac60788e0980b08d46024c11846a03ac26481a897f70444131850117f5303e22c865493af04c409989d6981b09a4280846b0b65302e07d837e981305fc0854c07898e139a602c0eb17fd031606480c502dd1ff61da83b707421ff2601c32906ed3006071814097ff15745d8c17f17612f1e02a8bc697fb11d404a830c97cb03c45f245e78bb2179a5fdc5d704ad2fe61eb818b16c52fde0c081d70ac62cfc2f282828b9311d404a81e30b9206b40d782cb061d06d604981b503c52fd6194837a97cf11d45f34bf380aa042a2b8c571080919960bc866497e3079c23e4be197c204e25f7cbef0ffe0f044794bef87720ed43f54bed8062017a5f5c60f0c6d19c62ab867097d302440f14395853e0a741ca4be7812a078a5f2c4cb043d2f8e121828d0a7214ec5ee4be18b4e177a5efc59d0b552f760d581e302d208aa5edc3291671071e02981a508aa071a5ecc0310cda00625decac3143e0d3c5594b7582f2034c5de8b7497af04741e5814697ab063c2b4840883ff073c0ff4bd386b22c92313c6270c652f462d385ec979f2eb41544b938ad22e4a5e6c15d08112f2e30d863107f507fe0ff8018960f15a45834119822e04645894bb582222ed25e4c117023200625dac26317692f1e075810a978b06345a74bc3823a051a5e0c6270c192efe1fd8bbd970e04324f1c9eb13c60bbc4f24bbb89aa153a5dcc2db08de0bea249c4930a9d29f629d81e294e717b431c83fa94db29cc17a82f314d929ce53982f114f919ae041846d0cd52ede0888bb58a02095a15ac43705690a061408bb38a2e191c2f3415382a6095a51cca3908f92ec61fd8b8702152ebe02981a503892eb62df85f897570f242024ba98a060b6c1c24ba780ba02aa5d2c27f1466042a5d1cb1904552e86287839a973f06940d44b9d81a6041a5cdc39b07320ca41f04b99899603c41b84b2987d2021c2bd466f88da0794594865308f916a62d4866e972f02345b046718ce22e325cac43505592e4e0c583d7080d2e460c58408971f04741cc4b5b88d60bea5a6c45105952d1e093850f07312d0e06981389677151c1be4b2982ee2c9e2b182808b1f163c2f64b0787ae2862557c5070731194e2f7865294d7063c2024a43831e102251cc67707f528ce2d085ec9433062c20242d7856e0b5a33bc6390ca116462c880a28ceb2dfc50c467385e2290a338c5170c8e18ca336c03f008205ba335c0a108fa16462c886528ccf28cc2138a388ccb155c330c3b9171917862f0863c8cb710cc5a3457f804215fa1fbc55d07ed195611a8b268c9f0fac535463b80462d6a0ecc26d03b118be1338b4c8c230a445a145c9853a17222f8c3e5155d0b960af8b28857b00ac59d42b98852067a0d0c1950341066e0ca819a8507099c1414295852a0b92149c2930571088614982bc835309ac1104197832e06a20d3c197034d0876135821c84a709a412941db84da076a0f8c19903e10c961338b0684ff099c13f42a785220a9a155c29105550a5e14b832485770a4c15d42bf85260afa190c29706410c8e14b8322870b0f941c242fb87d20bea2d7c5f10b5d17be2f885ee8bc317c42f045d38be2174a2c8c5f10b21055e31d81568b4f18ec2d345e38c7618422c7c63b0b1d168631d85a08b7f178c2df45898bc616222e5c5e30b95000e31780028b0f18bc2c3464d8c9e1932307c64f0c1d180e32786028c3b198430e46018cc21802323c66d0cd5189e33686268c1319b430445d98cda17622d9c6730b6515ee339857a8c4b19cc312461b8ce6186a305c6730c15175e33985d68b9b19cc2e646418c8e19522eac6470ba9181e32d86068b0b196c2c245c58cce1712207c665081d15d633285748c27199430945358cee14d231fc6750a6916ce3388534881f18fc20745b18c82103a0abc5b102ad16be2d981568b5716bc0ab457b8b56055a001c57b000515d62ba800286bb00d41ae82b484a309a4128425584d2095212bc26904ad0dbe1f3836e86e30f9c1b842fd87d20bf2170c29505c10b8e14a82e2864f0a5c1934b8d87c60fda1fac3e307e92e060c28b8085670a641594b2587da2c92144c26f05112d961388b6496e30a7c5b84b8b83060fe2548c56515210f560c583d485630a641584b1787a22c5a187c3f1061d0e4e1f68392855f0a6415742b585320ad2156c2990559)) (q (ReplayFast.packedGroup 6 0x32562ad86548b1b003c02f4291805e0a4204fc58d013d069e21f81a6829b05dc132862e821b02a464a80aa8003009c0008585033d0426086814d021105460a88138992f1e044498237118d2cb65a98b2c978f047c5894b818abe2e92596cb81015915c61e38570806700cc02f4b0d89922cb45e344978abe05f424b49cf939e2c344dc4c95831e0c4a4c2c27f130a17a230dc53b0a8e13e22ffc55d02fe0fea1b8c9a5148a0b4452442d7856e0b5c1b8861b0bfd125e608849704fd2e960be8ba494e705f45394c9397120fea648c18514e5323e0b480a89703023c23b432597022aa41924a738aca29cc192418d831a0a32646c53b0a8e13c203dc301017901de26484e8800301ec0008076991708140a0493b808a24ea644cb7707f5321e08d825c990b09740618b129907156c264847909d2320632f864a98ff18dc63ec64d08f131ee0ac8163015131e6103825c9877061c0a04c31808a0b22612c1870151195e1a38656977f2d746184b3d82fe2efa335c1e70cd511a62108468805b00b459e4915804e24522e1c46d0b852f1e0bd8bc68cdf158c3374ad188822b42310c42b0c41262e014898a92f7108c4bd4933804a24ca4c1c02913052fde0f48bf69773021c5dc4ba9822a2ea21fbc3e307ed26f62158c7881ef03dc4de4751805e1d425ebc26318492c5e0c58bd68c9f15a432743258aca0c921acc35918750fb61f68b1698f300bc1534c7782b2058c0564c7588560d2c3104c73870e0bb2636c4410886153a635c431187931a6264821e97d72e345f582fc98cf04741cb4c5d8316100a62cc419082a1182570c16102b6050a568c42d08392b1622482c8938f01240b749bd836208aa4daca7f1386027450149b3936626d44e382d315a126d64de89b493672b144de89b2958b2b144e3c2d505a22b824dec9c7059e26f21f8c3f1011e05ba62ac17d020d313e14d8451166d31260bb818102fa1b0a605c06f07a20bb22b8c1910ae1301e24784c497bf01b41c782ec9797159c2784bad8a1207cc12e816104492e160bc81388f3b08cc118879c96a315746034b4d8aba05fc5e58c1e92f70b3c5c243eb87d60fc4189897a967b0d144c54917867a0bbc48b490b8742242a59ac1850aca0a0c5548b8094db2f7c08242af806a0aba4f1c52507b9195e2418657167915de5bb84e880b315dc02c435d886a0d724c5c2f1055520de45981e5106d261632f84e88c4300bc310498385ea0aaa32bc657094d25ae114822b03ee06cc20e46778cee11fa4b4c045058d259e26380ed0abe08dc14185e90b3a187432f810b06e20b4c274496384ca098c3b442818ab213fc140494194da278a49ec04f1699069e01e81a685c7019417982e2927711141644933825a2cf248ec5070725245e1c188e6922b04b459a819e857b065415e491189ba302a421c41105fe0b2400682ea8ea3009c01089948c77098c253462196a20aaa193c0b9064d187e215802f033d0c9e24383268b97316429a45b183e2172c2d84611816207ba110c7b11092097c42140b3816608822c0c42d08c115e63108658893f08cc11b874e88d31394252445b800606940e142e387060b8a21dc417036d103e0f381e90ea10b76138827503a50a460cf8bad054d000e49e829100050aee423823511390a461398275088e06dc006827103a5088605b827104e63114101848f1309000e62e80030442109421189328443258c215893a8007000c4c540ef8b9e16aa001c53f0a92000c12584f3086612dc232405780a60722001c93d1272065400180ef052200bc0cf85b50b7a16dc32285810bee15e448882d50c2218ec1a1843b08b6127c2078469122a00ec02c82bb0442015c16e8085183e0bec307861e922b24f462a8968887731541398275087210ec0db80391282015c04e891c9223127413982751222010c0dc81b7082e178e10a8c71041d000e49e8c5d0006257462a896a800724e4001833b0bc600bc62746218b7e067a2f1cc5d12ce10cc1b7c4c308c90b7e2df819c8007000c07742a988661192077cc5d12b9000e49e893918aa00bc0cf85bd0bee0a9c4b4893d127200bc0cf85bd0bee0a9c15485b50c8a0a440ca827304ea10ec6338c49019a0d141a58983045e06e40018039007606dc48b89150822149423240038ab60aec110846b098e301c33186210bc60dbc0aa80ef05f60b7c0014983927a09cc13a8c690822119410a820d0a4a31144c14c49927a24e4633843b005e067c2de85f7055216042da8645189224ac63581b90416245a635c1c904e609d402181b7082e31c41078c6b18aa31b44c34c7184e209cc637c0bf040531b619e816b0a920df45b3897e9893156c01d805900ae0aec110817b08d6170c6368237189131b60768c0716572cac08345c383ce2fc42e181d8903707a40f3881a98d710cc139827504161494262841718d306dc02181c898cf00bc633819e80b300ec02c4c2d80560404616496998ca2474178896898cf16dc2bc8c4292d70b3c4b54c6584e209d4631c06f03a5317621a8c5c98c307a40f3881898bf1e4462dcc5b10c531761388275163a001c0e946ef8e2207943774c5b846208d445441a18042068262cc3e9010e055a363c6c704661b2a62bc0030b793156139827518a7114402781b6929f253c4c784e51315314617f80bc989f2f3c0cf42938876) (q (ReplayFast.packedGroup 6 0x146608981870a762d2c46c80530a86119c117823f03b62de4074851917fe22d228ccca11071076e08d8c8b04b9044e29d8b4b11b2342c02d805308ce151c08981db08c620f4117823f170a22d20edc8d90a762d2c089855b1a16017402d846703b624340e18d030f5208dc485817102b634fc0f681f30a32345441d87cd10ea11642ee4519995e344c64b889f10da098c28c490b8386340c2a6854708ca1054219880b163117765eb84790c9a1772405c20f00d6088c1f847a983b613ec23241db91b214ec5a581130ab601740298467045e08fc5c28d15107611640ed81710f522cbc42747a983ca1ea466c880a916b34546558c83121522360e781f91625076e2338053045e2e1468a84590ab6076c066810918fa167a0edc46700a608bc0ed888d02c602940448d35184e22d45ba4b859a6232bc6028d1e96eb150c12e8b78916b07e40e9488d88ce08bc0ed854d0a9605bc44688b49217079440548b58552084a446c25916f1076e2ad80e9176222d441d8cab04ca1ea2089c53b16962364685805b00a6151c41c87ab1a62044c23181db107b24340e18d031a02074c00a8ce9106b12bc0fb820e83b715842a1853b045e08fc5ba88350986149c1ce8b8d0c6a167460480eb111a2142089c8d900b614ec5a588390f5615846988d0b00a6150c2338ca3107a24340e18d3f08e2023c0d28d0303ee07cc5bc8159014e34d46748433042a0334631830905962e6c4858113171a18d431886330b3a2cfc2d28109020a2e140aa827903b6207a41ec22f047e20f465080eb10a1328e2b08d0b01d232dc5d88635045e16740e181051992088c0668465086608425e3c54d0a96030c6514b798a9a152c0e98b3116f1048e0918bc6990b073c6424d43831e023c18880ac97f72fec2f2422d845206e41164b3180d6074a45ac55b01d22ffc5c08d150f9a11640b98b31021622d42d080fb0cc601dc427490d9a1211dc22581c29217242c4864d41805e00ac5104d3f8a8e08a468181c29a7b031c5894d35853634d269dc7cd10ea098c45c4bef84c21efa486cbef1219242e5f788f717de242a69cc0c101cd3436261852691b314ec5a580ab11b20c446864d3793ea2adc1788ab291b302ac6858c8f18f6151c68681c9038a023c18281a5184a0df446c84630a863484006801103a6339c67447bd84c21ef2688cd11112523661178465086a273c68a8d1b0ac234c465b823f0c6a347c2e78c1501e2236241dc8b903ca20ea195c32b073534d614e8d071a67023c18449858abe2612195c39906560f82045c08b00a10cbe197849a9993012c6814adf93862b7c1698af6907b0794664883c9a6306140bc817f0e8134be56a89cd05a22b8a696cac115660b544d84c9f993e270a695c7a90f9934a64e18acd05aa2bda693c101144510c621881a09a4b29ac18942c588920b12647c15b191d348e20884769a4307140e4823f1a05347e42381e5100d1d3e3ae81e50e9d20d645881e510691eae3d587ce9a3b1df40f2875a9a3334643ba4d139a261f1a68dc77303ca1d4a39dc17702fa079439d4d1983ca1d523acc77b03ca1d6242cc0ed01d62162057c15b015d345e3bd81730f9933f62478cfc9a1b11dc6848d0c9a2b341444d4d1383ca1e8a579cae7159a2bcc48b8af49a2307944114d0f8882343622581c49a1710b40d047ab83ca1eaa655c89b08b232aa684c54d0a86152c29d8c6d08ed22360f2880c8f5307943d44113822604444464d07883211da681c54d0a86152c29d8d02907322dc0f288389a0b0794413404980920b22681cb6d036d34060f98b6519ff05841144cfd97c60da267dc01301cd33ce11a8cf299f3154c1da8b8c96ef056c5bb4cf7846e054258acb15186d33d611a8c8299e7154c0b980d309422caa643c1fb190d071e11a81c68aef335426385768bdb105c23b415181a605f413283bf0c5e17a42f6859d0b4e0542595c0eb09922caa057c169015d2dde0b480ac838f05fc66a8b770aba071a678c24b097a30a2677c24b19db12dc27a457d823607cc12e415182a2041a0d0c44108c10086010857d034133ae121818c99d311c420e4ce783f60972672c5530942139a671c54d0a9602ec0734c19849612ac614419183223062670c23f03563382660c4591981146665b86330c8e15841da8c7f09ca1462670c1f7044d2f8e14f849908390b961218be303560b920e3cc15180a071c03b4899848e0a1a44ac893112a2ee444c40f586fa03d41bb4cdf95ee2b341678ade97132ea45e08bb88b5305fc0758b88827316a409c4cdd81da2e92539c23714e5336e2ab8bb099b303ac1328b8099af139457b43d187a22e3a595cb2b09cd33562ae83fa97132e241fc4cd3975e3012668c1ab0385333e18980ac990711646414ccd808a0c22665c159072d33261dc82650649331e11f8214998b0f4c1b54cc382fe31fa660c23300ed03d607a8336997f06ac65ec23f038532ee0f98b6498d303ac6344cb98aba305265bc56107f532d62b083f499670f241cc4cb183da084a4e7cae5139d325622c8c94995f116463f4cad817603f2655c8b71906213a654c3111485329e264823509d131fe2b08c7f07f532962b28bb0985f063c6174ca3818e05ba597c4c901d62cba650c5611761327e56f82d11599327621f82be993700840d082d3007615f264cc0fb0455) (ReplayFast.packedGroup 6 0x28e203bc0771a62157451c40778ef6213c11a884f1136156c22c8077190211ea3e2c56308f51f0e2b1847b0ca62c9a3dcc23f12d51e862f5864d0ac611f23acc5cf0e971ee45f287f88e3734c40be81770e91145e28b826104ca1f0a28bc88f04be200209cc501022204e428b47178f7208c43a546f7978e080a375c2030425126e1898b9683fb150c2a38019107a12bc0fe82130182126a36ccc59162519765fa83dc8c5f1e74434432b82420caa2f0c5e104c209943e245e19006097c448457d8aba32245a8455786020b9a27fc179176a0ee42ab85e085170b6c4fe4197807a065a09dc23f100903de084853b02760a2c362840f01ee13fc32e817b19aa18d432f855d0a760a2c33d854b0dd208d4410845500ed13fe09d84ff0316042429d828b0cf615f431781d3001a11942168b451a4113fe29d813b051603dc08486c5081e1bcc0bd853b0516119c657865081ef042429d813b0516103c33d86c501ee152c37484ff0cbb1bcc0c58bf907ae2cc40a3454b8a9a150c2a5853b047e20d441e8ad116da32f227fc46702fe31fc22a882081ef04ec084853b0516103c36280f70de613fc2bec18b0a9a150c2a5823f0afa074c598806702de1194154842d041e088c65e44ff8a76042409d828b0d8a103c07b86f3162e062c37b855b0cf6119c374871b04d613243178b310dd63004232842d09fe098445c44ff8e261c5c67283e509fe1972317c54303b6321c568883a8b67038c0a440f78a760a2c37b85430c5e15f4375850104d203dc271c41308c903de2a3823f01ee05fc1f1855b0cf6119c5688cbd1a4206cc029841d08661bbc63f8cc719f203343188b3d09c616ca317c6e908ca10b4410413b8a76226440b81090cf61b64317813b102d1b761df8b428cc3154c330413b83d21d643d081e903ce04ea16bc05508b2131c07682d6827708fc402880f176a177c36e85a70222098c09d46dd8782206209dc13b103118be084867b102e18bc36cc23f100a118c0e980070026225443a8ad08c5f042420788170dee042411f88050dba1b142ad86eb102a18bc11b86d8902b205436f462f821208fc402888d02121b74362855b0c5d1bae37587088dbb1b7436f82630e1118be31786df0e121b664858b15176918be0f2862f0dd62fec36c490d82b6101246cc3d30a4d205e486810916aa1b1420786e911b22d542338235102d26162648235130a115445c48d9821224345aa86c50dd2103c11a88d8917303ac11a88b8921b14ec44c890d02121b14379840f10421ba2486c1090a76115444c86c50de6103c698855d0dd208d403b86630c7233523a9c4af04251ba63a986e88227157c089490b8e220f0436f46dd84c2099436e481783d2079c641881691b3119c64186ec9173125c5d78b80916b150c29d83d31a19225611f8cbd0366107443ac1f710e922360be81730dbd21ce1e0872e8de31bc438947859546335c57c46f183ca1bc227fc5b3187213fc43940f181e21e1243ac20d041e12c4073485186362a9a37bc6f70e3920f6231841c907707240e180431a051d4e0f48752904315746698c14903b2f1c00c40478a9a152c6648047036d027e04f8b8c8aef15742bb481583ca1b62405c0cb066d1e860f387a0900b150c2a387ab83e633fc12e475983ce2082382c03d19391ba637486fa8d8f1c14363871b846e08d437d47058e361b5411887048ea7079c402473d82b2101a184c15d06111ba60f286e88def079437b46ed8dda1c3a379c6f303d21d4a376c1e50dd91b1639e8b0916d1103e20786cb03ca1b123a9c1e710391d3e36681e70ea51bce37981e50e311cf6584871a8ca307a40f388168c9703041b146019386349c55143f581b205020c6c58700e904ae3a082330e79044e2a988b88213342c089874f11b2042429d812b0516342c0298467011e350c5b083011a3a1d642ae8d1b1a32116423c864b0ca2180431c82d907ea0bbc17a8a0082272364084853b02560a2c02d8d031a16119c0e1822f022504ae685812b031a30bc3a7c477089632f239dc52514d5063609588d91a8611dc68385ed00b62b140c7805d0a8614ec2a3818d107217ec05e8c851966074c0098a6b01fa0f4c07a418d9a861ea2095c1090a76119c0958ceb0e7504ae084853b08ce04ac0c6873b8eb2346c68e8d31195d04ae084853b08ce08bc5a581139a363474641874e82132364089818f0212350c6838d23023211941eb81468213044c6a18109047e2432084c11311b2342c3d5805b1a06070c117805b00ba350c23b8d231a0e14ec5a5818f00a6150c23388390bf603a46428c6308ca32cc0848b811016042c0b9881482131cec4058109021604ac40acd1319061eb2405c55b0b32167c305864d08f2116444a88168e77156c39d81e50216167c326847908b2344c12f88108f5714ec5a587ab0226236402d853b1696350c23b8d0702e6342c68181c3045e063c02e80530a8620e42fd80e9101632140858563102a166241cc05d00b6150c5bc85fb111a0972405c11311b2016c29d8b4b1a86341c0b98d0b1a06070c11780530a8603a40b0810b0b32321440a880b17492056428881f10ee22bc13581111651202e0f2825f10291ea669184648a3334d463b888d16c9044e46c8d0b00b615342a18113030e146448681c31a0615f459881d3028e202c2eec5250551)))) (q (q (ReplayFast.packedGroup 6 0x2cc2928923130e24e4059854502ca0bd45a18c7512fe24ac1ac8c65073102ce49c80b3131e248c109802f057216f42fb842b0912262c632896e891300bc15c85bd0b0e09c413a833b18c6074c4b7806105e201e40948b7487df10b423240b3988a25fc059898f09060d0c017853f0a920fbc6388205082e13d458a8581129d0fbe622897f0166263c1a18923085624ac05b83ee816731144bf892308561274104892b01660d141f7c91512a90e161f5848885f70fbc5dd414f8926080a08ac2db0a0604545d483850c52053c30782fa8f370dac6398368856b0d6c15a479783da0832060c031018116be13580eb0b5d189e0b0825c870b2e34313838484ab14ac12a42498ade0924143476f8a1a339a3abc247181e1b44435874702961e5c5a5879b07722e2c3ab84ff0edd1d5e60786d103962d643ab486b831221aa33bc4b709ed13e612284d309f1132e0f3846d0ac219dc26541ef817207ba339c673149518760be861c98af117422f841c987f32b40b74c2f89320d641074585804e067c2c28072983f10542324c1597920502609c025025a01e24f0c26310dd274e0be81810da526864d089d3026227822bcc4290af21c6a604c4cb15520872602c15b05192ffe268837697f709d4239854e97e7061c0a34be5936e2d825f0c35b179504962b483c90801048609281208807063c2014bd188b22632245c48b091a319a5e7c1270a1e09725e5c43705592f1e219841c8243048400c4b0d846a2c325d9cbb304fd2ebe5e8827e8b1f15a42c74ba5987a02aa5d0c50707352e6e0938ba08e7b15a41e4873d12cd142e285841c972f10a419f85130e352e16047830c96f301b41764b75800e33ea5b4c56908012d4600780e68c570d244c4435586aa2dc2190c3e507ce120c190429387d20f9c14943c3825e0f0a191c3e507ce02dc19142e185c22c8431540c1818200620f7c48703dd2d2e2b5828696870cf43104b2f8856067a594c4a9096633a2593c06f05d92c2e58581b6963327e44fd82cf14152c5e26c837c962b10a461f449582222f845da4491892a12442a7437f89aa153c24a837e961310d458e4489891612242a7409181b2037c04844cf899e133420e4155850605542f4859d161111f6235847c81470604051458f87a61002051c58f014508760f4821c8c3b03b4263855f050617a42ce861d0cbe315460f834709cd2c260bd8bf2946728cc10e44cb8ac2132a579c23715212b962548bca954f0dd402682ca903713441be46f190361bc253ac44d0a9d28e663684608ddb111c0e046518ca21bb2162c93d03c611d41624a118ada1012500c0190122010c0f140f38ab603ca4fec1c1088e11824e5c41708c1270e22c84e88093105c02449bb842a08342478202936f05740b18c3b07ea037c61340d588560d1405b80d49367315c0cd49a1825e04cc508499d886a1192448c29b1121266e0378c631826006228bc5171a7525ae1a7877c8db315a436c41138aba044a446c17b1119259e2838cb2922f15ac44c490b89ae3382473c23518d10f4628383d09173137464c45b1833216c245ac3051589225629282149123112420e488f95aa28241788aec90eb2b3417a8a0290d30c4c53f484b956604ec520483b8c422b5a41cc045158920865018ae705e22b3240bca350efa29ba40ac03119c5203e21a8c3c901705841cb480585de27f2401c3ab076e2412400c08d01511f1612f88848ca7194c10e447788920c1423b46538ca61f123cec17d12cd1df630f842b005e2f3a3b3c2150efa083a333c667085210ac53a47638ec6266c4ce834313411d8e3b1834f068a272a3b1c9bb068e26da39dca71151e0d3c50a471b8906129a38bca7914e20b444d546d987a6101a317c2330ec517ee29d854719d9126624c880a8bdb07f42a5ca7914e20b3c546451994de29dc1678a8287b71c6c1ed449b874a239a23fc235109504ae095871687b734c468b4291818a0cca095c237025503ce22c847e809f1e7431782370ecd0086010804f08ea2c1c24d404f804214ec2a381df039a013c11f8cbd045603cc0e08ced0db108762b1828283fb27a45388a7b146e0bc409dc42b0521013e01081cb08e6073423a808d021a017402d81fd0836005c101829f08c630f405e854302760c4c63b839b009e2b345738a03149e0cec1788620827714ec0c788b519c61cec1094109846608dc3b0407789920872027c3db15e500e65458a7114f6245c54340218a76151c67780390276118c0c38129009e025c2a181090042016c61e8d031a16070c0ed81d318c62a241058a8d151e29c451b8a7b13d210841788000807314ec2a38cef0a762d2c2338109007204ec28c8076827704ec2a5801503a514666858801107500e602784630042029c02e805b0a86151c18888b50bda341c23b8ac5017a152c41c85fb190a32cc0e9801301ea03f2010c109012e343c23b83051a1634840028039163a26ac5728020809f013c5b08089015614640e9404f8a76151c677804e8efb02fc073404f9a6a152c5d384631006042429d8b4b08ce342c58e804f0efa01da401cba708c6042469a853b1696342c58e804f0efa20042a5883a900308bc38d84670f43158c3d082828efb063c5bb851916f1013e08480971a42071401c804f136626ac010ca3700422a3203bc0770efa22dc0bf87f98ac2) (ReplayFast.packedGroup 6 0xa6c4e781bb05320a6c1b8842b004602dc4e78415083203544d7819f0b76175406b84e108c1035e02c80d70471035614c829b06e210ac01180b7139e01641688a9d033e31642dd84e10baa0bf411c40b7842e0a6c14c89cf00b2004420c80b705a20c7205bc29905360dc42158023016e085c4e78059002210644d680d5036e06ec04f89af01af09e44d840d5853e272405c829d13820a6c4df8195051e269c0cf803d0b6a15d40328996816f0a6414d8371079a0b4414f89c905360a644e78419005e02dc103820513a21d8c2418b1509c2160205bc02f08560a7c1e682d113920a6c14c89cf033e16ec32080b7041227441a1871b0a220fba05bc02f08560f3416889af033e16f42fb8595053a270414f89c9042e005c20d820317360a6414d899f16d6035405b82ab0462035c1778071025234bc0a5889507b90f3610b829b0532273c02c801108320c7611381bb036e2a7404f82fd84f22ad2113c29b0532273c62c824b038108960f98227044a15043134023804600bc4d2405980b228da17cc2f113d101664d5829905361c5c538802314f200ec14f8a8708560be453281c1185a285402c821712221ac417e8a8f06861df217ec29914e210ac14f8a870efa067c104831d063e16d43088a5e80b3004420c8693036e027c118805885f30a64538842b13560a6c38b8a7900760a7c543822f049608fc123857f0efa1adc34980710d060d0c1a2855f03022caa17bc29d053e0bbc19e8aea84371de4178821b15e10ade538813b146d086e14c829d053e2b2c1a18aea832f2f1403841798ace33b208ac43f032d043e5bf8ad914560d1457f40a183560702038c29b00e2028434f829d07da1aa40478021061d028608780a105f20c4a087c69901421a9c03883ed0d520a6414d829d1a661a7c34e810f0d0a0f4435282db18462b241ec82a30d41043e34e80a10d4e1a6414d8071053a34cc34f809f0d1a021c23783e307da1aa4136841b002e004414c8419053e05e41db83f90c62182c17e8bb9056e1a943518b9b0e7a0f3448e891104061a8408781b70d220a8c2bd8a5b04362a4a050c69907da1aa457386a500e21a740c7829b053a02841f686a915ce1a94038869d013e1a3414d829d06221a7c236808705b62ee4306860b0c12192408a8685075617c429482f708f20a8c16786a107a62b7208ac3ed0d522b9c352869d013e1a341eb8bf90d2a16cc5c440a19a661b6434f81150d4101c633e83ed0d522bdc35380a10b160f5c038458b813e19ec14c829d0b1516ce1d385b30d4102861f686a915ee1a9c57386a5013e19ec14e829f014227941c189e68b17250434e40a195ee1a9c050809f0cf627aa050c3ed0d52027c33d868d0cfa020c1eb868502ea02845ab858a80e31a74038868495ef19f40c1809f0d1a11b433d87f8923b0a7414f8ba087db144460f411585b6247204fcc1f013e303c08a86a50a0e0a7414f839b02b22bdc04f808d1496333a08aca4b0d3e1a7457b83ed0d0a1a9c1d2846b0ac204540e5869495ef027c2b4818f080a292c34f869d15ce1a9416d83d30d42247634e8299053a247434c4ae787921cf21f6c09f181e307c1f68b070d4d0fb6525809f181e1a7c60f846b0d3a15841f6491d85462b2a338c5010ce10a360ac828c8d170624144409f8d16027a39ec29d053e247235fc46b0ff11a2e48b8c1e8d131a241df83b90d7d1a2634483b10d1517c65ad8bc10be10a2e0f9820e813f292c34f846b0d3a0a2c35383170ac2027c60f83ed94961a7c14f83ed03961a9434a83a10229027e2b0867d03061a74235808505321a141db8071013e2fac4fb82d10d310a2e34f8315183e1a7433e829d17261cf434286a500e20a2a562c263186d292e23a829b053a02541874a2395fa2b541a18b02940704741ca45d382fe19842e988e68bcf179c0a649c397ce2b140f1483b907629524c7c5230a3e153a32ec65d07c112ee25d84f6930f2d5418d497f85fe0baa0a0c491066d046e0a0811b03a5113622684dd18990d3e5668af9069e288a3f8c3a1076e0ebc3f84671877205e43384973889a1344626496f85ea0bc44b94955891a084a208c41108c9253e06c8212929329145288345141d12ce25484b3083924e652a84e514ad13e62b784f8925714e41bd4915831e02b2421cbe701791de6503834314191d5e1f083dd070e0da2195c32b07b919ae03280748cb32b9c1788a028c531d5c3bc460f811a078a2c9c4d106f5123e1a9848e80d301a418182e88a7f105c2098460871b0e3417344c790860bfc58e800705d5123e2468387066d0d760d581e285bf131c4e140ef81d603bc47342b982ea01c433542b5846207943d0402b95ee06fc55140258a7e2524622897f004a261c4aa802b1256082449c898f172e10a4059c2df0cb100ae49c853f129231144bf8025130e0d044aa8131016e00ac06b85930b7630ca012c955056a263c29f8949188a25fc059895d12460d7449580251266164c2dd82b912710ad629f8949016625741388273091e080c00482b48a7f24e429f8027124514fe13a827118c625bc4aa81ed0166257449181d3000e066c2de858706b2261c1ae82b504250d66032813305e601e2059c0b3127200bc2158003034a09c413a895506b2248c0cf85bd0b0e318c0e9896f00c20bc4609892b041612261f781c286b3)) (q (ReplayFast.packedGroup 6 0x1344e34127824e143c615833504b902ce21480b308d10146223844500a200620cac195136510761e3840502b62fd2079c17b00aa1644079441b889229d2000c001133510660008bc6882b000425943f780022fa2060c00101810fd60008c5687db000441e43d78002142a090c00102410f460008c14879f000450043cd80022f221d6c001136d0e8600084ce81230004048439580022e8a1c1c00116510e06000881c86e300043dc41ff800207fa091c00102450466000811886bf000469e435d800233a21acc00115a10c9e0008c34863f0004613431d80022efa185c00116b90bf60008bd883a300040e842f780022d22171c0010cb50b7e0008b3681f3000407c42db80022c4a00cc00100310aae000841c833317a42f285cf0bae0662153c0ed194902d605a84850b61002e0b2800a8533104c14c42a580060e1214fc55b05bd06160c28c08853b06144e9421d8302087214dc4cd15c904e613181388533105c67e412b84ee04aa147c1730db90a362af8cc084ab08dc5c04227877a200a10fc1730cc1011e2258046822f045c1fa421b899a306210bc231092d082e047830a83e317fc0f7c235031a18d20c4c1891785069e28385268333095410f41978a8214e4146825c832300045f2418d899203ac2ce85cf0cbe041c47384e7019a30720b3c8e10fb60eb446d414d9342285a08ac9f3157604bc50e40d782fa28cc62a40d58a86149a05cc57b0b4604d205bc5410a4d00761f4801c8163156c22c8b0c813f07941198a9080e70084307407182fe324a02ccb8707ed00f60c38800805f151c187402d811a0d72014c1f30419008e11b814c803f007c2108656803b11bc2e54017945e04ec5304015811e0c3a008c4d309e9002e0b3854e800300f4000800b002a00440df89f080230a6414d8b188017000400e803d002a0a6c0058a3f037e027a005c01d0052000400a801100160a7402f8023012e06fc5978aa10b7a0bc4032818c8003007400a801100160a6c02f8097002e0004524802f165e16f42c380b113f500060168001002f0044005801500be08bc14e8a7b002e01c2016c023045e10644f489f501aa1602000c0150016004401181bd00be025c00e8001053e00a4178806500ea160c2c485870b8217e42de8b2f14a228b402c802d022a262c5078219068601ca011c015001600f4008805f012e007414c829b053a027c215802f033e16f42c380b7059e2bbc58c80230cd502de00e829b007a027c017809705320a7456d8b1901630bc4335409f94920b3c52a4071853a2ada000c00b0022005402f809f05320a7414f8097000229145268a5116de02c44ef802900ca01d42c18589164217e403889828003027c14c829d053e00045658ad3070602dc05c836306ca082454a83270c3216fc0cd802713f102e614e829f0d7a1cf41ca8a0307261b040ac8537080a1a2205bc29f05322b4c19f834115b228841058b11156629c400bcc1b016d00060058097002e0a7c215802f033e16f42fb80b105560cec19e834b144e039c0948001140d02c614c829d00f1027e14c829d14a62b54576802f013e025c03c8a0900ca01d42c385bd0c3d027e00a80110016017a03cc88f01ae2b2c17989f880e3102c1718a5300b3109c0388a56807b016401e89de80e728ec1048a56807b016414f829d149a007400a80110532002c01482f100ca00f44a482a50bf2162452c8074807b0a7402c8a4d00ca00741788029007a0a942fc858900ea01e40ba807314a60d64520407380520a7452682f1054a17d432085f3019a0a7c5288419073a01cc52b842709061294270809f1476081451f85811271027e24184a7016202e40f8863b092901ce1af86ba807b0a7402c8a4d00ca007417880290536292414f8a51051e0a645b7834314a6295c52082091476066424380b900e20a9c2f985f9016215d42c481f103de00f403c8217145a097c04f8b0e80e3108c52a852507dd016600e8299053a0a7c3be861f0b7a17dc4de82f7111e086c2928c1e80472bbc1788a0a803b0a645388299148a0a6c5638015003a2a6c0dc81bf048e297456b8071084a06742da85c103ca069a00ec22f0532307c5598b4b016d005600e86ab05320a6c4e78c59002a016414c824b0045007614d8299003a273c64f805918b201cc18d83150322292c33d407385360a6400e89cf18b20054610807100b22acc13c824b1535008e54d80d51565007600a829900b2008c33f8073159a0074359831315ce307a039c29b053a292c047868f061e07940388c2101ed007600e80230cfe0a7c14c801515a60a74565805905360e0416d83830d5a2b545258d330d1e0c440f2819707b90076011867f0cf20a6400a89b905362b1c01d829f15a60a74565828f025230944fc8c8f011e0074179806506f21ab456a80730d620b6c2c186b30aea0f3c18f86ae80470a6400a89b900b202744fc401580b2008c00a809f0d1e089c0f3867e844f00540388bc5183d005601186ab00460054343822704be1a5c01182fd03961a3a17ec1e500b1005618e802300b20a741e88b070d661ad42b2818507422e34318862505fa00541268ba90d5a292c0e9431d80461ae402c822704c20bf634b81cb03ca1a3a113c299053a34da103ca4d05e2277a06bc2ef05ea27fa06ac27900e215bc14340b784f201c2011c2270532) (q (ReplayFast.packedGroup 6 0x22ac12f87ec8f8320143e088b304c621c2389c2650e25059e0b3880c910b225c46982650fa920163e0826504be222a224c8a7110a098447a425584aa20144c14227844e1fca174c88108920ba2425cd371095265e2f087ce931f148428d84f2900b0bd440240e781ce009405d40c78032030e06180c68d7b130c10a439187221af22ffc74d0bfd262e518877d14cd112e22582e8930b0e0c64644b5896a0aa24c1c9f705e62b224b1ca6f146a2a144b58a1285370a6c18582e8929301e41d4880c927311b4329491d978a1192199c333021d0dfe59d837e8a7b2e4429e8c5c92232bbc1788ad691ef159c31348f38f06209442b82b5112d03f61ba80fc91e3159c29348dd82ba0c3a344c68909e1233655d8a05025a2892000c0bd170a2ff42a18000916f12dc44ac567090d2176421885c911f074c5e78b2691030a6c1f647b388c60ba23d3c14d0e8f1ecc3e58747056a1e9a43aca09025a28a2432c4d710c70084285425984b2074a430c313061e21765938bcf18c51d6e2a9875a867b0cf457f484f84ca21b241eca8f14e20d24545482d80421192174c56705d11fd606585b9039e00623e0c7c10fea09843e5478d905a228c43082b50f19190e3218c42903b2c0456a82cf15c5203656a813b14a5200e566813b149d1ff619c83628fe30c2c0f147bd946204ec53347b98a12074a0dac1b5064d1e3e0b980d30ec70efc09c44038a16100a103c77d040d0be653d82f914e11d6e11b8cdc856b05f415a44a5834a129200ec26d00391d362ad8c1681df09ac07742b588da0ad2304c019023f047c304469d82420002320cad515b20d3451046218c422b3212acae9140a0bc456741138d3a044c320878f04aa229a320cc910c811cfe21b8c3c8c832ec43ba404f809e190239ec5f7082a3102063c0c702dd1c6e4798887192222a2389c1770e0105464708787119e226c0a887da8e0315645d946f98fb6237c44d887d0db3157c24a45e791c21f6c44d85e70db11b765608a411362326c55a412382462cc236cc7db176a21f2368c87515e91826304825c8d431a8463146c99602294c5718c9b13991b0612f888087630ebc1d846bd818a05021d8c3b107661fb235dc0bd00f10eb61d68c248d7307b45eb466d814e02940b744f18cda125a174c3a109e2146c24b406d80da0ba235bca410c422aca35aca710c4228da359c87515151ac639d8a370efa29c2357c17317391ab606c80df003116562ca84eb0425129600184a4879b051c0a48031079918761e684ea894f084c19a810e824304845bc43ab84262e0c10140fd894e03f21d4c39f11de23a41d487e8873f1fc41cf43a587560e9446244d9846e18721bfc37f162e0aaa229c4d908a519ce33989dc8d5703b412a46a9817603141b446a7897a2f2a352ca3713562a3464d8a788d4708f43a646a18ede2dca15dc2bb0f121d7c11987728d3f07e416d4493814e0464600446f8926083a0b3c46f02cd196632c8a7085770aec118823710b91a763c888f319b623da34cc31f18491a5e43f882911ba2e24466410998be160c08487748b07160c62d469581d6312c608416982d206ec0f1469386e6125a348c691038113a62ad84e88d23111c26744f58a8e14ec27a468f8a1a0fd2346c445162d1a262a4816b06f91a1e06e801889e30e8427844f3804a13ca342c491164505b60af816d01511a0e25284ce89e7135c24b424184820b8c2794611801a184233fc367172919f636482310df119ee38986d104621c0233cc50d0555184600286108cdb0bec26c82aa8cd71c0c11987188c83213c32088b68cc30dd40b745a982fe1b2a166c27508360b322c1c583046a21222c4c41b0591136e2d4884689af136c26b82aa81e33044078435f86be162232dca55148a0b3c52442d5934a295416a8a448caf2914507834b14a5190611a877a887f151c29d843e8c772034118875a8c4f0e842794287850a0a1c0ae8a7c8c4b31ec61d4611801e0f3a1c2c3850926084a306c031042903f607e816e896312c410a460b84ea077c22385f88c13080415545f988c217de1d082f68beb14841c245f3847e314a2f8c4a5036d172e05f80188b8300fc66645b382420e5a2d8c02105ed168e0af816d01590e4e1eb839286bf01ac1af4595818603f22c8c8af046221922c5c0f906f11626061816e804f009c33543918722002a1abc3571795160e118823710c515fe21a8ba48af717fc5548af28aeb09ac0758a6c832f07cc0cb454f8ad22eaa1c5c37307120e2c24b804d116914a642d82350f0d143e2588418898b01ac0b743eb93961312026c3eb0099106e1f5841a82830fac0a0450b87d6263a275c3eb187d053e1f5814e89cf0fac5fd429187d60a421bfc3eb06fd13461f58a3889230fac24844cf87d62c2a259c3eb18d9124e1f58492818b0fac06242fd87d60bf2253c3eb0cd912961f58b6c89370fac27542f787d60bda05dc3eb0175125e1f5854e82df0fac0b7449582ee097c5d78b7a890f0e8427a446f8ffa11ba242c027162910ae21587de88f303b4038446f88de1fb41d187e688df0e941dc88f0873f0e7c1d9849a873f1f9c1cf87e288d305f44c2443f85c613d2215c7bd0f8d08f64b1873f04c21d020cbc23d032e1eac114853718090c961da8324884f12ac155442588da1f0a211c4d109e910861948378809b) (ReplayFast.packedGroup 6 0xbc0dd888b06ab210c631406780ce0c3a0b0c16110cd07fe0ff81d2805f091c017433581be1872181cb6503a50a06248835481b728a44b58b0280e3260c3e8404b83d2228a017c1c5005e01c4154402f866a06940018071005e08fc025818f18f610aa025c02f00e20cd4328804b01b6062c0a38b631661036e41e898b110a09341b581cf040a20144478940809708fc19a81a5000601c4017804b0316045c20884e3099e04f41d5404b873a194411f81a50006104415a81b7001a012c0e983030502081406d873b0f36262c1eec65910090a064478bcf0cb2201414043038ca20c541ff830303f90e460c78800866b06bc038802f066a092c0d581ad034a08bc1ee82a907210f7644b878311a2215c10b8c11110a173401e85e5043a1c821c8c3dd0722072c412824c87bb138c0e581cd07ba0e741268bbd019a1b645598ac31a6e0d0c6398abc87bb062c1d8c299022e1f521d7cbe70c1e0c521cbcbe700e60c5217dc89703d21c8214dc71f11262fdc41141518802149406dc6510e760ae2038c02f00e2071406d858f0d82037206dc1a500062c1c2b4823f0d8223cc06d865118f629ac0c7851f0d05036e0d28003107a1cec28f85790be101c60178b070ad2118c1178275053607140d786c107da266c1ce83c905be072c13a81df03ba2c9c17d83850b92033408686d9062a2082017c67502a201c4125802e80e331ec06d8c3a805f01c433a8151072e07142f9823f038a02ac647809708220c4c0db808f001a074c1d7842106fa0bb401743af838a10440db800f09c615cc26f83dd0dba181440280f700f60be21cbc1c5035e0cd60d581ad039a143a196c84510a6097c3dd4151849608bc33a80ab038a01c419680970626023c6128151064a0f841d885f30d910cb601e81cb035609342f38a41156632443be8955113d01c60e28675015601c4189808f065a0c4c04786c10be60084187886100de08143cd432d88c607340d6814f063901c60e2844b00e105c60d781df0bed01c633a80ab038a323c63d80710626023c23186c10be608fc010830f11e621843508205162e129a038c67501560c4c0478c7b191e05b41f88171184a118c0e28097045e072c0d781df063a0b7c038875309aa0dec1be832d18a22522038c5f50356069449e85c90dba01c41cb83350426033424a86c901e223141d987d081e30ef41d787da80e30e742918385019a1fec37c84db07f209ec31a80710b9e1e24078875e8ea7218c29185488ceb1d4c0e288cf034a194418d82a911021acc32c806f111e31cc102867506d2205a467c1a50ca2118c18d88810d66196428f852317be129435048818e3e231444988230aca170a3a9c24b0ea521ee34383848ea707140d58752909f07344274753838a069418d89b50e461c943668cb90df9053e0a786870ea52096412814890b31fd4109450f8a1e213e343803704261fd41b441858fbe0612349c6930af1209606c87d581be0c9a24ac8bf119e225c3ea887b0aca0edc24a4325917e234c4678897110a0c9240bc8970e4207a440b47fd931e2092360c51b0a4212bc458444b834a000c231844b11010e9e4c280f6873f24f459c8c52844f0e7c1d3822680e3216403844db89b6226a358c3d902911a6618d8a7e81c3194435840db81b6038434c442b8822133a1eec4e305520f743fe424d88561b04427824d04c610aa29ac46d0a690a6608b83aa81ab14ec06a40dd87a615a43278cc506c623644cd815b01ba141c2828339162e0b04474414f840a0a62061c0c3029d19be44987d10cde208a05bc539016d23a6692831488a70b0422948b1894a0fb2181cbdf060522262a4837a8d2704fc09e816e8713110c285435586aa0e2434988b08937126c268482589e2222215cc7d5112e22fc41282b90e4119ce474867290cb09cc231886492ef21dc109419f8852128c0cf47fb8df22cd426dc4db0ee51a1617588208cc325f41a18976830b01e40c2447795ea2be41a48acc87231fec55f43738722151c1b98684872311dc34283910cc1266e23182df0a4d265e22c85e09307231c3c0889319ee23224aac7730f8e22746798846856b227c415885f056a1e2a474c77d156122c62488b668fbf0cf451146c18d82227a1d4c3bb077a1f7a19ec33d069222c219ec33d15b1089e1cf822707511fee561834915650e9e1d483a7077a1fea0c2c18511d115e60028b50830b228c0c2872a840f043c1038a4515b22b4c6a0857891eb106c1f645498a82151c2a484f09183277c52282f1149922c619f8ad29117208440144998932255419b425b80de096c0e947c5914e1f143f4486787ae0e6a426c855112608cc46346d99126231c3e886d910f1131603384c485031c7c3c08893118605ec14047cf90ce08c445847ad846a08dc4264303860605ba0f8c17f03e104ae09587ad0e8208d43e744bf8e861f1c3ed857b0fb90dde25684bf05550dd61b48375111503d622284430d1a03d41bb868902b60e24202480d8fc6228c12f88828eff1244198477185620852351c20f18de085211ec23d0d461dfc12f87708bc3178440648bb886a0ac215cc563057122ce222830e91170da41b583730cb9222624b841b09bd1a1e07286868ff311b43fc487789c6080a406c99710ee098c45d475b9192231c3c0889311821d6c402c8c9112609943e847ed9112))))) (q (q (q (ReplayFast.packedGroup 6 0x1745e2822f024e0cec1b58363092a030418f8b61039e054412a81659076116438d4127805e118c07e8025007a014411f802f0372183c5e28227024d054634e850918c5049e23b878c81fb03f428d8521095e0fb4012841a81fb0c4c17f8051005e029405381b90c1e016c02e8bc5024e08fc0dc860f08c6048c012803d0d5205bc07e8362824f00bc2318025007a01e411f878d0fbe0f3469c8858824b128c0ce408b8f72149a028c02f0372019c5a28463045e022c2b48051024a102466f815902ba011444889c30ede074a092c315060a11d41d3854a80a3019c017822f0372022c2b48b4508c604940ed805103a6149428d840502b231e2092c26f19bd01465a282dd16aa15a4231831503b6074c28484f10a4e23641e4805105da152c18786f1007e049c02f408b88c60c6c0128cdf008a0ba402f8031011602560cf8a7e811700f4015851b0a4217d43fe402b86d611dc368802b08b223aa033c24b00ce008401784630116019c29d854d012a2d540a88b4502ca049420482ed06110596017808b00ce02540b284630a7615345aa81510ca20c040fe416596aa153429d8463005e11d40108151862a049420084090b1e0b9c292815b02ba0dfc0fe82fb024e017c00786930665049e004803106650256033809501ee008434c409588ea0c4c05e888a80cf02545aa85690116118c288802f00ce063c5ea8ca914d6153c32780a505ce149428f868903fa13cc0dc860f00b60094688812309d60a44103406796aa15a4017822f02ca019c2048b4502ba06e415c81e30535019e18a802f0ad22d540b2822f168a06e41d78151004a2d542b4846300ce1424278829b05f20bb41e4812682cb19440dc81e3075e2f320a8c4c301b90256045809502a200940a78a7e82a32f1401781b90c1e3444012814f170a02f4410414f805e0c4c05380a5061e016c02e81b90242019c28481cf04ba0d7c16d4095863629fc045831b005e2d140dc8803012a19445a7815d061a1a1204ac8431041022e125808b012a054401781650042053a0b2c15102ca00ba0a8cb55005e08f42b48045107222d423a8b9300be00c42c78150847b00bc231823d04dd0ae632c86b307920bb2137c569080210240af803c847b08f418a4095812a008404a802f011609bc23185a3007a1acc15b426f81160c4c11ec2ff03f9025634c808b805e118c0dc808b16aa067c04a816b829e05960b58165031e118c6a185a305ba30c44b48c510026105c4b385690c9e0cdc444414f8ad2118c01e8a6a812b15a40a78651007a0ebc15c81e2811700bc0dc808b033e02543078bc51a22089e23185a3007a1b4204ac02f037202540cfc83917ce03da04ac095029f09bc13a8650812b022c01781b908c6200c04a89170ca102560f1884304aa147c29184f10599022e01781b9008a0c6c45a8313178a183c68882ff08c6009403c8051808a22d401ec51f0a4613c420d8c4c805f092c01e802f0762025401ec03d07de092c01e808b03760142065c25f03ca204a028cd0b085a1184221816d0a160144049c56914d5014621684610886342c0b6850b094e31ec647860f088a105c189808f08560c3c43081cf164e2c94065837d00a22c8c072879a807b092c1238093058a022c01e802f045e0e440e58d2d021b178411e851708b217fa049c02f139e0cb4017802508c61444045808d007a024c62881cd18f60e440868be705820b0c62783ed0d821d4c240814f0732089c16a8b0116061d4422c819e81eb0fa4606408b8496022c01780f5076310b42308445193d0cc6362855b047e0fc207ac0f507de022a07ac02f0636076c0458b55085a092c23084450e2e10b42308443082e342c2b4844b004a129c28580dd01ea0cc43ef86f0865b17cc0e2408b81160b16162802e858f00943d942c5838a17cc4e7408b81160256694802e81270b140498095058d076e13a84630ad20c545f38475012a06bc18e82df0bea149c27883c90b91022e045832d031608fc0e281ad035e076c271841907610cb6125808b005e08fc0e281ad035e076c0d28b5509c6072c20c8d2d109e17843e0823d08b2325458284a10659076e0d7827508c615a436082df13360c541e485c908ea13c209dc1db03a5022e017831b1a5100be04583ef005d022e0458b070275112e2b4854f0a0e057c2594407804a142a09dc02f011615a409d818f02da0e446a180a9011210b40e98d090a12126a09dc02f01162d54117813b09da1494253827512ba3194491896f05350ae60ae8406827700bc0458569085a0ae420084090a3e057c09d42b9805e06ec0458b55062a2f9c328844b01ba0ae2225c83d07922c9c0fe43ab82ba1012045c02f01160fba138c68d10361602098c13102662752045c247011503c6631806f0c11022e2488271005e06ec07880ab191e31ec5b281cf0626023c1d5844b1a1616042538417088a022c1878b271856032c3468b230d0e1e6a253c42d0a36148426844958c960daa248c3ab005e06ec07880ab062610ac225c4ed09de11744cd442b9a1616042228066875700bc078842d0a3e148c0b6813b84961342078c3ab01e2072c18d865114de28d409d86b318161962033cbe703a60d5403343f18de61b1420781f10dd103c6125802f07561424138842d0636134429181cb0ca229bc51a8a810efa03c409d43ab8636) (ReplayFast.packedGroup 6 0x36e0d588b881872a2408d40c18a72152204fc1f503ee118c18581b48117135c1b84079886a0ac435840618e6607a4455400984960022017c99d001d00260078061005e10d458e82ad001201e42308443088a105c1f78d0b0376163c012850b06ce022c1988a7e81171fc4421816902c62abc138833880f301841f7800f086a2c740038d0b055a06ec18d83af07a615a4045406180c2027c007406180f206e411f800f086a2c740038005005e314c0308d03036e1044060808b0aa215a418d83f1135229dc541814d05a612fa060c1a50006147c291850b094a0e1427884de80f3003c03c81ab013d01e60078079013f203c0e24079835a06bc03c809e817715a416f88d880f301e4007843504ea07340ef8465055615a443d409f835a06bc007843500f200bc030819304ea084c0e581dd03be11945f180c30a460d9a04ac131022901860078149133a147c2918060812307a43e44079972a003a038ca2916060d1c57e4061834a000c2f884a507da077c1c24041855e003a01ec1ad064d00be45d800e80570094259400f805e06fc000c03d0552003c0008247047e00bc12581b9005600f41178061008203dc3d4851912c606440dc8031040a017c42e85c08083064403384e30a9a150c42181cb008225da033c0090b1901060c8803101c6024402f80410d262e3c5b88c5d0309018601e84e3001e00042a1823f005e01c40308067030e0a62030c47500c20c540c3811680e300bc03d824b01b2018407b802b0bd9019e0178b450636062c09d406188ea0c540e682da80a31c7c0f48892801f01840178001047e06e4015803d00a2084c007824b01ee14644b1400f89c6150c42181cb03c216e437b887702b20024007839b00be2454195807919be059a028c03d000211942088061005e150c2a38247049606e40158053040a2174038805b18ee2ddc6998b2d04ba348c0c781cd00a203041f087df00cd01c6018854700a6017c02085790b820cec69181cb00cf337c1be824d0ce61d6a030c02f0002091c11f824b005600f411784e300ce084c030805d00b6029c0528381039e1bda030c31508ea0182033c07b048e092c018806700b6029c052881500a201c2033c07b062a00fe23a80f70bd9000601f802f00ce017402d8001030e0f42000c02f00ce016c02e803d007e091c11f802b012a337c1098c7700021fd40878369110a19cc45f4095805e06e4033860f007a00fc123823f00560294053805b00ba084c3fa8123021e0da43c6874711e6152c41b83c1012a0c4405e86bb07be0ff41cd8b9b0a8a030a04ac3e11039019e01e803f048e08fc017824b037200ac117806719be138c10980e10c22072c02f80090405019e271831b075e01840c5829880c3014c070854b0dd2103c36280eb111a042c2d085d11962239a01fc205005e091c11f824b037200ac01e803f0c1e016c0308cdf170a064404a8687039e217403340958062014c5ba8d3905d6162c410875a80c3016c30780970062029c052885d024621841878465083e01c4094849317e60f2c4a7839d05b601840e780950cb6161458c409591e6025468882b6812b0ad434b84a1141a161452b407181ce0cec34381cf00ce03f458c8d37132e2442033c24d1a6e19ba01fc205005e00c412381b9005600f45a2805f0c22010401f806719be0c3432882eb0d3229a429e83dc80cf00fc18a885d061d00ae015802f037200f402282a9191a0252028c1cd0d0d011602288b480931884527402b805600f4154402b80a200bc123824b0092011401e822f08220b241658191011e082c033891506ea1d5c0158757064a01c41d4864101b6195a033c1b9040a2172028c049005e02940538247047e092c0dc860f008a00f420884e305920b2c18882ff0ae6014414c837507c2009403c878d021e03141b94051805e0114024803d08220b2c1b682c905fe0c440dc860f00a2091c11f824b045e0814232841f00ce027c19d80e30d0e073c0b2409f8246011420882c9062215cc05280a700a61e3401280bb0cda0b6c1b980e9039e0cf40898449196a328431e87910ec21d543ba85ef013d019e2b9804500ce038c34381cf021a34da033c0a5014e017404b802500f2230405d8281024e067416d81290b6a0184309858513f227b45038779052d014601e802f047e091c15a80450822138c16482cb06220bfc0fe80a7048e08fc6888079073a014414c837507c101461238025014a029c11f8053045e033405d84db10960b6c13d8d0504c2073c59e876a8093092c01781b900a2011401e823f048e2d1402f800900620aa4024806706761e6c0a786590d69053e19d86510d8a208422c883a80cf29fc1a786f08093270c5f3804900cd049e5ba8d3907be2e6c0e940fd9076265c35b406783961baa028c02f03720c6c1d7802f008a00f420882cb00be00c40048b45047e0aa45aa897f00a20dac0a481d3168e126408786f10f4d01465aa897f09c610441fe83ff062a0c1c14c821305ba014412c8369154e05ba028c3df00a21cec17c878c80a31bc40878025071500f601e802100a100f61258051007a15a453584630a3e13cc292802f17aa02940c781b900b60e5c091816b0d1200942ca866c807b0144033803d19be00940a7403d804a00f428d85210bea23d201ec02f08c6019c07e8025007a01440dc860f00b6)) (q (ReplayFast.packedGroup 6 0xa0c2f4865f09b21f94047852f09d211643e840938f92021c37187450ac601dc3f6802103ca1e9430787d1034a06ac22c8096811f1f243a2801f0fd21efc03b87ed01260f243f38503011e0f4c4064093810e1b8c3e48745003e1fa403b80930fd9025e32a87b0811f0f9404386e30e8a0cec03b87ed0f92007c3f4856902fa158c133808f0f621324089863e811f008413984dd0372023a043c7c9010e02bc04b80770fda118c08b88b6815f1f2403b87ed015e021e443808703d206043a282370f4102be3e481e9096e092c10a84e108c623dc15883f509020492054c17d00ee1fb425b846311ee11b40f284550ca608c4110883507e9021e23687a508d61f845f381ab0f6208cc10e85e90cbe0a343e8401f846e159403b81f10af6007c11081e50fca08fc06d87a4805b088409f8887003a1c440588892803b04fc443855b0f9221bc088877502e602bc007823f04420074016818c803b1dd40c78d431142007440c808d101e02a200ec3e901d6132400e8087049e03ba057c0770fda00840578569028a07240e081a5088e1b04001846f07d905160c7805d0032070c36081198c9e1d9a057c0770fda04fc44380af0032070c44986c108b20462057c13f110e00b43ba80770fda156c23181c9038202bc22a81a501161954110413f80ee1fb409ec4630742092c0bc402d8f8a157403b87ed063600843ba81f1044204f40168818827b1f143ba846d1126116466141198f8a157403b87ed00421dd40f88221047e331c10780bf011e03940da881908da330a047c23f0ece01746478463011501de03b8bef0f9101de13289e080bf0e1c593403789e20772000cb0708c600dc00083130636023c0c3811900b60f3461d802510ca1d4c19a4001832200dc03c800b0002070c02186c10093183402f4037801601e400081c880172c1c23180370a4a148428d8077063601e4007868b008e160468584d10886139c4c7800b02be000c4a681450412250c4a382190dd1011e25483f4806f00dc00c83ac806f01e40238049006d01e603c8b948093011c01881bf0429011e583831b08c62c7c007804909c2159c22e83f507422df40d3848107b2085406c8835185e04fc09e81510a16011c0aa8b4505f9011e231860b008d055600781c082a3257449089370cc212144be40498b02110c29f8d0b163e003c583831b0bc6142c3688048824b28d45428667024901de00c807681071c4440c88a901061dd208fc16d0081037e351820f03f2074201bc0df006d028e0f480a2821b06f45f34109835206945f340f3844a1eac0d985370d1e043200fc56502fe2d342be8577054e007c23c4083810611b40f380f2814705ec02a855f046e0554051405982fe01640834027806a003a00cc02708be11740df80190556138c2a6873c8033047c0848313004e117c0df801908ca0e0c27a401980ba016c0de802708ba117c084811f062600644b9815080330054171806f16e60d54593801907421434100832e82a30bdc27182aa8213009c2d1845f08ba0aac26685b109c5009e0de811f004e0c4c02d805d17ce10b42c08d0b08ca11140a88014804f31ac29f81bf012e10b42c08d0b08ca110c2228b85004e04242ee85e30a1504260848b85017a0952084c465123a04244c788650091009e4a68a99147a142c30f80bd154a16f454f858705de009c4f7411f840e047c188842d0b02342c23284430ad2101c4744207837e117422f83a105c630a208fc2070b46063c5a98d43002610b468481d3023e110c2018410823f19e408f420780ba0c7c48a4205885a17e2101c0c5091d07f61e38329083a10142a08cca83eb203c00741e18dfe1b3c2348730822f045c0ddc00f08660dbc5e54115822a0f5a0a3c55d03e1045e4c3800880ef061c63d8146808301dc020807701ca04a458e800e816f088465386630b42041c62a81730f9101de1258077085a323c31281bb08aa08bc08b800f163e10c44ce891d0b02001c30780b707b6110c22281d303da142c284852706fa15440e281f507f608fc0f041f58fb634ac3a487ff0f9a1e743fb41e18c6a1d343ac41c5838a275c43a41c5943e27d40978abe80ef01dc0c6c57f001d04a621a800e816f2c2463d8007060501de0078435038a20b401780770a3e148c0c64077822e071411f824b048e00bc0078435105a084c11780b703c217cc0a483db03da069404b831316122e5400a8c8f000a001c176825b0be22fd436e86a5025215444eb8d2b07f618d42e7865f0e9601dc3d7829f0f6907861098435038a06bc5f1867e822f063c0078b09172a200400381d3133a142408b41dd88360b2a0edc691039106e628e8496834f0b7c478406d871e01b20c9c29d0325067e14e819f02f61c620cfc29d03261dea0cec1ab17cd064e0c185a8831b12941c282aa830b31243a0416b8c5e1dda094c1290d9105a61f183e707d223f20b3c3c1027105961dc83b70e65058e37286e3076a1b9a0a7c4150742139a0a6c4a5036d047e009811f03a504ee3ba81e90d9d04a60948a8a826310ec3514129939a02745044127955627c417a8a9a823712b428d8521116103f607e859080d701ac12c41178ad2236208ac47108a5044e11a818c821f156c3cf410d89a60902085c42f07d5012623b804881fb08dc23f40e78c76207a04ac095119903862b483c9034d) (q (ReplayFast.packedGroup 6 0x11d445083e9010a16ac08881cb10dd02460d581cd0729023602c80eb01da1bfc06d872c81130244371404b80961caa01ec03d07ed020e45388ab10de007c33887c880df07bc10f4059810601640378917106501be02c8083049222645aa824710d620c429c8755105e0a143d2821f02b618c40a385d71012065c11486b91025016603781e701121b8c340808316aa092439786cf0e62226448b82470a721ccc1428059043e056c37f86310452065c2eb81ed17ae1c32044c86b010501be607808280b3199431a865f08da18e431883b907c6156c11a85d3099203ac65c8ca718722c6c0378059087a115c27e80b480f7092c03d40838006020a03dc4d301e501de280855900e608bc3804073986e04e433480cd0bae1ae4108406f84da14d202ec05d0f5a1d94119862880bb1f3c3cc405b81fa05ac3ca4015802a22340c2404580e20d341a08afe808309dc01b403f833e0fcc0c9403984ea05c201bc0030ca100b64fe81c8805308fc014401582e605d40bb86ca8007000c00a8465025200861f781c8802b000c00a818f100205b464784c503a631ec231864f055a003c65d81da800700540c7803900ba203c0078003160e0462001c019101e005c0078015031e00e420884e30042029400c805b00ba000c66880de80070694001805b024606dc0b78223041d008602d805d031e290c5a980ad16ee14e40db808903fe08b200ac039002a008400c880f031a005c5d38037005a006427b8c1b0f0a0a2c0c885e1157100de5bb846301162e9c016c043042a083c04680bf007a04c2010c0ab002b00e401083ef002a05b40394015806e0084232812900720fbc4ce84e300ba016c00b8313005a005449e807709ba037c6294037807200841f78465025213dc4ce807b006e011401f8312806f1534010803907de01ca010c02108c600e4020801900b630f40fa8313002e0694001806f005a00546278036805b0294053805b00ba00b4107406f834a000c05280a700b6017429c852300ee0c3c0378b2702420b6c0628b2480ef069400180a700ba24f405d8077098a0dec09180c9079d02ee07c80fb039a314a020c03902da01cc02081c1088e0812046c1cf0d3d00e62198465011a016c02e84330a4a146c29080bb05560ddc20a848d056616cc06181a5054a077c07b80f10071030e046843301760ddc1598019002d02ee290851b011a0064252880f002d023604680bb0a3614840b684b3082a129a05dc3ef011902563768580811b06ec0e44017801e070a005c08d002e002a046c0cb001d002e04a88930ac6118c00087d102ee030c68881e90e3e002c668808d10aa1e0418e80eb018e105c282827f0bd2167405d88c70ace053c47b40bb94e61abc46288bf06ee02ea061c0cb0f79005e04a80171a22000407440178002032c007800b012a118c00f80d7041e23dc0f9884d002d002e04a889308aa002c3e88177022a03bc08980e5045e030a08ac0951126118c68881e904ea1c7c046831d082e20b41024113812a224c00587d102ee115407784251045030e0058095003e030c0e086c1088e083c0fd83ec8187006406140ef812a224c00587d102ee115413a80e90f86119c2358205117a111c5f340e9812a072c00f40e59126208c688893881af1b040e140cb812a118c15682b1101e130c10a811f0011030e23180cb01860ab415886bc8187000404a88930e3e07a43de809511261c7c0f480cb003e072c00b882308da0394065809511261c7c0f4856301ae06940ec8b3f0c9211ec22a80e903160724061804317d903a604a88050d820724021804881af025407280cb11261224583801f175a035a072c0cb012a224c38f81e90302231418d80e50ff2208a072c095112607a453188c5030203945f386bf1179039604a88930356035e42a82310f01032e04a88930ac61c7c0f48181045e0a0c2f5864d08fa22f42f28b3f0bd2173c3c0823f049621544638c11034a2f9c0eb8822812b303c38f824702960c6c065839d0296231404a80d70fa21a2c0c488c90746230a06bc39d029623141d983b9074a22fc46488c30ad60a24283815917a6149a065c14b118a15840c183f90c6618dc323864d17e2208c0e58b5f169621e43e88ac5119102560a480950fa1031e1188cbf10a902de2b18555115502be12581c281530e1c639855700260cdc0a084130a461192051c2c117fd027e08a84f0812710b4685846107121042047c1a111661182041cc610ddd01de00c845b0cd901ce02081c8805b319403780c6802315bc1228010803f007c016825f003a1dd2016c76d003b0074117802d003e05cc12588870ab608fc110825f10f2044c2f4828300ee1fb406580a3192a1c340d28072805b007411f802c803b01dc3f6808f08c6024c016801d09ae224c041809799a206845ee409380ee1fb404788870ab6007c12f8237012e220c261887908b2024c10a820f019a039406b80b7013e032a04bc01f01a6023c443823704be01dc3f681730126035c0f480cb0e1a01cc0d281ab0d2a0882049c0770fda118c07480eb01160882047c0770fda021e23188b6803f021c00f824b0fd5021e03b87ed003e1fac23183a10ace12dc04386e30e8a00843e480a90f4a09d4307844f0b61007e3e480870dc61d1403b87ed003e1fa40c7808f0c9e2032047c7450f9208dc0be85630126) (ReplayFast.packedGroup 6 0xbfc010801c809b0e1c0348060803b00bc496898900a2003c0268a1900ca009449283e507ce0bd409787e30fce00743f24065804a01941a5898880cb00bc4964051804a0f941f1806511b6020c1f283e300ca24141f283e300ca236c012892511de0bd4028897907ca0f8c1f4806511fe0bfc1f38907001e26241a98bff014e02b2028c06500da003c1f283e311de278c028406580ca00bc492892d025a255a032c06500da25e4012800f0a660fa41f383e30fd21fdc3f787490fb60a8c3f9835317b61edc67a87ff09722ffc2c980a305fe0582032c06d12f2009400783e707c6019405587e90fee1f6c02882a30602011c21987f3009a0aa408d8086815700bc055892480cb01b40178025124a0fa41f187ef11ca1e4c03282f501a624ba032c02f004a0a841f483e300ca0d9447c406d805e01b40a4409f97da0722041c2a311dd0146012892505e20bd44ba402f805e00ee0128925016a00ea00ec1fd0a720072017c02f001e0aa4261800e805f003c017804d88661484232402f804a25e400780bd060200bc02684330106146c028404d87ce0f8c02640838552003a017c00f0866020c15485690a3600bc15584a510b901b62ee800e809b027c46b402180da0e341ff83fd0042013204fc3e707c623b415189028107082400740258106257c04f892512f2003c21b82ad06b60cec61e8361125a244c4c4898d004a0b4c4b884c712d902b61f283e317a22422041c00f12be10dc156899d096a020a023c42f014e011c23240a9888e160402383ee803b14dc00e409f92be25e4054800f07d20f941f383e3086e027c056839d016202cc46d88cb11ae122c08e82ab06ba050c16088dc8167027c570818b02860474007843707ca0f9c46a82ad06ae24ac1ea40b1813e0e74570800f07ca0f9c26380b10316050c08e88d506ae0de2058c4c7013e0e74570800f086e0f941f383e3055a236c21088d6815b003c5f08988813f2494007843717c20ab41ab809f015724b40978988813f003c5f0843707d20f941f383e30fa61f6c3eb87d9013e0b0426383928153003c1b0895e814f020c1f740a5859e02944bd409f980614e40fe406587d20f8c0b4832911f1017e1f483e70e09009603283e907ca0bcc17080248077002c4a2402587ca0f8c17983c2801f26444a2800f12f200942638b09000e0bb45ca803b086a30f400180b1013e0f9c1f18735013a244a01dc979086a30f448784c7123e00ec1f483e7161222ec003891912360bac15e83010b6a191459982bf124e10e403c83ee804b24944b8800f1322251400582f311762e5419d802513020d444c4402580ca0fa41f283210c32185c2cb85bf0c0e0a542058025034624a2012c933057a24c2007c979128a249402f800b05e225c4007895112ae02ac4a28279131a2644012805f0156003c27280ad12da0bfc17384f707d20f8c47d89010ae222ba02fc991124a003c4a580ab12ca00941f483e512a602a44b08935014e02cc2da840d09062c844ad805f12b2019414a40a987ca0f8c2898133015218b41e240ab928a249405c800b00fe02ac4af40b9885a003c05bc89508c902d617889708163030460140ad859e190c14940ab85ea2622012c991128a00944af40a98b7e24d4053c429034500963158925068625e419d800b05e225c40128980814b286c149409f81c21192049c56d084502362b38be70c16189a038c42709e90116022807114560cfc513408981fe040405c4025804a02a2043c025013d020e01284a680ff00940494079804a0812030c02504050166012877e80a30094278404d804a1622017c0250be9008e01285f680430094026401f804a0bda00ecbf50652202a005c07f005e002c03c800f00fd004e00380130079002e0018021003a08fc041802100b2072c00f801d047e092c00581e903c1002e0108023003a04ec1258711115202c40054023810e008405b80610112007402c824b0276014437f87310e22008c13282170bca06945f381cb011901460108087014a008400e813b049607a445480b100a1023637f870d0e621ca426480f4810f08fc00e4083814a1bfa010cc0f00b2091c0104081895e1304155407f8006007600e80590043245c14381ad035e008427184190091007602c801d000201fc0e181ad039a1ab4154821480ff00041f7404b800212240d681af039a1ab41718214803b01640e5813b00b2007403f8711009632fc0d580db12160704396805307ea1aac398404b811201fc38681110e22158c09d808d003a005437f823104fe17a40cc859d03da0204083813b019a034c10884bd009502060f0871080ff04ec02c81e900fe067465f80db1216228445283f500a20b5c454407f811207a4437811104d204ec00e801500b2029403f80eb0102160c2d3808700c20a3c0258083097a15b427b84230436117c452831d07ce01f40ab40a583d22122040c0890276177c03f8583010e2ed4030407f827607a4424807f00aa014203fc1e9027603ac135869b011205ec02c80a50206033406880cf03960074437811100fe02042ed85df0b9e029c0ab408182221e5c128407f813201fc040819513b1029e02c83e90a62042445040a5827603ac135808902f601642cc859d0b9a175c05281cb01d609ac02c801d10de044405385ab00fa054c0f1852b173d029e2968256814b)))) (q (q (ReplayFast.packedGroup 6 0x2e004807f001613da03fc1cd0012011c01dc03b038206b4022407d8ede0aaa022c20f008a085203dc02717f901e64e2801915f501de000800280eb2b7c0004073993e0002001c0030d3101c6001866a80df000c5f6404980060122036c00310a100fe001803e809b000c02640678006019a034c0030d8d019600186f280bb000c5a2405780061cda025c0030e45010600187028073000c37a403780061b4a018c0030da900be00183168057000c18a402780060c6a005c0af08a20b8a003c05d00a100060018027000e000415d80308003092c0138037001606bc000804b0056227c25b8677085a069a015c027005e00e400080650e1e05ec015886d0aaa098c020804b004e00bc01c803700020efc1dc82fb113612f467884f71422133422f806c8097009c000801d113e1554017802b049a0e7401c870f00ca05ec43680418f1e01cc25e82fa805f009c02580368057009c0e58036801702bc1258062800f009c01b81ab197e08fc031400183d2010400081cb0e15000602080010e4e002400e802f041e085406a80bf000e00f2000c277000200e412f80650ac601a4280878f05f6002c1e080770e2612f411b8056800301040e5870b00160024000872704c2140413b806500d20104037800701b2038c01e82fb0a8e0eec048802b0e0101be000872704c214042b18215041a12740f685150cd2175c129406984ee05f4032402780e2009c037824900d101c601382e50486052c038406f96aa072c0384069804e01a45aa831910fa237c4358917048e14a43ed88e104c62a5a013c24900ea1d3c4358917048e226403780a30a7214dc14284ff02b2009a03ac1cb00ea1dac435891700f21d0a03ac07b03960b944358917048e071c03a87dd09fe238a03dc1cb05ca210443589170f5e13fc42f407989fe1e2a034c86b122e091c0a5824911320a1429c853702b201e43a780a300de01c427f802780d21eac12e81ed00f6079c37e80270e4901ee41485d3100d01e65f3819d0396069403c878b11c6043c65c885e80f32f9c0d2819d00f2237c43e87db0f0e2edc42d4079833a01d427f87dd0f5e071c3a140758ed621fc0e3884080e31c8c0f3882680df1b840f387a280d31c2c0f3881080cb1dcc0f486cc80c700640e040618012025202ac8bb159900ce0018032808b003c2e5403b821a24ea01cc6e103d21f1a01ac45f097500c60048050805f011c06b40098376000c1238008804304ac0284019837e0064216844100e2068200cc021008e06fc216801907de15a403c8487089601fc2028401164e05740478314804306fc010845f008e02da010c021005e31ac03f86d0805f002c0108a7e804f154c0b9806e804b110c2c040238fbe0abc022402180320c6a00dc463004500563538770801f009c007842d006207044fe844701560fba007c0310391001e0018031000a001c3438027001e005405081d2802b0a2c11286c1039201ec085400f800a00c4013809f039601440028031004e029400386ad0d0e0334032800f03d209f412480150cf6006c36181c908ba117c05587630dad006e124801504621b6c0e4845d08be02ac3b18706801f03340188005000e1a1c3568027014a092404f806500d2075400a80350036003c33d870f0df61b2c36f80eb022207ac0e081c908be171c2e285870b6e066c017802513b600841de803b148e007438e4021822201d40318021007217645da871c804b1c3c15182d113be044437d86cb01d601d40318025004218f431185d9196e2e645da80890e2a1c7425b8092805f00bc4d1899300c60a8c03a400f8062029412484e10036003c3ae8239108e0154054400f819a00c400280070d0e1ab401380a50492027c0328015006a006c0e4845f001e18a417d87cb00aa03ac0888105005e166c03e80850132169418e88ad026a12ac04687c0801f092404f8065039201a422f845d0492005403087730f8e0444056800f014e00bc04c8994801f026c04e800e815b092412680ab896e00740d3406189c2018402a809d047617542dd819b13bd018622a84e100c208ec054c5d50b76066c4d2406181d604142cf860300c1029e07581050b361694088802f00fa026418e813709560d244cc406584920054053886d10e21c2441f876901d60154082859f0c060724436876900aa0192053c1e90cf902960138031012a0722051c72703ce20aa04fc1c90382111c0db401f89a6117c00f403b8aaa059a015c2310df9007604f80030a46147c2928215005600ec00e81c28057147c291802b00fe17ec03c409f8006149404f842d0106070c0d88048813f148c28f84f3106a0d6415581b303850226381871904621b4a02bc72503d22272028c00300a2015c4d784fb011230f454d4089811213ec15089f1024e0bc45518aa107fe11942a78b2681130c6c551405780ae2ab4029809500ae2ab422e84fb00e213ec39e846480af115402b408780561182041c42d039101b60ae831c80d309ac1338269107d019622a806185b20a8c005405f81ce127c623405180162992026c16302ca21cc39c403b83860724021814c801f003c044402f801e15d2012c00f0b5d008600785ac803b06b404f400f801e0094017802112da007449683450646029430a898d0bfa017c054893e803b003c4bc803b003a01441ff804d130100864bc80510076) (ReplayFast.packedGroup 4 0x240008433085a020c0e1804300910006004800116961192000c0090006070c0d2800100a2013c0348561005a170c021805d00de017c0d782ab0962083402284af180d000e025803f0b02111c22a800100120144002804f099631fc02f846b17ce016a000c0370012002c21a8003004e070c0008d29035606c40378054801700240058077006e070c0d8802719be00cc56f400b806e00240e18cd1036624f40298b40800b10b422a800b001201040028031004a012c661806908da025c01c4005803e004c008800908ba10b400c81c1036e00140018027163a01ca008cc530021004e004804709ea004c01d8009085a01ec434802f00320054039401f8012011c27a845d003e0fba029cbe3073d0136239843e809700245a583ee8083138401b40118012018a005c00b002200de00c80608023012c005805708b20024036800b00ae00dc0088002806f00240e480530386012c005805708b22d7c5a58037009a009c407804119be01e449e844d01f6197202ac009039200a402e81d2806f08d401b40118012019466880708017012c004800b002201ec434802f00ea015400c8c9e80ab0a8463580550c0200da03ac00909ee337c39f807480230924042400b801601fc00884f9010900460238011010b0194001407f8016002462980630385)) (q (ReplayFast.packedGroup 3 0x6da002c1d3197e26ea001c005027a00542b48b070012000c231801b000e0bb42028b7502b607140458020800f004400f851b0a82004c015801d07da0b040118015003615a42318013005600741ae80590006002409e800b000d008e00e83ed08a200242b4890d0455007e2318013005600741ae856907560c3a008c01d07da002409e85690a4e004425281c2803b15a420b80811335006e2b4813d01c2141c008800901ad0056261801501ba004a00ac46300121dc2009c00516d10046217808680170cec011400580120072001cb5500030004001845d0012011c27a801b07dd000e00480010c360b1c15484f68003) (q (ReplayFast.packedGroup 2 0xc0008047041d000e0048001008e000410a80bf0006003c01e804d006d000600080090391000e00480010392000c01b80010382072422381b7006a0034035807d03a5000e00081c903ee00dc00083f5039100064078001003201bc02180168003002400080030032019c02e81c30086001401481cb0822) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18921 : (runProg 6 (evenMask 217) (s18921,get4 s18921 0) p18921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h44 h56 h70 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88) u94 94)
  have u118 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u94 94)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u117 := (R u118 (R u113 (R u85 Z2733 85) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s18921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5189,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1280,(R Z7013 u70 70),Z1280,Z1280⟩,(R Z2501 u108 108),Z3654⟩,⟨⟨(R u15 Z305 15),(R Z5671 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1630,(R (R Z7548 u40 40) u88 88),Z1630,Z1630⟩,Z2912,(R Z4015 u102 102)⟩,⟨⟨Z579,Z5833,Z579,Z579⟩,⟨Z2006,(R (R Z7843 u44 44) u108 108),Z2006,Z2006⟩,(R u63 Z3128 63),Z4831⟩,⟨⟨(R u15 Z766 15),(R (R Z6655 u44 44) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2295,Z3357,(R (R (R Z5012 u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1366,(R (R Z7132 u44 44) u108 108),Z1366,Z1366⟩,(R u49 Z2543 49),Z3722⟩,⟨⟨(R Z377 u40 40),(R Z5717 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1712,(R (R Z7662 u44 44) u108 108),Z1712,Z1712⟩,Z2977,Z4528⟩,⟨⟨(R u79 Z657 79),(R (R Z6074 u40 40) u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2104,(R u118 Z3214 118),(R Z4861 u100 100)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6747,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2350,Z3437,Z5091⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5588 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1424 90),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2621 113),Z3774⟩,⟨⟨(R u65 Z441 65),(R (R Z5755 u100 100) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1808,(R (R (R Z7724 u44 44) u94 94) u108 108),Z1808,Z1808⟩,(R u90 Z3009 90),Z4672⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6366 u88 88),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,Z2143,(R u127 Z3253 127),(R Z4910 u76 76)⟩,⟨⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z6858 u44 44) u108 108),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,Z2368,Z3498,Z5131⟩⟩,⟨⟨⟨Z194,(R Z5618 u102 102),Z194,Z194⟩,⟨Z1504,(R Z7502 u88 88),Z1504,Z1504⟩,(R (R Z2694 u100 100) u120 120),Z3861⟩,⟨⟨Z503,(R Z5785 u100 100),Z503,Z503⟩,⟨Z1893,(R Z7779 u40 40),Z1893,Z1893⟩,Z3071,(R Z4758 u100 100)⟩,⟨⟨(R u79 Z747 79),Z6555,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2182,(R u63 (R u56 Z3272 56) 63),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R u85 Z1171 85),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R Z2400 u102 102),Z3596,(R Z5157 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5434 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1324 90),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R Z2505 u108 108),Z3672⟩,⟨⟨(R u79 Z328 79),(R Z5679 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1655 u94 94),(R Z7556 u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u113 Z2940 113),Z4164⟩,⟨⟨(R Z589 u44 44),Z5864,(R Z589 u44 44),(R Z589 u44 44)⟩,Z2025,(R u127 Z3154 127),Z4838⟩,⟨⟨(R u79 Z787 79),(R (R Z6675 u44 44) u108 108),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2327,Z3380,(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5471 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1390,(R (R Z7163 u44 44) u108 108),Z1390,Z1390⟩,(R u49 Z2550 49),Z3738⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5723 u102 102),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1736,(R (R Z7673 u44 44) u108 108),Z1736,Z1736⟩,Z2992,Z4552⟩,⟨⟨Z671,(R Z6103 u82 82),Z671,Z671⟩,Z2110,(R u63 Z3232 63),(R Z4868 u102 102)⟩,⟨⟨(R Z941 u20 20),(R (R Z6799 u40 40) u88 88),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2355,Z3458,Z5098⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5599 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1433 90),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2632 113),Z3826⟩,⟨⟨(R u65 Z450 65),(R (R Z5760 u100 100) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1814 u100 100),(R Z7741 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3025 63),(R Z4739 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z6430 u44 44) u108 108),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z2153,(R u127 Z3259 127),(R Z4917 u76 76)⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z6869 u44 44) u108 108),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,Z2377,Z3553,(R Z5139 u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 (R u56 Z2808 56) 63),Z3873⟩,⟨⟨Z512,(R Z5798 u102 102),Z512,Z512⟩,⟨(R Z1919 u102 102),(R Z7799 u40 40),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3096 u44 44),Z4800⟩,⟨⟨(R u79 Z751 79),Z6570,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2186 u108 108),(R u127 Z3293 127),(R Z4991 u76 76)⟩,⟨⟨(R u56 Z1202 56),(R (R (R (R Z6954 u44 44) u70 70) u88 88) u108 108),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u63 (R u15 Z2421 15) 63),Z3616,(R Z5161 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5444 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z7084 u88 88) u94 94),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2525 113),Z3686⟩,⟨⟨(R u79 Z340 79),Z5707,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7573 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2952 113),Z4428⟩,⟨⟨(R u15 Z621 15),(R (R Z6010 u44 44) u108 108),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2065,Z3177,(R Z4850 u102 102)⟩,⟨⟨(R u79 Z794 79),(R (R Z6687 u44 44) u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2340,Z3399,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5479 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1400,(R (R (R Z7204 u82 82) u88 88) u94 94),Z1400,Z1400⟩,(R u113 Z2570 113),Z3758⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5736,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7690 u40 40) u94 94),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u90 Z3001 90),(R Z4568 u100 100)⟩,⟨⟨Z690,(R (R Z6191 u82 82) u94 94),Z690,Z690⟩,Z2130,(R u63 Z3242 63),(R Z4874 u102 102)⟩,⟨⟨(R u84 Z951 84),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2360,Z3465,(R Z5118 u102 102)⟩⟩,⟨⟨⟨Z139,Z5606,Z139,Z139⟩,⟨(R Z1468 u21 21),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u113 Z2636 113),Z3831⟩,⟨⟨Z470,(R Z5772 u100 100),Z470,Z470⟩,⟨Z1822,(R Z7751 u40 40),Z1822,Z1822⟩,(R u127 Z3050 127),(R Z4744 u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R Z6475 u44 44) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2167,Z3264,(R Z4955 u76 76)⟩,⟨⟨(R u85 Z1063 85),(R (R Z6877 u44 44) u108 108),(R u85 Z1063 85),(R u85 Z1063 85)⟩,Z2384,Z3578,(R (R Z5148 u100 100) u102 102)⟩⟩,⟨⟨⟨Z262,Z5656,Z262,Z262⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),Z3880⟩,⟨⟨(R u15 Z531 15),(R Z5810 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1931,(R (R Z7811 u44 44) u108 108),Z1931,Z1931⟩,(R Z3118 u108 108),Z4806⟩,⟨⟨Z758,(R (R Z6611 u44 44) u108 108),Z758,Z758⟩,(R Z2214 u44 44),(R u127 Z3300 127),(R Z5001 u76 76)⟩,⟨⟨(R Z1260 u26 26),(R (R (R Z6977 u44 44) u70 70) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3620,Z5173⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5455 u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1343,(R Z7094 u88 88),Z1343,Z1343⟩,(R u113 Z2532 113),Z3706⟩,⟨⟨Z356,(R Z5712 u100 100),Z356,Z356⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7645 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2958 113),(R Z4516 u100 100)⟩,⟨⟨(R u79 Z646 79),(R Z6031 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2081 u100 100) u120 120),(R Z3203 u54 54),Z4855⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6730 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2345,Z3432,(R Z5040 u76 76)⟩⟩,⟨⟨⟨Z88,Z5504,Z88,Z88⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z7214 u82 82) u88 88),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,Z2594,Z3762⟩,⟨⟨(R u1 Z426 1),Z5749,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1786,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),Z1786,Z1786⟩,Z3005,(R Z4588 u100 100)⟩,⟨⟨Z694,(R (R (R Z6214 u44 44) u82 82) u108 108),Z694,Z694⟩,Z2135,(R u127 Z3249 127),Z4900⟩,⟨⟨(R u84 Z1004 84),(R (R Z6843 u44 44) u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2364,Z3491,Z5125⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5611 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u85 Z1490 85),(R (R Z7338 u44 44) u108 108),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u56 Z2664 56),Z3849⟩,⟨⟨(R u90 Z491 90),(R Z5777 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7762 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u127 Z3061 127),Z4753⟩,⟨⟨(R u79 Z742 79),Z6539,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2172,(R u63 Z3268 63),(R Z4962 u76 76)⟩,⟨⟨Z1154,(R (R Z6905 u70 70) u82 82),Z1154,Z1154⟩,Z2393,Z3591,(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5663 u100 100) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1617,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1617,Z1617⟩,(R u56 (R (R Z2880 u40 40) u54 54) 56),(R Z3934 u100 100)⟩,⟨⟨(R u79 Z556 79),Z5819,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1977,(R (R (R Z7826 u40 40) u44 44) u108 108),Z1977,Z1977⟩,(R Z3122 u108 108),Z4826⟩,⟨⟨(R u15 Z762 15),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2237 u108 108),Z3320,(R Z5005 u76 76)⟩,⟨⟨(R u90 Z1267 90),(R (R (R Z6996 u44 44) u70 70) u108 108),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R Z2478 u40 40),Z3641,Z5181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1287 u81 81),(R (R (R (R Z7017 u40 40) u44 44) u70 70) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R Z2502 u108 108),Z3656⟩,⟨⟨(R u15 Z308 15),(R Z5673 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1631,(R (R Z7549 u40 40) u88 88),Z1631,Z1631⟩,(R u49 Z2920 49),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z586,Z5839,Z586,Z586⟩,⟨Z2007,(R (R Z7845 u44 44) u108 108),Z2007,Z2007⟩,(R u63 Z3140 63),Z4834⟩,⟨⟨(R u15 Z767 15),Z6658,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2300,Z3372,(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5464 u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R (R (R Z7153 u40 40) u44 44) u108 108),Z1381,Z1381⟩,(R u49 Z2544 49),Z3724⟩,⟨⟨(R Z378 u40 40),(R Z5718 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1723,(R (R (R Z7668 u40 40) u44 44) u108 108),Z1723,Z1723⟩,(R Z2987 u26 26),Z4532⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6082 u44 44) u70 70) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2105,(R u118 Z3217 118),(R Z4864 u100 100)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6754 u82 82),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2351,Z3451,(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5589 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1425 84),(R (R Z7250 u40 40) u82 82),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u113 Z2622 113),Z3793⟩,⟨⟨(R u65 Z446 65),(R (R Z5756 u100 100) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1809,(R (R (R Z7726 u44 44) u94 94) u108 108),Z1809,Z1809⟩,(R u90 Z3010 90),(R Z4733 u76 76)⟩,⟨⟨(R Z719 u70 70),(R (R Z6374 u40 40) u88 88),(R Z719 u70 70),(R Z719 u70 70)⟩,Z2144,(R u127 Z3254 127),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R (R Z6864 u40 40) u44 44) u108 108),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,Z2370,Z3536,Z5134⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5623 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1510,(R (R Z7505 u40 40) u88 88),Z1510,Z1510⟩,(R u118 (R u86 Z2797 86) 118),Z3863⟩,⟨⟨(R u90 Z504 90),(R Z5788 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1896,(R (R Z7787 u44 44) u108 108),Z1896,Z1896⟩,Z3080,(R Z4759 u102 102)⟩,⟨⟨(R u79 Z748 79),Z6558,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2183 u108 108),(R u63 (R u56 Z3273 56) 63),(R Z4983 u76 76)⟩,⟨⟨(R Z1180 u88 88),(R (R Z6949 u70 70) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3613,(R Z5158 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1330 90),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2510 49),Z3680⟩,⟨⟨(R u79 Z331 79),Z5692,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u113 Z2943 113),Z4176⟩,⟨⟨(R Z590 u44 44),Z5868,(R Z590 u44 44),(R Z590 u44 44)⟩,Z2027,(R u127 Z3162 127),(R Z4839 u100 100)⟩,⟨⟨(R u79 Z788 79),(R (R Z6678 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2328,Z3392,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5472 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1392,(R (R Z7166 u44 44) u108 108),Z1392,Z1392⟩,(R u49 Z2551 49),Z3742⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5724 u102 102),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1737,(R (R Z7678 u44 44) u108 108),Z1737,Z1737⟩,(R u90 Z2995 90),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z683,(R (R Z6150 u44 44) u108 108),Z683,Z683⟩,Z2116,(R u63 Z3237 63),(R Z4869 u102 102)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2357,Z3460,Z5100⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5600,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z7265 u40 40) u82 82),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,(R u113 Z2633 113),Z3828⟩,⟨⟨(R u65 Z452 65),(R Z5764 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1815 u100 100),(R (R Z7743 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3037 63),(R Z4740 u76 76)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6455,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,Z2154,(R u127 Z3260 127),(R Z4919 u76 76)⟩,⟨⟨(R u86 (R u85 Z1051 85) 86),Z6873,(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,Z2378,Z3561,Z5141⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5649,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7518 u88 88) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 (R u56 Z2814 56) 63),Z3874⟩,⟨⟨(R u15 Z518 15),(R Z5800 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7803 u44 44) u108 108),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3106,Z4801⟩,⟨⟨(R u79 Z752 79),(R (R Z6582 u44 44) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2188 u108 108),(R u127 Z3294 127),(R (R Z4992 u76 76) u100 100)⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R (R Z6955 u70 70) u88 88),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u127 (R u79 Z2437 79) 127),Z3617,(R Z5163 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5445 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z7088 u40 40) u88 88),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u113 Z2527 113),Z3697⟩,⟨⟨(R u79 Z343 79),(R (R Z5708 u100 100) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7590 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2953 113),(R Z4432 u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z6011 u44 44) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R (R Z2077 u100 100) u102 102) u120 120),Z3196,Z4852⟩,⟨⟨(R Z810 u76 76),(R (R Z6714 u70 70) u82 82),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2342,Z3417,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5480 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1401,(R (R Z7205 u82 82) u88 88),Z1401,Z1401⟩,(R u118 (R u113 Z2572 113) 118),Z3759⟩,⟨⟨Z406,Z5737,Z406,Z406⟩,⟨(R Z1762 u100 100),(R (R (R Z7692 u44 44) u94 94) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3002,(R Z4572 u100 100)⟩,⟨⟨Z691,(R Z6194 u82 82),Z691,Z691⟩,Z2131,(R u63 Z3244 63),(R Z4875 u102 102)⟩,⟨⟨(R u84 Z952 84),Z6839,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2361,Z3467,Z5120⟩⟩,⟨⟨⟨Z141,Z5607,Z141,Z141⟩,⟨(R Z1469 u21 21),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2645,Z3832⟩,⟨⟨Z472,(R Z5773 u100 100),Z472,Z472⟩,⟨Z1828,(R (R Z7754 u44 44) u108 108),Z1828,Z1828⟩,(R u127 Z3051 127),(R Z4747 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z6495 u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2168,(R u63 Z3265 63),(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R Z6887 u70 70) u88 88),(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R u85 (R Z1075 u81 81) 85) u117 117)⟩,Z2386,Z3579,(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5658,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7527 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2850 127),Z3881⟩,⟨⟨(R u79 Z550 79),(R Z5812 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1933,(R (R (R Z7818 u40 40) u44 44) u108 108),Z1933,Z1933⟩,Z3119,Z4809⟩,⟨⟨(R u15 Z759 15),Z6614,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2229,(R Z3316 u120 120),(R (R Z5002 u76 76) u100 100)⟩,⟨⟨(R u90 Z1262 90),(R (R (R Z6985 u40 40) u70 70) u94 94),(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2454,Z3632,Z5174⟩⟩⟩,⟨⟨⟨⟨Z35,Z5457,Z35,Z35⟩,⟨Z1355,(R (R Z7113 u44 44) u108 108),Z1355,Z1355⟩,(R u113 Z2537 113),Z3716⟩,⟨⟨Z359,(R Z5713 u100 100),Z359,Z359⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7647 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2961,(R Z4519 u102 102)⟩,⟨⟨(R u79 Z647 79),(R (R Z6035 u70 70) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R Z2082 u100 100) u102 102) u120 120),(R u118 Z3208 118),Z4857⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6738,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,Z2347,Z3433,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5505,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,(R u49 Z2597 49),Z3763⟩,⟨⟨(R u65 Z434 65),Z5752,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1788,(R (R Z7714 u40 40) u94 94),Z1788,Z1788⟩,(R u90 Z3006 90),(R Z4596 u102 102)⟩,⟨⟨Z695,(R Z6222 u82 82),Z695,Z695⟩,Z2136,(R u127 Z3250 127),(R Z4906 u76 76)⟩,⟨⟨(R u84 Z1005 84),Z6847,(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z2365,Z3493,Z5126⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5613 u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u85 Z1491 85),(R Z7355 u40 40),(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R Z2671 u20 20),Z3854⟩,⟨⟨Z492,(R Z5779 u100 100),Z492,Z492⟩,⟨Z1873,(R (R Z7771 u44 44) u108 108),Z1873,Z1873⟩,(R u127 Z3062 127),Z4755⟩,⟨⟨(R u79 Z743 79),Z6547,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2179,(R u63 (R u56 Z3269 56) 63),(R Z4964 u76 76)⟩,⟨⟨(R Z1155 u21 21),(R (R Z6907 u70 70) u82 82),(R Z1155 u21 21),(R Z1155 u21 21)⟩,(R Z2396 u102 102),Z3593,(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R Z5665 u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1621,(R (R (R Z7541 u44 44) u88 88) u108 108),Z1621,Z1621⟩,(R u56 (R Z2881 u54 54) 56),Z3992⟩,⟨⟨(R u79 Z557 79),Z5821,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2001 u40 40),(R Z7827 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3123 u108 108),Z4827⟩,⟨⟨(R u15 Z763 15),(R (R (R Z6636 u40 40) u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2238 u108 108),Z3325,(R Z5008 u76 76)⟩,⟨⟨(R u90 Z1268 90),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R (R Z2479 u40 40) u44 44),Z3642,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1317 90),(R (R Z7018 u40 40) u70 70),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2503 u108 108),Z3661⟩,⟨⟨(R u15 Z309 15),(R Z5676 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z7551 u40 40) u88 88),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u49 Z2921 49),Z4148⟩,⟨⟨(R Z587 u44 44),Z5843,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2009,(R (R Z7847 u44 44) u108 108),Z2009,Z2009⟩,(R u127 Z3151 127),Z4836⟩,⟨⟨(R u15 Z768 15),Z6670,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2319,Z3375,(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5466 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1388,(R Z7154 u40 40),Z1388,Z1388⟩,(R u49 Z2545 49),Z3733⟩,⟨⟨Z386,(R Z5719 u102 102),Z386,Z386⟩,⟨Z1734,(R Z7669 u40 40),Z1734,Z1734⟩,(R Z2989 u26 26),Z4536⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6083 u44 44) u70 70) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2107,(R u118 Z3220 118),(R Z4866 u100 100)⟩,⟨⟨Z917,(R (R (R Z6759 u44 44) u82 82) u108 108),Z917,Z917⟩,Z2352,Z3452,(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5597,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1427,(R (R (R Z7252 u44 44) u82 82) u108 108),Z1427,Z1427⟩,(R u113 Z2623 113),Z3794⟩,⟨⟨(R u65 Z447 65),(R (R Z5757 u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1812 u100 100),(R Z7734 u40 40),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3012,(R Z4736 u76 76)⟩,⟨⟨(R Z720 u94 94),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z720 u94 94),(R Z720 u94 94)⟩,Z2145,(R u127 Z3256 127),(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z6865 u40 40),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,Z2371,Z3546,Z5136⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5630,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1516,(R (R (R Z7507 u44 44) u88 88) u108 108),Z1516,Z1516⟩,(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z3866⟩,⟨⟨(R u90 Z505 90),(R Z5792 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1897,(R (R Z7788 u44 44) u108 108),Z1897,Z1897⟩,Z3086,Z4764⟩,⟨⟨(R u79 Z749 79),Z6559,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2184 u108 108),(R u63 Z3274 63),(R Z4984 u76 76)⟩,⟨⟨(R u56 Z1191 56),(R (R Z6951 u70 70) u88 88),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u63 (R u15 Z2417 15) 63),Z3614,(R Z5159 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R (R Z7030 u44 44) u70 70) u108 108),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R u49 Z2518 49),Z3682⟩,⟨⟨(R u79 Z334 79),Z5700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2946 113),Z4328⟩,⟨⟨(R Z591 u44 44),Z5871,(R Z591 u44 44),(R Z591 u44 44)⟩,Z2028,(R u127 Z3163 127),(R Z4840 u102 102)⟩,⟨⟨(R u79 Z792 79),(R (R Z6679 u44 44) u108 108),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2329,Z3395,(R (R Z5022 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5474 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1393,Z1393⟩,(R u118 (R u113 Z2568 113) 118),Z3749⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5725,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7679 u44 44) u108 108),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2997,(R Z4560 u100 100)⟩,⟨⟨Z688,(R (R Z6151 u44 44) u108 108),Z688,Z688⟩,Z2121,(R u63 Z3239 63),(R Z4870 u102 102)⟩,⟨⟨(R u84 Z949 84),(R (R Z6813 u44 44) u108 108),(R u84 Z949 84),(R u84 Z949 84)⟩,Z2358,Z3462,Z5116⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5601,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R (R (R Z7267 u44 44) u82 82) u108 108),Z1447,Z1447⟩,(R u113 Z2634 113),Z3829⟩,⟨⟨Z459,(R Z5766 u100 100),Z459,Z459⟩,⟨Z1817,(R (R (R Z7749 u40 40) u44 44) u108 108),Z1817,Z1817⟩,(R u127 Z3045 127),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z6466 u40 40),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2155,(R u127 Z3261 127),(R Z4920 u76 76)⟩,⟨⟨(R u86 (R u85 Z1052 85) 86),(R (R Z6874 u44 44) u108 108),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,Z2380,Z3572,Z5144⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5653 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7523 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 (R u56 Z2815 56) 63),Z3875⟩,⟨⟨(R u15 Z519 15),(R Z5803 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z7808 u44 44) u108 108),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3112,(R Z4803 u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z6583 u44 44) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2189,(R u127 Z3296 127),(R (R Z4993 u76 76) u102 102)⟩,⟨⟨Z1235,(R (R (R Z6966 u44 44) u70 70) u108 108),Z1235,Z1235⟩,(R u127 (R u79 Z2443 79) 127),Z3618,(R Z5164 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R (R Z7090 u44 44) u88 88) u108 108),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,(R u113 Z2528 113),Z3699⟩,⟨⟨(R u79 Z346 79),(R Z5709 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7592 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2955 113),Z4472⟩,⟨⟨(R u15 Z634 15),Z6014,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z3199 u54 54),Z4853⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6721 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2343,Z3418,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1404,(R (R (R Z7208 u40 40) u82 82) u88 88),Z1404,Z1404⟩,(R u118 (R u113 Z2573 113) 118),Z3760⟩,⟨⟨(R u1 Z414 1),Z5739,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1763 u102 102),(R (R (R Z7700 u44 44) u94 94) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3003,(R Z4576 u100 100)⟩,⟨⟨Z692,(R Z6195 u82 82),Z692,Z692⟩,Z2133,(R u63 Z3247 63),Z4890⟩,⟨⟨Z960,(R Z6841 u40 40),Z960,Z960⟩,Z2362,Z3488,Z5121⟩⟩,⟨⟨⟨Z159,(R (R Z5608 u100 100) u102 102),Z159,Z159⟩,⟨Z1470,(R (R (R Z7284 u44 44) u82 82) u108 108),Z1470,Z1470⟩,Z2647,Z3847⟩,⟨⟨(R Z483 u26 26),(R Z5774 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1834,(R (R Z7759 u44 44) u108 108),Z1834,Z1834⟩,(R u127 Z3056 127),(R Z4749 u76 76)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2169,(R u63 (R u56 Z3266 56) 63),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨Z1129,(R (R Z6894 u40 40) u70 70),Z1129,Z1129⟩,Z2387,Z3585,(R Z5150 u100 100)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5659,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7530 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2852 127),Z3883⟩,⟨⟨(R u79 Z551 79),(R Z5813 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1942,(R (R (R Z7823 u40 40) u44 44) u108 108),Z1942,Z1942⟩,(R Z3120 u108 108),Z4811⟩,⟨⟨(R u15 Z760 15),Z6615,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2230,Z3317,(R (R Z5003 u76 76) u102 102)⟩,⟨⟨(R u90 Z1264 90),(R (R (R (R Z6987 u44 44) u70 70) u94 94) u108 108),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R (R Z2475 u40 40) u44 44),Z3637,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1363,(R (R Z7121 u40 40) u94 94),Z1363,Z1363⟩,(R (R u113 (R Z2540 u81 81) 113) u117 117),Z3719⟩,⟨⟨Z365,(R Z5715 u100 100),Z365,Z365⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7655 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,(R Z4520 u102 102)⟩,⟨⟨(R u79 Z648 79),(R Z6066 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2086,Z3209,Z4858⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6742,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,Z2348,Z3434,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5508,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1421 90),(R (R Z7231 u40 40) u82 82),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2598 49),Z3764⟩,⟨⟨(R u65 Z437 65),(R (R Z5753 u100 100) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1789,(R (R (R Z7718 u44 44) u94 94) u108 108),Z1789,Z1789⟩,(R u90 Z3007 90),Z4656⟩,⟨⟨Z704,(R (R Z6274 u44 44) u108 108),Z704,Z704⟩,Z2141,(R u127 Z3251 127),(R Z4908 u76 76)⟩,⟨⟨(R u84 Z1006 84),(R Z6849 u40 40),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2366,Z3495,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5615 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1496 u94 94),(R (R Z7357 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u84 Z2682 84),Z3858⟩,⟨⟨(R u90 Z495 90),(R Z5781 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1874,Z7772,Z1874,Z1874⟩,(R u127 Z3063 127),Z4756⟩,⟨⟨(R u79 Z744 79),(R (R Z6550 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2180,(R u63 Z3270 63),(R Z4980 u76 76)⟩,⟨⟨(R u85 Z1167 85),(R (R (R Z6910 u40 40) u70 70) u82 82),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R Z2398 u102 102),Z3594,(R Z5155 u100 100)⟩⟩,⟨⟨⟨Z300,(R Z5668 u100 100),Z300,Z300⟩,⟨Z1624,(R Z7542 u88 88),Z1624,Z1624⟩,(R u56 (R (R Z2883 u40 40) u54 54) 56),Z4008⟩,⟨⟨(R Z562 u76 76),Z5824,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z2002 u40 40),(R (R Z7833 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3126 63),(R Z4828 u100 100)⟩,⟨⟨(R u15 Z764 15),(R Z6650 u40 40),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2240 u108 108),Z3326,(R Z5010 u76 76)⟩,⟨⟨(R u90 Z1271 90),(R (R Z7009 u40 40) u70 70),(R u90 Z1271 90),(R u90 Z1271 90)⟩,Z2494,Z3644,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5433 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1318 90),(R (R (R Z7022 u44 44) u70 70) u108 108),(R u90 Z1318 90),(R u90 Z1318 90)⟩,Z2504,Z3665⟩,⟨⟨(R u15 Z320 15),(R Z5678 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u49 Z2932 49),(R Z4152 u100 100)⟩,⟨⟨(R Z588 u44 44),Z5853,(R Z588 u44 44),(R Z588 u44 44)⟩,Z2010,(R u127 Z3153 127),Z4837⟩,⟨⟨(R u79 Z786 79),(R (R Z6674 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2326,Z3378,(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5469 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1389,(R (R Z7158 u44 44) u108 108),Z1389,Z1389⟩,(R u49 Z2549 49),Z3735⟩,⟨⟨Z397,(R Z5721 u102 102),Z397,Z397⟩,⟨Z1735,(R Z7670 u40 40),Z1735,Z1735⟩,(R Z2990 u26 26),Z4540⟩,⟨⟨(R u79 Z660 79),(R Z6091 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2108,(R Z3226 u94 94),(R Z4867 u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R Z6774 u44 44) u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2353,Z3456,Z5095⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5598 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z7253 u82 82),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,(R u113 Z2624 113),Z3823⟩,⟨⟨(R u65 Z449 65),(R (R Z5759 u100 100) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1813 u100 100),(R (R Z7736 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3024 63),(R Z4738 u76 76)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6422 u40 40),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,Z2146,(R u127 Z3257 127),(R Z4914 u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u88 88),(R Z6866 u40 40),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,Z2375,Z3550,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5636,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7512 u88 88) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2806,Z3868⟩,⟨⟨(R Z507 u76 76),(R Z5797 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R (R Z7798 u40 40) u44 44) u108 108),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,(R Z3094 u44 44),Z4767⟩,⟨⟨(R u79 Z750 79),Z6566,(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2185 u108 108),(R u127 Z3291 127),(R Z4987 u76 76)⟩,⟨⟨(R u56 Z1192 56),(R (R Z6953 u70 70) u88 88),(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u63 (R u15 Z2420 15) 63),Z3615,(R Z5160 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R (R Z7048 u44 44) u82 82) u108 108),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R u79 Z335 79),Z5704,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1659,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1659,Z1659⟩,(R u113 Z2947 113),(R Z4332 u100 100)⟩,⟨⟨Z618,(R Z5955 u70 70),Z618,Z618⟩,Z2029,(R u127 Z3166 127),(R Z4849 u100 100)⟩,⟨⟨(R u79 Z793 79),(R (R Z6686 u44 44) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2330,Z3397,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5477 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1394,(R (R Z7203 u82 82) u88 88),Z1394,Z1394⟩,(R u113 Z2569 113),Z3756⟩,⟨⟨(R Z404 u88 88),Z5730,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7681 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u90 Z2998 90),(R Z4564 u100 100)⟩,⟨⟨Z689,Z6155,Z689,Z689⟩,Z2128,(R u63 Z3241 63),(R Z4872 u102 102)⟩,⟨⟨(R u84 Z950 84),(R (R Z6824 u44 44) u108 108),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2359,Z3463,(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5604,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1454,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u108 108),Z1454,Z1454⟩,(R u113 Z2635 113),Z3830⟩,⟨⟨Z460,(R Z5770 u100 100),Z460,Z460⟩,⟨Z1821,(R Z7750 u40 40),Z1821,Z1821⟩,(R u127 Z3049 127),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u15 Z728 15),(R (R Z6474 u44 44) u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2156,(R u127 Z3263 127),(R Z4953 u76 76)⟩,⟨⟨(R u86 (R u85 Z1057 85) 86),(R (R Z6875 u44 44) u108 108),(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,Z2381,Z3575,Z5146⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z5654 u102 102),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7524 u40 40) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2826 63),Z3879⟩,⟨⟨(R u15 Z525 15),(R Z5807 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1929,(R (R Z7809 u44 44) u108 108),Z1929,Z1929⟩,Z3115,(R Z4804 u102 102)⟩,⟨⟨(R u79 Z757 79),(R (R Z6610 u44 44) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2212 u44 44),(R u127 Z3297 127),(R Z4995 u76 76)⟩,⟨⟨(R Z1259 u26 26),(R (R Z6975 u40 40) u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3619,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5454 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z7091 u88 88),Z1341,Z1341⟩,(R u113 Z2531 113),Z3701⟩,⟨⟨Z353,(R Z5710 u100 100),Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7636 u40 40) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2956 113),(R Z4476 u100 100)⟩,⟨⟨(R u79 Z645 79),Z6026,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z2080 u102 102) u120 120),(R Z3201 u54 54),Z4854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2344,Z3420,(R Z5038 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5493,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1413,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z1413,Z1413⟩,(R u113 Z2575 113),Z3761⟩,⟨⟨(R u1 Z415 1),Z5748,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1770,(R (R (R Z7707 u44 44) u94 94) u108 108),Z1770,Z1770⟩,(R u90 Z3004 90),(R Z4584 u100 100)⟩,⟨⟨Z693,(R (R Z6206 u40 40) u82 82),Z693,Z693⟩,Z2134,(R u127 Z3248 127),Z4899⟩,⟨⟨(R Z969 u81 81),Z6842,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2363,Z3489,Z5123⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5610 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1471 u21 21),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z1471 u21 21),(R Z1471 u21 21)⟩,(R u56 Z2658 56),Z3848⟩,⟨⟨(R Z484 u26 26),(R Z5775 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7760 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u127 Z3057 127),(R Z4750 u76 76)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2170,(R u63 Z3267 63),(R Z4959 u76 76)⟩,⟨⟨(R Z1153 u21 21),(R (R (R Z6896 u44 44) u70 70) u108 108),(R Z1153 u21 21),(R Z1153 u21 21)⟩,Z2390,Z3589,(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R Z271 u22 22),Z5661,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1606,(R (R Z7532 u40 40) u88 88),Z1606,Z1606⟩,(R (R Z2855 u117 117) u120 120),Z3885⟩,⟨⟨(R u79 Z555 79),(R Z5816 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R (R Z7824 u40 40) u44 44) u108 108),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R Z3121 u108 108),Z4812⟩,⟨⟨(R u15 Z761 15),(R Z6630 u40 40),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2236 u108 108),Z3318,(R Z5004 u76 76)⟩,⟨⟨(R u90 Z1265 90),(R (R Z6994 u40 40) u70 70),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R Z2477 u44 44),Z3639,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1364,(R (R (R Z7123 u44 44) u94 94) u108 108),Z1364,Z1364⟩,Z2541,Z3721⟩,⟨⟨(R Z375 u40 40),(R Z5716 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7660 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2968,Z4524⟩,⟨⟨(R u79 Z656 79),(R Z6067 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2087,(R u118 Z3211 118),(R (R Z4859 u100 100) u102 102)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6743 u44 44) u108 108),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z2349,Z3436,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5587,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R u49 Z2610 49),Z3765⟩,⟨⟨(R u65 Z440 65),(R (R Z5754 u100 100) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1791,(R (R (R Z7723 u44 44) u94 94) u108 108),Z1791,Z1791⟩,Z3008,Z4660⟩,⟨⟨Z710,(R (R Z6275 u44 44) u108 108),Z710,Z710⟩,Z2142,(R u127 Z3252 127),(R Z4909 u76 76)⟩,⟨⟨(R u84 Z1016 84),(R (R Z6851 u44 44) u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2367,Z3496,(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5616 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1503,(R (R (R Z7496 u44 44) u88 88) u108 108),Z1503,Z1503⟩,(R u84 Z2688 84),Z3860⟩,⟨⟨(R u90 Z502 90),(R Z5784 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1875,(R (R (R Z7777 u40 40) u44 44) u108 108),Z1875,Z1875⟩,Z3068,Z4757⟩,⟨⟨(R u79 Z745 79),(R (R Z6551 u44 44) u108 108),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2181,(R u63 Z3271 63),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R u85 Z1168 85),(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R Z2399 u102 102),Z3595,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5670 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1629,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),Z1629,Z1629⟩,(R u56 (R Z2884 u40 40) 56),(R Z4012 u100 100)⟩,⟨⟨Z573,Z5828,Z573,Z573⟩,⟨Z2004,(R (R Z7836 u44 44) u108 108),Z2004,Z2004⟩,(R u63 Z3127 63),(R Z4829 u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R Z6654 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2241,Z3352,(R Z5011 u76 76)⟩,⟨⟨Z1273,(R (R (R Z7011 u44 44) u70 70) u108 108),Z1273,Z1273⟩,Z2495,Z3652,Z5188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18921 ok18921)
