import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s24724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667175669776) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 8855446079352376918102) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 93465468026888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 1062958370958917668) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 1008898681950502936) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 990873288258060308) (lf 4362543159) (lf 4362543159)) (node (lf 794709) (lf 129749620686856) (lf 794709) (lf 794709)) (node (lf 115457138689183988937637950) (lf 1062952873400696880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 891817741525762098) (lf 614467) (lf 614467)) (node (lf 942187) (lf 828743699055018004) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 7453367412465659838520) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688581) (lf 122610311299164) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484325) (lf 9002956945263654748180) (lf 16980484325) (lf 16980484325)) (node (lf 3506545) (lf 990902975675990090) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 8264898028930557345808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319406406267060242) (lf 108858027065352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5704933445) (lf 891810587452260360) (lf 5704933445) (lf 5704933445)) (node (lf 16980599027) (lf 1099008059235991588) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 963875879145439256) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558541550665770) (lf 111057050353700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 828739301008506892) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 1098993765584617520) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 138551351017536) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 1004413780731969604) (lf 5839118407) (lf 5839118407)) (node (lf 7315726437) (lf 909808493555744788) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 7453367414664683094076) (lf 3522881) (lf 3522881))) (node (node (lf 31338833158153) (lf 1080959575597350958) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 909804095508938760) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 93461709930532) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 927820693310636048) (lf 2617319431) (lf 2617319431)) (node (lf 3422855189) (lf 882782499154460684) (lf 3422855189) (lf 3422855189)) (node (lf 64327135043605) (lf 891816085010481160) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 936839988938145830) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570207763) (lf 1080980466318344216) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 860290894061338662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 1062926485121531916) (lf 68725718556749) (lf 68725718556749)) (node (lf 17248821441) (lf 7674728338052042227762) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346513) (lf 123159664394326) (lf 4362346513) (lf 4362346513)) (node (lf 663623) (lf 1004413780866187334) (lf 663623) (lf 663623)) (node (lf 7047274535) (lf 7305739396888977145876) (lf 7047274535) (lf 7047274535)) (node (lf 3162451) (lf 9003074060844199149628) (lf 3162451) (lf 3162451))) (node (node (lf 10994736874783047434250) (lf 8265096213702441074752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412365) (lf 945837291111350280) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663541456) (lf 882803388063301668) (lf 140753663541456) (lf 140753663541456)) (lf 12886237248))) (node (node (node (lf 5033271307) (lf 12214255640) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 122605478903828) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 936857579513495560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664527037) (lf 846774590507466800) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 116558232961156) (lf 117659019165736) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 122608163455024) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 7453367388276404027404) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 9002947954557074407474) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 8855256902879259574312) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 1098989367538212938) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 882786897804951572) (lf 15906726059) (lf 15906726059)) (node (lf 3539297) (lf 8707809066472044118084) (lf 3539297) (lf 3539297))) (node (node (lf 15839232170) (lf 1008922871206674508) (lf 15839232170) (lf 15839232170)) (node (lf 7583965201) (lf 120952453365768) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 882808885621522468) (lf 2007157) (lf 2007157)) (lf 1008908582051905594)))) (node (node (node (node (lf 1106053) (lf 113259361976336) (lf 1106053) (lf 1106053)) (node (lf 26941189333009) (lf 9298240000213807661152) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092925651) (lf 103358119936008) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896633) (lf 1062960569982205988) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301739535) (lf 95662612267032) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 122605479460884) (lf 4362543145) (lf 4362543145)) (node (lf 1549291054145634328) (lf 6567707499954620760076) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105567) (lf 936856480001851440) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 12482871354) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1004423675128807474) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 936830091722522644) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 8707746009480191049784) (lf 3244337) (lf 3244337))) (node (node (lf 26940786663461) (lf 8855446054063609479208) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688525) (lf 129757338239080) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 1062930883168501780) (lf 7584210991) (lf 7584210991)) (node (lf 3309941) (lf 945870277937086544) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483101701) (lf 783705505100316688) (lf 2483101701) (lf 2483101701)) (node (lf 837769598262853778) (lf 115455096930312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045651) (lf 990889780730806280) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 936839987327270950) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429028706310520840) (lf 113254932774936) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103916399648923) (lf 115455096930340) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 990868890009763852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 129749620686896) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 14630469708) (lf 1269911) (lf 1269911)) (node (lf 56630151012359) (lf 945863680263340100) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852630117) (lf 1098959680723877908) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 9002893916859104002108) (lf 3260741) (lf 3260741))) (node (node (lf 57728186064937) (lf 8855401021365870575662) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967755) (lf 1098955282677071880) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 97859890708516) (lf 62129454063665) (lf 62129454063665)) (lf 927831143100301328))) (node (node (node (lf 13355835527) (lf 1134986279256686608) (lf 13355835527) (lf 13355835527)) (node (lf 4094107669) (lf 936825694683004940) (lf 4094107669) (lf 4094107669)) (node (lf 134704470319301) (lf 103361072824328) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792886373586534460) (lf 9003074048749571244070) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013707411) (lf 1135024762163740696) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1098983323579875366) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 9002812825677532119052) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227907) (lf 8117459203021131530290) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 138553095848026) (lf 15100813457) (lf 15100813457)) (node (lf 581641) (lf 108864469794886) (lf 581641) (lf 581641)) (node (lf 16577781927) (lf 828743702276407316) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 891820485338775620) (lf 3293523) (lf 3293523))) (node (node (lf 11745452171) (lf 9298122889031309770816) (lf 11745452171) (lf 11745452171)) (node (lf 5436465169) (lf 1098959680723648520) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 945853783786012708) (lf 7852679219) (lf 7852679219)) (lf 13825761358))) (node (node (node (lf 11476770955) (lf 14227767320) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 122605479002132) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1062958370958917640) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 97863514603568) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3691192343) (lf 138549740404776) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241712) (lf 111057050353712) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 891789699013197836) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 8707854092572713254962) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 7822284270745919422504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1004423677142073424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 9002902902068126203924) (lf 16846250155) (lf 16846250155)) (node (lf 3309923) (lf 9003002007648207601732) (lf 3309923) (lf 3309923))) (node (node (lf 1433647) (lf 1080981565829988428) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 91262686642184) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662549) (lf 103361072824356) (lf 16443662549) (lf 16443662549)) (lf 1008919577168183374)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 12818087944) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953375891) (lf 114354578391048) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753999134904) (lf 1062963868517138468) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745239183) (lf 1135002771930857496) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 6375735332) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 8117234002149041668108) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1098986069003108400) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 131953878499386) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 1004410481660166204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 6936723450620822208532) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8707773031077955321912) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 7084387489496965791790) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 666609712007053320) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 91262686642212) (lf 16175194319) (lf 16175194319)) (node (lf 3219847) (lf 1062963868517335120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 8855220860888101011472) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 6980100104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852499029) (lf 846777889042399240) (lf 7852499029) (lf 7852499029)) (node (lf 16846119099) (lf 7674647266661679644710) (lf 16846119099) (lf 16846119099))) (node (node (lf 114908697059469) (lf 123151745384472) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816351084699) (lf 12818645028) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 9002758782482003574796) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 7674674294856513683506) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 116562057658446) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 107764958167108) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 7305712375291212873748) (lf 7852564517) (lf 7852564517)) (node (lf 3244363) (lf 936852083566051388) (lf 3244363) (lf 3244363))) (node (node (lf 12349415590) (lf 9298239972726016966702) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967695) (lf 81367081844744) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 111055640854564) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1597464))) (node (node (node (lf 891803995751956615) (lf 8265105194513416765456) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7852204053) (lf 1004423672578670604) (lf 7852204053) (lf 7852204053)) (node (lf 121510330671253) (lf 909834881834975240) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180221) (lf 7231925411090868355114) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013756563) (lf 1135030259721961496) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 936842187357421610) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 8117396131735627300876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326211) (lf 7748542335944778924082) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 7084333443002902364200) (lf 319523) (lf 319523)) (node (lf 5436383241) (lf 945866978798223434) (lf 5436383241) (lf 5436383241)) (node (lf 13282160193960349040680) (lf 7674692292762348781588) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490139) (lf 8117477227315245695044) (lf 3490139) (lf 3490139))) (node (node (lf 15771984011) (lf 9298239982621621616704) (lf 15771984011) (lf 15771984011)) (node (lf 6510223437) (lf 97859890610184) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1098976173398310948) (lf 16443662547) (lf 16443662547)) (lf 16107462768))) (node (node (node (lf 13624500363) (lf 16107044888) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 1004410478975811604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1098989367538040840) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872510601273245884) (lf 990893079265738800) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159239) (lf 116559910174766) (lf 12282159239) (lf 12282159239)) (node (lf 106115557171361) (lf 122609640030256) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564942032) (lf 8117504218126684389388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309861) (lf 9003074055346641010738) (lf 3309861) (lf 3309861))) (node (node (lf 127005338443943) (lf 9298023796645367906344) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 1062972121565462608) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144652) (lf 9002920916466635718676) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260777) (lf 8117504250012521594950) (lf 3260777) (lf 3260777))) (node (node (lf 91277957943850287122137102) (lf 1135039055815114828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422773392) (lf 882796790993436680) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443547861) (lf 936856480001851428) (lf 16443547861) (lf 16443547861)) (lf 756683904919994384)))) (node (node (node (node (lf 1204363) (lf 756683907336044560) (lf 1204363) (lf 1204363)) (node (lf 62126769446929) (lf 12818186248) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206032956583854226) (lf 134148203610120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 1062970465587003428) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 1008906378532012056) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 107758515421220) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 747674506507878412) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 990902974870536240) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 117660629778496) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 891820491177246788) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925283) (lf 828743699055116308) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 990893080071340088) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 8265006131814288850990) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 828739301008310280) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 891803990382395428) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 1062970465587101788) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221601413) (lf 7896071233846752313360) (lf 13221601413) (lf 13221601413)) (node (lf 7852204083) (lf 666609717040283660) (lf 7852204083) (lf 7852204083)) (node (lf 7852433429) (lf 990893079265738760) (lf 7852433429) (lf 7852433429)) (node (lf 68727329366109) (lf 7305793449980110340134) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 114359947894926) (lf 1008919572671741976) (lf 114359947894926) (lf 114359947894926)) (node (lf 7010609527555859234970) (lf 134153237332004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605901) (lf 891789696731316236) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105569) (lf 846774593460338738) (lf 2105569) (lf 2105569))) (node (node (lf 8191210140627507527822) (lf 123159530176596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436399685) (lf 1062972120760156228) (lf 5436399685) (lf 5436399685)) (node (lf 16443547845) (lf 8707664924895688933396) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 8707854098070271393852) (lf 3359055) (lf 3359055))) (node (node (lf 12349415590) (lf 1080969471202000960) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125265038) (lf 882786895388639240) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 129749620228132) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 11275624488))) (node (node (node (lf 2751668233) (lf 8855446040869469945872) (lf 2751668233) (lf 2751668233)) (node (lf 7852040213) (lf 1062972117002059788) (lf 7852040213) (lf 7852040213)) (node (lf 990909030104334484) (lf 107759119400968) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719037) (lf 891806191687614506) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677893651) (lf 105564391079976) (lf 1677893651) (lf 1677893651)) (node (lf 516155) (lf 122607492284464) (lf 516155) (lf 516155)) (node (lf 794719) (lf 7231970430594467725324) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 7748569357542543196210) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 7895990182247599030312) (lf 1400995) (lf 1400995)) (node (lf 860241) (lf 111063493050442) (lf 860241) (lf 860241)) (node (lf 7181262891) (lf 7453367392674450538516) (lf 7181262891) (lf 7181262891)) (node (lf 3375457) (lf 936856481612562500) (lf 3375457) (lf 3375457))) (node (node (lf 15906349227) (lf 1008919572671742028) (lf 15906349227) (lf 15906349227)) (node (lf 53331750395921) (lf 108856349065224) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315731) (lf 990893079265738788) (lf 16846315731) (lf 16846315731)) (lf 927841589735833654))) (node (node (node (lf 1207006482449645572) (lf 864783491727163416) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 1004413777510744084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 1098992666072973320) (lf 5839167513) (lf 5839167513)) (node (lf 1007727) (lf 882808885621522480) (lf 1007727) (lf 1007727))) (node (node (lf 1677893641) (lf 131953073193006) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231151776) (lf 134155384815664) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564843680) (lf 1062926485121990668) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326247) (lf 846777891995222072) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 8265069178910537269288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 115455701016658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484331) (lf 9002947938064399990804) (lf 16980484331) (lf 16980484331)) (node (lf 3285391) (lf 1098987168515031110) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 8265105231896812109908) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1062940778772611080) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1098986069003108388) (lf 2023655) (lf 2023655)) (lf 954842291477086224))))) (node (node (node (node (node (lf 90119) (lf 102264245534736) (lf 90119) (lf 90119)) (node (lf 1071961176664227982) (lf 9298167937122211463254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 1098971775351734280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 1098987168514752548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 1080956277062172696) (lf 1140973579) (lf 1140973579)) (node (lf 3825655849) (lf 1004423673115541524) (lf 3825655849) (lf 3825655849)) (node (lf 6510256153) (lf 134148204068872) (lf 6510256153) (lf 6510256153)) (node (lf 2105595) (lf 1098981670956531760) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 131953610063926) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1004413779524010034) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 846758097832935444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 7674728341350577111096) (lf 3309867) (lf 3309867))) (node (node (lf 8486322021408760414342) (lf 8265105207707556298792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710789) (lf 1098999263142862940) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 990873288862040084) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539313) (lf 8707854105766852788298) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1089541) (lf 8855193839290336739344) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 122608834625544) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433491) (lf 909824986230177800) (lf 7852433491) (lf 7852433491)) (node (lf 16980599019) (lf 765703199339659302) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 1008911876090232856) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 122609103093796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 846753699786424332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 120953259130928) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 13825065036) (lf 1319055) (lf 1319055)) (node (lf 6912860231) (lf 936856487451033668) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 990873288056373268) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999397) (lf 8855364992568851546158) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 990868890009567240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 801734195516096548) (lf 62129722695761) (lf 62129722695761)) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 963849490866470928) (lf 4764803079) (lf 4764803079)) (node (lf 7852154917) (lf 1004410478438940684) (lf 7852154917) (lf 7852154917)) (node (lf 121510330785989) (lf 909830483788398600) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419772) (lf 9002947947960004640806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 1135023662652096536) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 1004410480183771174) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983244) (lf 6789203536828359393292) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3162371) (lf 882803390479368242) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 131955757547606) (lf 6509830161) (lf 6509830161)) (node (lf 7047094343) (lf 945864779774967878) (lf 7047094343) (lf 7047094343)) (node (lf 16040911047) (lf 7453313349478921994260) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 7453376426261984362564) (lf 3195219) (lf 3195219))) (node (node (lf 10994736881380117200906) (lf 8855392024062220468288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434573) (lf 990873288056143880) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663525072) (lf 891810587452260388) (lf 140753663525072) (lf 140753663525072)) (lf 622627))) (node (node (node (lf 5033517067) (lf 12482723864) (lf 5033517067) (lf 5033517067)) (node (lf 93694038668630720082395158) (lf 860278798225293332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 945864778902454280) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 882803388063301680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 116558232961156) (lf 119858042454056) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 107764957872176) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 8117450174931155845132) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 945853785262669874) (lf 3424537) (lf 3424537))) (node (node (lf 56627600613383) (lf 7084387486198430908456) (lf 56627600613383) (lf 56627600613383)) (node (lf 58829979639883) (lf 1099000918181838922) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 8707745989688981749780) (lf 16040943819) (lf 16040943819)) (node (lf 3162467) (lf 9002956971651933814852) (lf 3162467) (lf 3162467))) (node (node (lf 15839084684) (lf 1135023662652096588) (lf 15839084684) (lf 15839084684)) (node (lf 62128917192721) (lf 6979616776) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 891816085010481188) (lf 8389566549) (lf 8389566549)) (lf 1080966176089964602)))) (node (node (node (node (lf 1138821) (lf 116557896908816) (lf 1138821) (lf 1138821)) (node (lf 62125695688745) (lf 76972189384712) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211795902611) (lf 107756703318024) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248985273) (lf 945870276460675108) (lf 17248985273) (lf 17248985273))) (node (node (lf 5301985295) (lf 963865983540641816) (lf 5301985295) (lf 5301985295)) (node (lf 4362543129) (lf 105014500835364) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 990899676335603760) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 116560715481146) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1004413779926663224) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 81370840072212) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 9002893914660080746552) (lf 3162419) (lf 3162419))) (node (node (lf 31338833174565) (lf 9298167911833444024360) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 134153237332072) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 1098959680724336660) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 990906274210873424) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 7822203192758487072784) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322978) (lf 120952655151112) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 97863514603528) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 91266444820518) (lf 16846315707) (lf 16846315707))) (node (node (lf 82209907429036952849072140) (lf 116553870311448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001394393267) (lf 122609640030244) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 76972793561100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 134148204068912) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 15033172044) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 1004418178778546244) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 6789203541226405904404) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 891816087292264508) (lf 3293509) (lf 3293509))) (node (node (lf 57727649128457) (lf 8265123225404600696878) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 81366276538376) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184976) (lf 101158828245028) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 1008895936393117712))) (node (node (node (lf 11208417415) (lf 8265069165716397735952) (lf 11208417415) (lf 11208417415)) (node (lf 7852236857) (lf 1004417075508805644) (lf 7852236857) (lf 7852236857)) (node (lf 117112149942421) (lf 1062952873400696840) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067245805) (lf 936842186350526506) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161191059) (lf 1008926169741606936) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 882810541734133802) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218709) (lf 7231952416195958210572) (lf 139103322218709) (lf 139103322218709)) (node (lf 3285391) (lf 891810589734125618) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 131956428636256) (lf 15101075617) (lf 15101075617)) (node (lf 7047012361) (lf 1098987168514957382) (lf 7047012361) (lf 7047012361)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 8707755023276515573828) (lf 3342675) (lf 3342675))) (node (node (lf 15772016811) (lf 8265123235300205346880) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 91262015537160) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 990889780730806308) (lf 7718199347) (lf 7718199347)) (lf 14362894422))) (node (node (node (lf 13624254603) (lf 14362001432) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 801722103908155412) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1098987168514752520) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345000124) (lf 1098976173398310960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 102266258800686) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 122609103093808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 8117477196528920117260) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195173) (lf 9003001997752602951730) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120682653817520134) (lf 7896071247040891846696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 114356189388880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 8117477200926966628372) (lf 15772246187) (lf 15772246187)) (node (lf 3342691) (lf 1062957271447568452) (lf 3342691) (lf 3342691))) (node (node (lf 26941189349415) (lf 1135024762163740748) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 801731996492808200) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104664576213) (lf 1098981670956531748) (lf 139104664576213) (lf 139104664576213)) (lf 1080977171206242382)))) (node (node (node (node (lf 1204359) (lf 6420223621556246741008) (lf 1204359) (lf 1204359)) (node (lf 35737416572945) (lf 6375637000) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056162730178) (lf 120952453464072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16510779576) (lf 1098992666072973348) (lf 16510779576) (lf 16510779576))) (node (node (lf 13892722831) (lf 864791188308672536) (lf 13892722831) (lf 13892722831)) (node (lf 12416639145) (lf 105015977410596) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 666609717644263436) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 936857579513495600) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 138550948364346) (lf 778273) (lf 778273)) (node (lf 125908377182341) (lf 936852082962071612) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 747678908983590932) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 8117504242315940200504) (lf 3440955) (lf 3440955))) (node (node (lf 57727649128487) (lf 8855274920576303972398) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625501773) (lf 76968229961736) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194287) (lf 828753594659684388) (lf 16175194287) (lf 16175194287)) (node (lf 3375485) (lf 1098992666073170000) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 9297942718657935556624) (lf 4630683653) (lf 4630683653)) (node (lf 4094107699) (lf 14966128648) (lf 4094107699) (lf 4094107699)) (node (lf 6241820693) (lf 882806686598234120) (lf 6241820693) (lf 6241820693)) (node (lf 9298289549712696230074) (lf 6936804525309719674918) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114909770817677) (lf 131948912148504) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001260109995) (lf 6980100132) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 828739301008605196) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050849) (lf 8117396152626348228658) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 117661569302606) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 107759119622212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 7453286327881157722132) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 8707800054874742849596) (lf 3260747) (lf 3260747))) (node (node (lf 12349415590) (lf 7822284278442500816950) (lf 12349415590) (lf 12349415590)) (node (lf 131405532717255) (lf 801722100888010760) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279994892218925104) (lf 114354578391076) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 92369915805720))) (node (node (node (lf 22541666230281) (lf 8855401004873196158992) (lf 22541666230281) (lf 22541666230281)) (node (lf 4093943829) (lf 76972794044428) (lf 4093943829) (lf 4093943829)) (node (lf 134705007206549) (lf 936856480001851400) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067049149) (lf 7674647268860702900266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161240211) (lf 95668786282536) (lf 14161240211) (lf 14161240211)) (node (lf 16980123837) (lf 990885382885965866) (lf 16980123837) (lf 16980123837)) (node (lf 138553499295962) (lf 828739304229896204) (lf 138553499295962) (lf 138553499295962)) (node (lf 3350935) (lf 8117477217419641045042) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 783718699239850024) (lf 352291) (lf 352291)) (node (lf 860229) (lf 1004418179181199434) (lf 860229) (lf 860229)) (node (lf 1925227) (lf 846758100785922068) (lf 1925227) (lf 1925227)) (node (lf 3244381) (lf 909834883848290372) (lf 3244381) (lf 3244381))) (node (node (lf 129204361715851) (lf 954876376337989708) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583965261) (lf 101158828146696) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 846777889042399268) (lf 16443662515) (lf 16443662515)) (lf 16912769148))) (node (node (node (lf 1155085) (lf 16912449560) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 891817739512496148) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 990906273405468680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 101162049536048) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 117659421818926) (lf 14429642887) (lf 14429642887)) (node (lf 141300197728441) (lf 122610311200816) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714698912) (lf 936825695286984716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326245) (lf 7231970454783723536440) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 927833887450169384) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 1098992666073096272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788191944845590604) (lf 8117504222524730900500) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178861) (lf 936857581124190278) (lf 3178861) (lf 3178861))) (node (node (lf 91277957943849737030778894) (lf 8265096221399022469198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670224) (lf 891803990382395400) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135041812513980628) (lf 990899676335603748) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 783705503086870544)))) (node (node (node (node (lf 1335435) (lf 7600815242275805528080) (lf 1335435) (lf 1335435)) (node (lf 11215908654132681310224) (lf 105015306240008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056095482002) (lf 828760191729549320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 1098999263142838308) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 981886979388424216) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 122608700391460) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 765688905285795852) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958111) (lf 1062960569982206000) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 119859653066816) (lf 778255) (lf 778255)) (node (lf 1026937276495052932) (lf 1004411581708681284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1597603) (lf 846758097833033748) (lf 1597603) (lf 1597603)) (node (lf 3440961) (lf 8707854095871248138296) (lf 3440961) (lf 3440961))) (node (node (lf 31339370061861) (lf 8855301942174068244526) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132458639373) (lf 846753699786227720) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 936839987327189028) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 1098999263142936668) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 8265006115321614434320) (lf 13221666949) (lf 13221666949)) (node (lf 4094058533) (lf 105012755988492) (lf 4094058533) (lf 4094058533)) (node (lf 64327672045637) (lf 101162049536008) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 882796793409601574) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114359947894924) (lf 1080977167783411736) (lf 114359947894924) (lf 114359947894924)) (node (lf 9224227824150620029098) (lf 134148203995172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767885) (lf 909804095509233676) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105537) (lf 9002857882564526833714) (lf 2105537) (lf 2105537))) (node (node (lf 2214797329) (lf 131955623329876) (lf 2214797329) (lf 2214797329)) (node (lf 581701) (lf 1098986074036666436) (lf 581701) (lf 581701)) (node (lf 134156258156740) (lf 9002812830075578630164) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408207) (lf 9003002003250161090620) (lf 3408207) (lf 3408207))) (node (node (lf 1507497) (lf 1135012667535753280) (lf 1507497) (lf 1507497)) (node (lf 8781650092016033906830) (lf 891794094777597960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 134148203610148) (lf 140753663541484) (lf 140753663541484)) (lf 11678277678))) (node (node (node (lf 79790579942186610048679940) (lf 9298239956233342550032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11363716799950966112292) (lf 1098955282677751820) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1098999269653364884) (lf 1062957271447273480) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224653501) (lf 936842187961401386) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5704458261) (lf 11274911784) (lf 5704458261) (lf 5704458261)) (node (lf 516151) (lf 101161445556272) (lf 516151) (lf 516151)) (node (lf 778331) (lf 7453331359479384997900) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 8117504239017405317170) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 8264925063722461151272) (lf 1466531) (lf 1466531)) (node (lf 663561) (lf 111057654505546) (lf 663561) (lf 663561)) (node (lf 16040960235) (lf 7674728321559367811092) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 8707800059272789360708) (lf 3408225) (lf 3408225))) (node (node (lf 15906201741) (lf 1080977167783411788) (lf 15906201741) (lf 15906201741)) (node (lf 62127843418129) (lf 111055640756232) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315699) (lf 101162049536036) (lf 16846315699) (lf 16846315699)) (lf 1008906383028650038))) (node (node (node (lf 9731940491) (lf 927833887449874456) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651826838) (lf 936830092729516052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 1098993765584617480) (lf 794711) (lf 794711)) (node (lf 1007711) (lf 909830483788398640) (lf 1007711) (lf 1007711))) (node (node (lf 3825410069) (lf 138550143057966) (lf 3825410069) (lf 3825410069)) (node (lf 1153027620231119008) (lf 882810542271004722) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 1098955282677825548) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 8707709980683172020280) (lf 3424553) (lf 3424553))) (node (node (lf 127005875298439) (lf 8855364989270316662824) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 1098993765584724050) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 8117513229723985657876) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408241) (lf 8117504252211544850506) (lf 3408241) (lf 3408241))) (node (node (lf 131403384938639) (lf 8855401042256591503444) (lf 131403384938639) (lf 131403384938639)) (node (lf 63228026216531) (lf 1098969576328445960) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023639) (lf 909835981346619428) (lf 2023639) (lf 2023639)) (lf 1008885487810838544))))) (node (node (node (node (node (lf 155659) (lf 105562780467216) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 8855446081551400173658) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 97859890708488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 990902974870536228) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 1134999473395925016) (lf 1140973575) (lf 1140973575)) (node (lf 3825655833) (lf 105013293416468) (lf 3825655833) (lf 3825655833)) (node (lf 696345) (lf 1099008059235991560) (lf 696345) (lf 696345)) (node (lf 2105591) (lf 891820483057057840) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 936846585403932722) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 882786895388770324) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 8117450199120411656248) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707295297670) (lf 9298122875837170237480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 1099000919389798492) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8707854076080038838292) (lf 1957999) (lf 1957999)) (node (lf 3178869) (lf 1062960569982451786) (lf 3178869) (lf 3178869)))) (node (node (node (lf 872488965) (lf 9297915697060171284496) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 111057050353672) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 936846584397053960) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 846767993437683750) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398541) (lf 1080969471201902616) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550600218) (lf 114355585286180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 882782497342259212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 1062970465587003440) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 14227767372) (lf 1564833) (lf 1564833)) (node (lf 5839052807) (lf 936856481008582724) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 81370840170516) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 882808888037507132) (lf 3178821) (lf 3178821))) (node (node (lf 57727112224777) (lf 8043735274921919152174) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 76972793364488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 828755793682972708) (lf 62129722695729) (lf 62129722695729)) (lf 819744752043212816))) (node (node (node (lf 4765048839) (lf 1008885487811264528) (lf 4765048839) (lf 4765048839)) (node (lf 7852154901) (lf 891789698409218060) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206611) (lf 936852081955274760) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 1062940778773151782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659219) (lf 1008923970718318616) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 1004413778718703654) (lf 4362575931) (lf 4362575931)) (node (lf 123709890978005) (lf 7674647252368028483596) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 138552827412566) (lf 6510092321) (lf 6510092321)) (node (lf 5436399625) (lf 990900776048754758) (lf 5436399625) (lf 5436399625)) (node (lf 16040911015) (lf 7674674278363839266836) (lf 16040911015) (lf 16040911015)) (node (lf 3227987) (lf 7674737355146901635140) (lf 3227987) (lf 3227987))) (node (node (lf 90068884532267569981440010) (lf 8265105220901695832128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 81370839941128) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 909824986230177828) (lf 1990771) (lf 1990771)) (lf 1335372))) (node (node (node (lf 9597722763) (lf 12885426200) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 765693306889125908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 990900775847247880) (lf 5839151175) (lf 5839151175)) (node (lf 139104127525053) (lf 936846584397054000) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14228299908) (lf 123156577386536) (lf 14228299908) (lf 14228299908)) (node (lf 1564847) (lf 107758515421232) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 882782499758440460) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 9002956961756329164850) (lf 3490079) (lf 3490079))) (node (node (lf 56628003266567) (lf 8855274917277769089064) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385855918146) (lf 945870277333106768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787)) (node (lf 3228003) (lf 990899677141106756) (lf 3228003) (lf 3228003))) (node (node (lf 129754989936780) (lf 981902372551442508) (lf 129754989936780) (lf 129754989936780)) (node (lf 132506252353743) (lf 129749620129800) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936101522781798484) (lf 936852081955274788) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1008911880586788928)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 35737416622097) (lf 105013292728328) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605361361107) (lf 108856349163528) (lf 133605361361107) (lf 133605361361107)) (node (lf 17181884660) (lf 990906273405468708) (lf 17181884660) (lf 17181884660))) (node (node (lf 9731956875) (lf 1008901980485435416) (lf 9731956875) (lf 9731956875)) (node (lf 3825541145) (lf 93464864047140) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278219) (lf 7231790286609372577804) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 107759119401008) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 117660227125306) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 882810542942093372) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1062930883167944724) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 891813888269008952) (lf 3424565) (lf 3424565))) (node (node (lf 22542605918217) (lf 9298239969427482083368) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 134148204068959) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194347) (lf 9003074038853966594068) (lf 16175194347) (lf 16175194347)) (node (lf 3449251) (lf 8707854109065387671632) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 7895990169053459496976) (lf 2483134469) (lf 2483134469)) (node (lf 1089971177395601554) (lf 122610311200776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 1062947375842476040) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 6936777503711955402790) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907429036952849072136) (lf 117653516156952) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393259) (lf 120952655151140) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 1062926485121433612) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 1099008059235991600) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564827) (lf 16107044940) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 990899676537126980) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 6936777493816350752788) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 8117477222917199183932) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999369) (lf 8855446057362144362542) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 747678904554258440) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225344864161882050265136) (lf 103358119936036) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1080953530431176720))) (node (node (node (lf 13355901063) (lf 8855391997673941401616) (lf 13355901063) (lf 13355901063)) (node (lf 3825508373) (lf 945832893937762316) (lf 3825508373) (lf 3825508373)) (node (lf 134704470319253) (lf 1098981670956531720) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245789) (lf 990885382684278826) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 1135026961187029016) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 882798991828877354) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 7453313345080875483148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531856) (lf 138553498501216) (lf 123158188531856) (lf 123158188531856)) (node (lf 663621) (lf 936859779543466058) (lf 663621) (lf 663621)) (node (lf 1108016365720617126) (lf 9002839851673342902292) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211609) (lf 9002902928456405270596) (lf 3211609) (lf 3211609))) (node (node (lf 12550758539) (lf 8855446067257749012544) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 93461307228168) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 97863514603556) (lf 16577896691) (lf 16577896691)) (lf 14631067738))) (node (node (node (lf 11476885643) (lf 14630469656) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 882810540257738772) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 111057654333448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513899808129212) (lf 846777889042399280) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 105564793733166) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288176160) (lf 114355585286192) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345474257) (lf 909804097522712588) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227941) (lf 1062947375842918450) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 8265006128515753967656) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 122609505992784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 909808495569223700) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 1098986069003403332) (lf 3178857) (lf 3178857))) (node (node (lf 26941189349391) (lf 1008926169741606988) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430990) (lf 828753594659684360) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980549861) (lf 891820483057057828) (lf 16980549861) (lf 16980549861)) (lf 1080987066810892384)))) (node (node (node (node (lf 1335431) (lf 6862945479326081286160) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 14965571592) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 6979715080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181884600) (lf 115455700910116) (lf 17181884600) (lf 17181884600))) (node (node (lf 11745222795) (lf 954863182198259736) (lf 11745222795) (lf 11745222795)) (node (lf 12953526441) (lf 103360468844580) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439131) (lf 8707529812508821061644) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 990900775847247920) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 12885524544) (lf 221207) (lf 221207)) (node (lf 125358554259650) (lf 990895278490615868) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 6936741465019331723284) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8707800052675719594040) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 7822284274044454305838) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140365) (lf 76969035268104) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943823) (lf 846767993437601828) (lf 16040943823) (lf 16040943823)) (node (lf 3391869) (lf 9003074071839315427408) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 864770298393133072) (lf 4630814725) (lf 4630814725)) (node (lf 3825623077) (lf 129749620613128) (lf 3825623077) (lf 3825623077)) (node (lf 7852433477) (lf 891813885987192840) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 828753597881057318) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170764) (lf 138546787221528) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001260109979) (lf 129755190755364) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294605) (lf 846753699786522636) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050817) (lf 9002839868166017318962) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 117661971955796) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 122608700686404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 7674647256766074994708) (lf 16443613413) (lf 16443613413)) (node (lf 3293515) (lf 9002947960054632546364) (lf 3293515) (lf 3293515))) (node (node (lf 1384614) (lf 954868679756578880) (lf 1384614) (lf 1384614)) (node (lf 131405532717199) (lf 828743699054886920) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 120952453464100) (lf 132507192107217) (lf 132507192107217)) (lf 105564055535640))) (node (node (node (lf 1677860873) (lf 9298122862643030704144) (lf 1677860873) (lf 1677860873)) (node (lf 7852236837) (lf 122604942589964) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 945863679390810120) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 7305793452179133595690) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 100066832859176) (lf 14161436819) (lf 14161436819)) (node (lf 138551351550138) (lf 1098971775352168490) (lf 138551351550138) (lf 138551351550138)) (node (lf 138553297944788) (lf 8707691942095406694412) (lf 138553297944788) (lf 138553297944788)) (node (lf 3211529) (lf 909824988243640370) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 7600842277067709333544) (lf 417827) (lf 417827)) (node (lf 565257) (lf 990902975072010314) (lf 565257) (lf 565257)) (node (lf 7315742795) (lf 9002857866071852417044) (lf 7315742795) (lf 7315742795)) (node (lf 3277149) (lf 8707773037675025088580) (lf 3277149) (lf 3277149))) (node (node (lf 8633913991695749628042) (lf 963883575726948428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448785) (lf 103358119837704) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 891813885987192868) (lf 16577880275) (lf 16577880275)) (lf 963862690173468712))) (node (node (node (lf 1206973497100812292) (lf 783718697226534936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7010591510958326464662) (lf 891794096455729172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 114356189265928) (lf 6510272597) (lf 6510272597)) (node (lf 1056863) (lf 1062950674377408560) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 119858445107246) (lf 14429905047) (lf 14429905047)) (node (lf 869299194305118368) (lf 129757338239024) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564941984) (lf 990868890815528972) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 7453331383668640809016) (lf 3162407) (lf 3162407))) (node (node (lf 127004935774343) (lf 1008898681950797864) (lf 127004935774343) (lf 127004935774343)) (node (lf 981897982089117834) (lf 990907373118521426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 936830093333495828) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 990900776652734534) (lf 3244397) (lf 3244397))) (node (node (lf 96218744414351) (lf 8265105228598277226574) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 936839987327189000) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 107759119400996) (lf 7986667575) (lf 7986667575)) (lf 864770297587499024)))) (node (node (node (node (lf 1597579) (lf 7822176171160722800656) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 107758515421192) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 846774590507466760) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 129749620686884) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 1008908577555300376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 108864469516324) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 76969035464716) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 990906273405468720) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 123158187999296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 909834889686761540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 882786895388868628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473729) (lf 1098979471933636664) (lf 3473729) (lf 3473729))) (node (node (lf 26940786647049) (lf 9298023799943902789678) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 882782497342062600) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 91266444738596) (lf 16040714415) (lf 16040714415)) (node (lf 3506557) (lf 1099008059235991656) (lf 3506557) (lf 3506557)))) (node (node (node (lf 107762072780933) (lf 8855301925681393827856) (lf 107762072780933) (lf 107762072780933)) (node (lf 4094058517) (lf 76972189581324) (lf 4094058517) (lf 4094058517)) (node (lf 51132995510293) (lf 1098979471933243400) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 891803992664358950) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1135020364117164056) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 122606686961702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 990868890009862156) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952545) (lf 7305793456577180106802) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346521) (lf 138552693194836) (lf 4362346521) (lf 4362346521)) (node (lf 7047012421) (lf 1098986069003329604) (lf 7047012421) (lf 7047012421)) (node (lf 1892455) (lf 6936804515414115024916) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 1062952873401057340) (lf 3490127) (lf 3490127))) (node (node (lf 1400875) (lf 8855365002464456196160) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 909808493555515400) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 828760191729549348) (lf 132507124990160) (lf 132507124990160)) (lf 12215148598))) (node (node (node (lf 1138699) (lf 11274616856) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 105013292859412) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1098986069003108360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224522429) (lf 9003074050948594499626) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10000416900) (lf 113260972589096) (lf 10000416900) (lf 10000416900)) (node (lf 516143) (lf 122607894986800) (lf 516143) (lf 516143)) (node (lf 778327) (lf 8707709956493916209164) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 936846586007912498) (lf 3375377) (lf 3375377))) (node (node (lf 10773348921001831055364) (lf 8855220874082240544808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047094281) (lf 122609103339594) (lf 7047094281) (lf 7047094281)) (node (lf 16846266603) (lf 7748515297854340235284) (lf 16846266603) (lf 16846266603)) (node (lf 3490145) (lf 9002947964452679057476) (lf 3490145) (lf 3490145))) (node (node (lf 15906349197) (lf 963886874261880908) (lf 15906349197) (lf 15906349197)) (node (lf 7584096337) (lf 114354578292744) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 1062950674377408548) (lf 16309182643) (lf 16309182643)) (lf 1080963977066709046))) (node (node (node (lf 9731940485) (lf 954855485616750616) (lf 9731940485) (lf 9731940485)) (node (lf 9076653868811560468630) (lf 945837291984273428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 120953259130888) (lf 6510272537) (lf 6510272537)) (node (lf 974959) (lf 936852081955274800) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 105565330604086) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 882803389875388466) (lf 565315) (lf 565315)) (node (lf 876645) (lf 81367081975828) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 9002857885863061717048) (lf 3162411) (lf 3162411))) (node (node (lf 6715398561535624495238) (lf 7896161319033439420456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 120959097700444) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177957) (lf 945837292588253204) (lf 16175177957) (lf 16175177957)) (node (lf 3457393) (lf 936859780147445834) (lf 3457393) (lf 3457393))) (node (node (lf 855780147877691534) (lf 8855446078252865290324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 882798990016725000) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023607) (lf 945864778902454308) (lf 2023607) (lf 2023607)) (lf 1080943082922508304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9664299024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622121) (lf 9298167939321234718810) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953392339) (lf 101158828245000) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 111057654333476) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 864786790262095896) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 81370840555540) (lf 35737953558553) (lf 35737953558553)) (node (lf 794649) (lf 666609713080860684) (lf 794649) (lf 794649)) (node (lf 2105583) (lf 909834881834975280) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 105565599039546) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 990889780932476978) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 891794094777729044) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 882806689014251576) (lf 3359023) (lf 3359023))) (node (node (lf 1384489) (lf 8265123222106065813544) (lf 1384489) (lf 1384489)) (node (lf 59929625469003) (lf 129749620686943) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 9003001981259928535060) (lf 7584211023) (lf 7584211023)) (node (lf 3277173) (lf 1098989367538286666) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1409359877) (lf 7084333429808762830864) (lf 1409359877) (lf 1409359877)) (node (lf 133603213598867) (lf 122609103093768) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 945853783786012680) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 882796790993518630) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398537) (lf 1135012667535654936) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916399648939) (lf 115461539381284) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 909804095509135372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 1098999263142838320) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 14362001484) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1004417079266902084) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 1062930883168043028) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 8707746011679214305340) (lf 3227973) (lf 3227973))) (node (node (lf 31339370061833) (lf 8855392014166615818286) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300615) (lf 1062926485121237000) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722499121) (lf 891806189405683748) (lf 62129722499121) (lf 62129722499121)) (lf 837759150552727568))) (node (node (node (lf 11208351879) (lf 1080943082922934288) (lf 11208351879) (lf 11208351879)) (node (lf 4094107685) (lf 1004413776973873164) (lf 4094107685) (lf 4094107685)) (node (lf 121510330785941) (lf 990895278289027080) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672121417788) (lf 1098969576328986662) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10403094675) (lf 1080981565829988376) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 1004423674323501094) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 801717706465624076) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 7748524321546269409330) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 123159932829786) (lf 12953329809) (lf 12953329809)) (node (lf 860231) (lf 1004423676470984774) (lf 860231) (lf 860231)) (node (lf 16577781959) (lf 8117396136133673811988) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 8117459212916736180292) (lf 3277139) (lf 3277139))) (node (node (lf 12550791339) (lf 8855401031261475225664) (lf 12550791339) (lf 12550791339)) (node (lf 7583965263) (lf 1062930883167813640) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 936846584397053988) (lf 7852679251) (lf 7852679251)) (lf 622659))) (node (node (node (lf 10403029131) (lf 622616) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 81370236190740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 108858631045128) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 990889780730806320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 122608700391472) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 8707745985290935238668) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 990889781536456754) (lf 3522847) (lf 3522847))) (node (node (lf 88858040197222780681601030) (lf 864783492532666408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 990906273606893648) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 891794097059708948) (lf 16846250187) (lf 16846250187)) (node (lf 3260771) (lf 8707854102468317904964) (lf 3260771) (lf 3260771))) (node (node (lf 15839232140) (lf 1008923970718318668) (lf 15839232140) (lf 15839232140)) (node (lf 123709085573265) (lf 134148203511816) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549875) (lf 990895278289027108) (lf 16980549875) (lf 16980549875)) (lf 116553870311459)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (node (lf 62126769446959) (lf 81370235961352) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410819158163) (lf 111055640854536) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753999134904) (lf 114356189265956) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 9731956871) (lf 1080959575597105176) (lf 9731956871) (lf 9731956871)) (node (lf 35737953443865) (lf 12818186276) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 7453151215494289850380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 1062957271447273520) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 123157785346106) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5704884293) (lf 882808887433527356) (lf 5704884293) (lf 5704884293)) (node (lf 1925351) (lf 1098959680723779604) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 8117477220718175928376) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 8855256906177794457646) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 1099008059235991647) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 765703198936973348) (lf 16175194343) (lf 16175194343)) (node (lf 3187075) (lf 9003002014245277368400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 8264925050528321617936) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 12818645000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820741) (lf 1098976173398310920) (lf 6241820741) (lf 6241820741)) (node (lf 16846250171) (lf 7231925408891845099558) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907429036952849055752) (lf 119852807847960) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 122610311200804) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 1098955282677268492) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105597) (lf 6936804531906789441586) (lf 2105597) (lf 2105597))) (node (node (lf 1826971) (lf 16912449612) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 1004423676336767044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 7231925398996240449556) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 8707773033276978577468) (lf 3162443) (lf 3162443))) (node (node (lf 89464347826477860678582280) (lf 9298167915131978907694) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858267791) (lf 765693303332175880) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 107756703318052) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1335320))) (node (node (node (lf 13356032135) (lf 9298113855443775946768) (lf 13356032135) (lf 13356032135)) (node (lf 7852204069) (lf 990868890211549196) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206597) (lf 891820483057057800) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067245757) (lf 6936777505910978658346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161207443) (lf 1080987063388209176) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 1004410480452206634) (lf 139101174472891) (lf 139101174472891)) (node (lf 123160135155924) (lf 7674674273965792755724) (lf 123160135155924) (lf 123160135155924)) (node (lf 3318163) (lf 7674755359649806499890) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (node (lf 7047094341) (lf 1004417079669555274) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 7231970434992514236436) (lf 7584161833) (lf 7584161833)) (node (lf 3391835) (lf 7674755369545411149892) (lf 3391835) (lf 3391835))) (node (node (lf 15772115115) (lf 9298167925027583557696) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 3221520392) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 1062947375842476068) (lf 16846332147) (lf 16846332147)) (lf 15033720928))) (node (node (node (lf 13624369291) (lf 15033171992) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 882786897200971796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1062960569982205960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9335178535360133824700) (lf 882806686598234160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 11677564974) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268019740704) (lf 115455096930352) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123709890896033) (lf 8707773006888699510796) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 1098976173398753330) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 8855301938875533361192) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 1062963868517261392) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 8707773011286746021908) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211625) (lf 8117477228414757322822) (lf 3211625) (lf 3211625))) (node (node (lf 25841409253391) (lf 1080987063388209228) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329751184) (lf 846767993437601800) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980549845) (lf 909834881834975268) (lf 16980549845) (lf 16980549845)) (lf 9663873040)))) (node (node (node (node (lf 1597575) (lf 7084306408210998558736) (lf 1597575) (lf 1597575)) (node (lf 62125695639569) (lf 122606686879752) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929188018558074372242) (lf 129749620228104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181868216) (lf 120953259130916) (lf 17181868216) (lf 17181868216))) (node (node (lf 13892706443) (lf 963870381587218456) (lf 13892706443) (lf 13892706443)) (node (lf 105565532897448) (lf 107764957872164) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 9002677717688710758412) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 108858631045168) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 116561118134336) (lf 221199) (lf 221199)) (node (lf 116561454579844) (lf 1098981670956818492) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 801722100888240148) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 9002947957855609290808) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999399) (lf 7896071250339426730030) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 801717702841434120) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 882796790993436708) (lf 16040943791) (lf 16040943791)) (node (lf 3416479) (lf 1098993765584797778) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 7822284257551779889168) (lf 10000375941) (lf 10000375941)) (node (lf 3825623061) (lf 134148203995144) (lf 3825623061) (lf 3825623061)) (node (lf 5704818709) (lf 936849882931986440) (lf 5704818709) (lf 5704818709)) (node (lf 68727732019261) (lf 846767996390572070) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114358941237388) (lf 954876376337989656) (lf 114358941237388) (lf 114358941237388)) (node (lf 138001260044443) (lf 129757338239012) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605909) (lf 882782497342357516) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105585) (lf 8117414167024857743410) (lf 2105585) (lf 2105585))) (node (node (lf 1826959) (lf 119860995244116) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 1062957277017636932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 801722104512135188) (lf 15906676933) (lf 15906676933)) (node (lf 3342667) (lf 990895279094595644) (lf 3342667) (lf 3342667))) (node (node (lf 12349415590) (lf 1008911876090331200) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297806) (lf 846758097832804360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 6979715108) (lf 141303419347153) (lf 141303419347153)) (lf 131952334995480))) (node (node (node (lf 2751602697) (lf 8265123208911926280208) (lf 2751602697) (lf 2751602697)) (node (lf 7852236821) (lf 1062926485121916940) (lf 7852236821) (lf 7852236821)) (node (lf 1098999269653364932) (lf 990899676335603720) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719069) (lf 882798992432857130) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 97862910623792) (lf 532543) (lf 532543)) (node (lf 138553499295956) (lf 9002839847275296391180) (lf 138553499295956) (lf 138553499295956)) (node (lf 3244301) (lf 9002920932959310135346) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 7822203205952626606120) (lf 1368227) (lf 1368227)) (node (lf 7046995977) (lf 1004423676739420234) (lf 7046995977) (lf 7046995977)) (node (lf 7315742763) (lf 7305793440084505690132) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 8117504248913009967172) (lf 3318163) (lf 3318163))) (node (node (lf 12684976269) (lf 981897974504865868) (lf 12684976269) (lf 12684976269)) (node (lf 62128917192781) (lf 107756703219720) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880243) (lf 936849882931986468) (lf 16577880243) (lf 16577880243)) (lf 1008898686447255592))) (node (node (node (lf 9887797105876965343236) (lf 819747494782369816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 909808494965243924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712789) (lf 1062963868517138440) (lf 712789) (lf 712789)) (node (lf 1007735) (lf 1098979471933243440) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 123156980039726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 134148203995184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005126304) (lf 8707854071681992327180) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 7674692312553558081592) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 1080956277062467624) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 1004423677276291154) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177963) (lf 8707800032884510294036) (lf 16175177963) (lf 16175177963)) (node (lf 3260781) (lf 1062958370959196230) (lf 3260781) (lf 3260781))) (node (node (lf 131403384971431) (lf 8855446074954330406990) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429430928) (lf 91266444738568) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023667) (lf 1062957271447273508) (lf 2023667) (lf 2023667)) (lf 79169937670160)))) (node (node (node (node (lf 1335443) (lf 7895963147455695224848) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 122608700391432) (lf 3959873587) (lf 3959873587)) (node (lf 6241820755) (lf 882803388063301640) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 134148204068900) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 105558217064472) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 111063492804644) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 801717702841630732) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 114356189265968) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 131954281152576) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 909834883244310596) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 891794094777827348) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 9003074058645175894072) (lf 3506497) (lf 3506497))) (node (node (lf 57727649128485) (lf 1008901980485681198) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625468941) (lf 891789696731021320) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 1062940778772611108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707))) (node (node (node (lf 1105927) (lf 9298023783451228373008) (lf 1105927) (lf 1105927)) (node (lf 7852236851) (lf 882810539720867852) (lf 7852236851) (lf 7852236851)) (node (lf 64327672045589) (lf 882808885621522440) (lf 64327672045589) (lf 64327672045589)) (node (lf 68726792364093) (lf 8117504232420335550502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 1008922871206674456) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 860285396503117862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057741) (lf 76972793659404) (lf 68725987057741) (lf 68725987057741)) (node (lf 17248952513) (lf 7453367409167124955186) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830169) (lf 119861129461846) (lf 6509830169) (lf 6509830169)) (node (lf 4765294601) (lf 1099000917779185732) (lf 4765294601) (lf 4765294601)) (node (lf 7047274567) (lf 7231952420594004721684) (lf 7047274567) (lf 7047274567)) (node (lf 3539279) (lf 1098981670956892220) (lf 3539279) (lf 3539279))) (node (node (lf 10994520702000933650442) (lf 7896161332227578953792) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465229) (lf 936830091722391560) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837136) (lf 846774590507466788) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 12483584058))) (node (node (node (lf 2885787659) (lf 11677319192) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 81370236092436) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 909835981346619400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664527069) (lf 828760191729549360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14228299922) (lf 116559507521576) (lf 14228299922) (lf 14228299922)) (node (lf 1581247) (lf 103360468844592) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 7305793435686459179020) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 8707800049377184710706) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 860169) (lf 1062972121162809418) (lf 860169) (lf 860169)) (node (lf 15906726091) (lf 8117450179329202356244) (lf 15906726091) (lf 15906726091)) (node (lf 3514795) (lf 8117513256112264724548) (lf 3514795) (lf 3514795))) (node (node (lf 12617859212) (lf 981901273039798348) (lf 12617859212) (lf 12617859212)) (node (lf 6510223377) (lf 115454224138248) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 1098979471933243428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927843788759089210))) (node (node (node (lf 79174300680324) (lf 963862685005709336) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515577) (lf 1004418175557320724) (lf 1515577) (lf 1515577)) (node (lf 712729) (lf 1062970465587003400) (lf 712729) (lf 712729)) (node (lf 909407) (lf 103361072824368) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 12214435894) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 1004410480989077554) (lf 581699) (lf 581699)) (node (lf 876647) (lf 801722100888141844) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 7305793459875714990136) (lf 3195179) (lf 3195179))) (node (node (lf 8486322024707362447522) (lf 8265096200508301541416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 120953259155548) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980517101) (lf 8707809040083765051412) (lf 16980517101) (lf 16980517101)) (node (lf 3482023) (lf 8707800062571324244042) (lf 3482023) (lf 3482023))) (node (node (lf 1071961176664260774) (lf 8265123247394833252438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 891806189405683720) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 108858631045156) (lf 16577880279) (lf 16577880279)) (lf 92368640737296))))))
set_option maxRecDepth 524288 in
private def p24724 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4400346cd8d9a001a364c6c9000d1b1636280068d871b0c00350458076114418e42a385b20a8a152c2d905490e9626f83a486cf0c041b3436b86020daa1b2c30106c9101618184049af710dc6bd4fa385c24122072c4e301c90bee0a582fa860b0c147d1503d85c240f2818c30b2089404e2a59012a02f1564818501186124042802c5dd202d3ff61848ffc9fa70bf47e94fd182b63f427fbc2d91fed3f36184900486330c1418c4fcb860a3f32206c4e308193f161728fca9f670b847e241ff85ca07fa102c2e504090eee27383ba8947138c2514317860a0c5a18ec30506390c56182831486f70c241bd437586120dd21b9c30906e53ec60ad8fb28773139c1dc427785c609da13dc2e304f509f6171827c88270c2c20942c185c20b0215dc2e105750ae617082b88307055c0c1417f82ae05fa0c2c157030908a60ad8228845b056c116441b8616106a20ac30b082905f60ab817c866b0c1c19a447389ca11ca238c4e508e111be272846e84eb0b8c13a427985c609e204ac0951f6108c60ad82308457056c115422f82b608ba0eac15903a90cde183833686670c1c199432f860e0cba198c30706610dde184837686f30c241bc441986161062235c4e508d511b6272846c85ef0b7c17b42f585be0bd227ac4e109e912ae27184aa894f138c25344a589c61292254c4e3095113ce27084f289e3138427844f789c213da821c30720a5146e1859042802f146c00b4fcf89ca3f3a7f6c15b1fd93f5e1718fd6863700ec18d505b8b261702371c78d0dc5416606580e28df71e3437d470f8f1a1c3a82bc047027141562c985baa0a7013c2a58336a0a3026404a8020a09f132c27a504d884610e421a8d5c882f0c2c20b504b85ca02447e550498c4e0aea823c58f0b1a14727b1cd65084a3d8a750c6850d1a199a20bc5dd082d144e7488d29085a3a8220bc0d5082d005e289801703050af617082bc8e0b1c54382504581961062821c4e309ca104a820c5490a8a1a7a81fc1c7057540f631382bc9fe71ac47f9503b8616105a0f8c08703e133de281816b0da61daa15fc2e1057d33be1708627057d080e172820299d707fc673c59b0b2e1472671c15300be070a17dc6c105f533866708ce719c60e0c67b4ce799c233ac1c08ce699d70e1c670ccef19d60e6467050398d1a1a0c30a46458d46191281bc2e10b9e174c1604f6787120e147b35035805e40ba819c2e10b9e174c15d503182a6018c0e1502f8a560c42395c7570e5540b628785110c653ed62a58fb4a0571ad433650298d82052c17c50278d6a0be2812c6a705d5408e0a382f8a0431bf4374501fa01e1abc34f501d860e139c2728336a017052480544f98d8213e280dc06303811c2e0e481cb06f102ee3c7870a816f02ec09180b6a033082c10a882689f313840a584f8a02f035420d426585b60992455c47508fa22aa80ac3070092026c19b501384d23ed2808c06b06e91c1e3cf8706a01f188c310851ca01b051c805c091017140266d98e29031a3042803c5630b3d06060ab8180a00b01ac1bb4fb582ae3ed2801c2df0d760a4417d500185be0bea7ffc589041616c21dbc4e701360eda7fec06b06f11036314840d094d3fe626c81451ff213ac7fdc71f0ebb1d7c3ae4ff9828a0bba7fbc61f02060a8a7fac2e10c5e3fce2c6869e9fe3138c17086310d3d0c6601d83189fdf17bc3354fed8bba03541164feb81223fa60a380b49fcf17342fc851c8dab1bac3c886d49fcb032430bc03701b9184e30b86850c253f8e3ba86ec9fc306947574fdf8c720e7c2b94fdd804a0e5c05180769fb7067c757450b8a1614141994fd98aaa15c2393c7270eeb1e2c3ba4fd78c0e03d413c472f8e5e1e3c3924fd58b420fc200ec01d00160c620aec02f02a614cc0ae4fd38a5e00cc22083109fa3176c318822e9f9f181c07a846e9f9b00e418c45bf8b2216fa7e5c5930405039631284a681bf039400680de9f93138427c4fc786123f1a2e1cfc301b916f62de86870b853f1e2b5807106ed3f1631782ba9f87031c06281389f830c1429b8318876f16741db4fbf860a0e9c18c850706ed080617282008ce3139c2ce83ba8cdf19bc34186709f5f056c7d746f989ce0eda369c6d30df11dbe3c7872e86370c1418d46fd8f1e1bf23a3c3871d151b2e36587468d8f1b1c3b746cf8d9e1c0a7dec5730e5e1e3c3b946f78f221bda18dc53908aa0c6a0fec2e503f91cd618283188d9f1b3c39a46ff8dee1e4437f46f58f1e1bd2380c78b0e013eee07780f300413ee607880ed00413ede2718093011e008420784a7094a159c1bb42f985be0be27dac04f03050bb616b82ec9f6703241164fb18d161a1c0e482009f5f03242e9822c9f5b3eb478283851e1d3eb61c4839b1e013eae7d58f11073a3c027d5c38b070a3c2275ac39d1e413abe0a7815c844b055c2888225030908ce1198eaf1f5637ac11a8eba84673ad41258233048e37427d5c239049e36fa757ceaf1d6b3ad411f82551b793ad66ef823b1d693abe6e98eaf04863bf22d1cfab0b4e168c73f4fab9d0216a479e4fa79f4e3ea61e983dd078e27627d3c84b13de0f7c423484b87a20f541df884a9f4b011c02581389f4700e418e4fa1806e038a6bdc421085e35ea643cfa11f4600940148c869f473e845d5802d17213e86013802b00622e4a7cfc14505d5) (q (ReplayFast.packedGroup 6 0x44e62878582a26f1b1c2a851358abe3f32899c51102fd44c617082e305ca44ae11582290a22004c0c24b3b85c20b8c59d8ac915f52d268988b3122560cec5a45131a2560d4c1a38b18a2330b841728b018ad601c40ea4231a23208c254ec50f06ed29ce00487348463298c118873494370b841718ac88dab1b547574231a2560b8417182e50012003401d81850a2208c450d8a73153a09045804a1b94362a141a58a0c9fab0e8404f8fd494370b841718231069228441208a1aa25f113c306512d8e921bc2895c2e305ca44a62a5804f0309449e008807ea24b1ba437886ed0ede1b643ba82a100ee0f3c2b85123874e3f1a890c0630ab20daa88fc539089e0c1288ec2e105c6444606a85dd0461442e2af8582951718d42c14a6394c62a2a564c5d304552b0600c80e0957f155c6714a63a2222afc120823b0486298c5608ac905c20b7c88580dea2371bac36386ed0eea149c2d2857109fe154288cc68b0d3214e430651178d161a6430a51158b96030c20151138d161a64308511185c20b8c11590bb0ba6298c12c8ac8a21f0b8c16f8296a21b1a2c34c860ca21717bc16a508b87ca422a7b1c3e91ec541d683a8eaea21305640ab81fea20f1adc2dd50958bb64252323c61d0c8d44166a28f1704b2375a858c02120a242c2881c5391f9544061008203039605c428e43eb82920fac84550ff8ac2160a87ec6850d2a16ea87dc10d0c62129a87cc6af0bde184287bc6b90c2143d681a82ee8547187415150f385a233ba878c60504f943be35c90ed87e23f22875c14721d30a5487147138e1e1c4a873cea91902067470e50e5834236da871c6bb2001438687090e31bb6067473950e3835606946d550e1980e30ec0cf8bd2a1bf3eec2384f8399c21e1c7a8839d1f05033e06980cf0271437625f84b11291436e203846aa1b321cc25f8866a1af0eec1f650d5897e12ec49e50d3827a0b2c353828b05d541fe353861b097241fa139c22504e517d62ce809b077103ae07585f4846742ec1195025828a4092385c59d1fde026c101870b02de05c419a83ba9ecf1aa40a18f66a1a3101c23750bfa17e041c11450cf808205aa85ac59d216943360ec8fef07e1432e0fe90c9826209f285fcfed217e08aa863c6c109e9431630d8646a187090c60c50c1859a40a285fc5db094d42f610f8ff6a177032411450b981ea11c27edc6a51fb542de8288202a16b026c10145f58bea0992859c01301b942c60e48200a1130b348444fef81363fba857c6db0e5942b609580b8a157151c19a501b828a406a854c0c901c1429e0a486b31f912fd663a8bdd031e2fd23a7c74f0eb53d9e2c380891ecd422e35e8fc8a113422c0e382f9023e048c84450a58d1e4172851c17704460082850c6bf2045427e0a3902684e709cc116473b8e9e1cea370c54f00ae1b8284ec1c703bd426e1c28e8ea13317fc34f509786c2162c1d150958bae1a7a849c6bf05f1424636386eaa11f15a40ea508d8c4a131c336508b838e1a0c34382bf02564172844d05d210f1a3c15f50858a720c72841c6a720fd420635f85c0a0ff0bb483ec64720f71da438c507980aa02b2152c081022e0a9283bc039062d41d6379872ca0e7131c27a461f8c3e0d84247507180fa02da1d2c08b074941be31884aaa0db15f428e506b80fa01ec0105069895612a420384d6a0cf0f8c10c901aa0cb02241d2834b0b61418e284822ca0c300dc03f42278c56041411382c0a0bf024482ec1c70401414e3c185ae9fb73f6c16c504f8a6e0c52824c54b066919ce0868631095116ce34a8470854b0a940de82008b5b16cc33985aca07f1aac17650358dbe1c7a817c0910401409635682ec9fe702447f9501b8d5a0bb47fdcffb05b11e0e3908782a033052427a4ff982923f227f9c59304013fbe2ce82008a27413428946e1815a1b842d84fdf8d961ca27edc6470ed21d6a7dbc1991b6d0bee16f82fa8dcf1c143734f9f8d9a1b92340c11d0d013d9e05585af0dc31b843c14f638b220ee2675c08901591e862c981fe8f3f03542ee822e8f2f002400980e28f2b02347db479185ca33aa3c7d04d1ec51e362948fde85af0b5c7fc478b89c2413a3c3c38b1ecd1dfe1ce90348c47188c7f941f185ba07c23bec2e5207d1de610b90188ebf0b5c812475785fa40ba3a8c55920351c2e184870a89d71abc7f7436d8a4e3f6a177c2d705dd070e0a981c2838b054c0e241c182a607021b4c30106d90b6626c84ea84cf0b6c133416b82a205aa0b4c15102d1059e0a8816685430c041b4426385b6098a110c2d9054107ce16e81f2837f054c0df415582aa0882391c2d71f3d0bae16b82ea85d30b5c174431185fa0c42201c30308050ffe18183fe88030c0c200448f89b6123a1d1c4df07451b4639186d08e431c8c39046e18e461b8208ec75f02391cf63af873c8e2b1d7c3a846df8ebe1b7a003c715000d1bce38a86f28db71c5436d46cd8eae1b3236cc7570db11d263ab87488ed71dfc3be470d8f1a1c323b4c7970f291d3e3cb874e8e731e7c39c47118f3e1c423b3c7790f0d1d563bc87548ea71e2c3a947318f161cc2384c78b0e111b5e3c586d68e9b1e443a647638f1e1d8a361c78f0d851d063c787408d031e8434045038ece140a3b2c7650a051d8e3b185028dcf1dac28146e58ed2140a08ec6e502391b46373811c800f) (ReplayFast.packedGroup 6 0x2f6c5e8856100c22f343b2874b0e921c140038dd50dca05941288bd282cb145c2a9822f045a0a6413481c502ca2f2a6eac52317c5373e030838922791d9620e80090eca100a658c14f02a62f942b08bcc8e031c0412b8517001a09645e68bd10dce2f52380c05f02a6008c29485170aa6171c20e800d001209645e887011ba9327e004800d004600ec20e8c9e8ecb118c2328cb08e03143c2a983030e061c043a486cd0eca100c231832b1961327e64f8da79b4e090c1228baa9b4f2ecc12c8bd0993f15ac2af85170a1e171c181822f045a0a6464f8bab17ca2f34060825102a6017c55f8bd30e0609a43a486cd1796100c022846319630cd45ec4c9f8ad6157c2a9814f04b214c41278bc7175e2ed455f82690e022eb43b285411789171601d8023001a00245e48be7196200ec5e480c117ce332420e8da7190a094c6268c9f18e2003400586fd0e8209046178ddd06f2122c20285c51b9d377628b856b045e300c14c8abe9b4f327c6388be700762f240608cc9083a0034005855f06f2122c6d386fd0e82101453685010b8a30bc1298c4d03b2300c6eacce3053208ba6d3cbe700762f24011800d001232c63748ddc993f327c642806117ce053c01d8bc90182008c006800906060904129824d185e313461e81d918061564641852719621ba437e8ce3053208bc11485c504d2369c5fd4c9f80762f245f38023001a00242968de31bba0e2c37486ed1baa1dbc3ba8c9f18f1378e36c86f11bbb32c46414dd580c215548924dcf845e0a641538abf1805369e2ac86fd0d861d8c0b287509b4b0ccc5ec4d99854e363e1228bd09ae30cd45dd4cf788ca2eea664c2a1062932c62938eaf048209340c3818f185e30f45fd826922a232be2888182995b157c1bb4ca38ad60de2189d0911d5d0a8601c803b0046002c29c8537062605ac21282a0993f15541c586c5192e3f542b84c9780c20e2c03b42a1854244721b5c19d1a490a86150842317910a86283851f05420dac2118d7106ee0d2c6b483a706ba35e21b5c36b084636321b5c36b0846343a1b5c38b0aaa01840d28eaf0dd21bc4376876f0db21dd4362836b1fba01dc2b885730742122c25b809f0b4218d41f884d51ae50a862118c9682d700348a3816b06be0a8264cc6e91d5d1b9e153822e8da73f3c11646c580c215548a742a186062f1c5d58bc91722171c1504325845e0a641538abf175d0a860a785090a3e090c12a824f17662edc5da822d045e09a414c82a7175a2ebc2a085570dce2afa0b5c5090a0e147c2828023001a002c00480c102d6171c150825917ca2e4c12b8bd5064a1d2c382824517a208bc14c82a7157e2f32192c30308061014231848b066a0de45ec8bdb0a7e01842aa838b0fce0c947cf42a18a12147c36286d304b2171c0608a9f048a0d7428385051b8e327c3a2873105420e2c6e28377074e3262150c35d1b8e14141a58dc3066640c41d08dc500c215541504c9f8806118c19a8c998696370a54fc2451b9d1b4e12c86d30b8e030428485070a3e141412b9063045e06640d6834b06062a7c381874908061014231848b066a0de464c4a9f953e09a487046d38a0a147c12c85c701821424283830304ae0944116822f0da61d2c201840508c6122c19a83790696326614c8dd51bc638046fd8269054e0e2c6cc8da70fce150453146d38532097438286d319322a7c1348ddd1ba62afc1538da4953f0a646cf8abf1b2a0a9c6c746c58b8e0c0c54f86c4993709a40c14c998a82433a54fc25904ae0944116822f195a328c650825d04d20a9c64c8c9b02a215040cc80410aae33da362c24504b2327a0b5c5090a3e008c00686c5195e2ea40b58241199105ae657824d02d6335a37bc3e7066505ae0d2822d04ba09a46588541008205ac54f8eae8d8b03042848023001a0c0c8a58e21190a053c0d2824d1e3e09047788253045a08bc7a0825d04d20a9c7248e5d0a82010402f816b0dee1b128a5c5090a3e008c006835f17ce09041298c2f189a45441178bfb05320a9c0c7914b18054546126822d04d230f28a7c38b05414526134822ca28f1424282800d0012451c6c58d0b178a452419a914d8692359a8a5c5571d5e4084671514987f23f3c121822d1a6d451e1fc9147066a3f3c8a48e1f048208b47775149848a09641168dcca28f451c6ff82591ef1451e1a48c8304b22f8a88ec4250846362a818c5070a0a0e9c1998fd380220dda7dec0610aaa0e2c7de82a0957300b40148b9c956b073408482b8954f14cc01a8eae953f1bdc3754a93892240c2517c35306aa28ba536c0c30b96101252ec5350be528ee2168a0d84762bea3c4c5a5166110b65068a6d1476447417082e305be08a485d822b017a171428b85d315260b5455c8aa7152e297431a842d03ba2ad454f87890bc92a7e21687490e5610147e9848b07063ff454f4a939572297412b8a92a2831bd40b44a6d941a29b42978a9694db283417082e315922ae250dc00d003201fa393c3110e4e15c2506ca6d228645045068a1b04b22e2a506c3551419451600c8228a2870b8417190baa2830d4c5364b3b8a2e08aa536c21d05c20b8c85d8b3b04b229b289fc3a707e11e362ab878ca27b12341b54fe39fc615c289dc2110432221a88cc05f00c22b2c88c8b1c9693079c0ef856103a9298e2ac86e7202d08c61188b4914c5))) (q (q (ReplayFast.packedGroup 6 0xd8c01f83c1064e037c20e845108a62d8c57c8b3f071616940e2416586021ba4378872b11522cac59f81650b8e1d8a2b9c76f0d89134627084e30dda1dd42b9863509a11b962a08041033205a2280c5271fc112362938eae884f138427184530dc90e8622383a087fb113c381436386c600fa1fdc4e509ce29cc19843b58a0a0cba1b1c68909c21a5c27188b914e244bc26743278d121a5c2f0860c82cb139427385410a7e2b0c8218b1a807f00fc545415d958e410c5a3403f82ba123418d842702ca2cbc1c2802f078214941da8b7700c20c0427284e309ce1c144ee89df13a61f9c18883fb07fa0d8c39286c30ec600fc19385008e0b0ed42108b7682cb109c0b2842f071224920b2c389076a138c0b28b2a884f0ed45a98b571642109c1cd8924891b0ed42718a8314f229fc246841f126d05761e0841d02ba2a0c53c8705089229c4292802f0eca1cb43798a6906da2982382ca830712138c53f8165891a24a20aec3c1083a11542268165115e017c0a9815d16ee2d5c59783030ab21494017838506221c9439686fd0e8222ec45e8b090186172c20180070ec6119401f85018a7a40745a3415d8782107422a844d02ca22bc02f81530d121a5c3828b5316421494017839b06221c9439687410de61ccc28088cd154618540ae827f031e22d2466c44d16a60c0c20e84e509ce030c201800708ca00fc1988b408e671d0437e830300be054c45d88bd1606030c2e58403000e1d8c232803f0a7a40745a047058ab22334595848d1b9e1cdc39987050d9629b457f88bb117923362ac83890a4a00bc18887250e5a1dbc3798dcf15560db457848bd8ba6032411748bb8532338a457c353159d0596226845509c21394271816511722cac5908b2f091a1e1c45748b986a60f02457c9e513da11f445741658782076422a844d0d221a242708127025e138c1a98b2b16422cbc588848d128e17bc4a482f90596059245acac516162c0c1348fae8dcf174c37345b98016006406e43c1951616e459a83c106362a221e0c3c101f228ca266c65f09c2138c22984cc916714dc82248a9870a0c42393c4e309ce01c42b5837a8dcb198c26846cd8ba608ba2dcc35514650f06271872709c20f0431a84d28783138427388bd17120f045b686cd0b722cd41f686e507dd1b3636688bd0d221a2445a88a90bde19a2454c727116a198c54546cd8e061c9a2dcc6cd07062d721e0c69b0d1213841de85b911520f0445883c3119d0f061e083cb116522a627084e7117222a41eb88ba917b138c273832916ba2e0446688bd06c222d25c0c7270cbe2a2e3448a638d2e183252ad07b0c850cae27284e3065521b601a907506211d961cd83108e9317bc06f472797021384271886f10da12c4433470389c2138c26746e58dca1c0609b81270a6e3f2c05a46e58d361a242dd46cd89c6139c808832914aa0e745c445c5a15e325a2a9c0090a0a1cd228dc1eb02d1101613482968743139427183a0876b174428d43a181961052195c30b20090ca627184e7064b157c1b943238c62043415f41c58aaa14ac39341b382ae06ca0dfc04f2091059625684b3094e246a0b1c6b70c2905460b2803b17561714664816304a22f4c12b8bd51b4e03045088a150b8e1074006800b00120fe422d815117b60ddc1bc848b0932125c26484050e961c140e28299054e2f3402f81bf179e3fbc0f58bcb044b09a4112822c838b08a416a826d04d60bc41798139076a1a7a0a8c03b175609445e9825717aa369c06085c700460034004830300c207143a587450d961c14398832517ca14a42aa86c5064605440a98bcb179a09a46cc822886470e8400383230a050c960ec8bcd02a6405c3a88bcf053207ac11482691795071601d8bab04ae2f546d380c10b8e003418181c50eca2f2c288853d02a208bc14c82a717c62f342918a62864714f41948da4838b00ec5d580c1083a100c3b284650a962f620b2c5c504b2171401d8da70b8a00ec0b2824f1769059601d81630646171429885c7199210741508023001a00240b28eaf0dd21bbc37586fd0e821d9c363840308c611945dd83350a2214f40e28bc5178e15442f285a1151505960c3832519360592192c511045a09a40b2c16517590c8e01d802301820c8c3748bb106da2f12191c00b0076058c06080c317661714298814f0b8e3324006800906061bf43b7874104aa2edc1958bc7064a14442a98379177a1554362876307420ccc1918bba8aa7171c20e803b0012122c1ff8463066a33da195c0c1007617146648163049e09545db80c3000a0fe4195866508b50cae01d8bb50dfa2ecc29882a100460034004858303b20cac2d08baf176214445e2836d033e1bac363855109fe15040e08bad03d209a40c2432b83b208bc1168baf17620a6413481bf03d62eb20e2c255064a2eda0b1c5c50076008c00685530a2e058c06180c117662eac0e286e90dfa09541178bb705320a9c6718bae838b14c428b824f045a2ed41348bad1d5e05960c48bb082c733242e28c9f0a2e154c2e3841d0076008c0068009060605945d58bbd029e14c403081c50dd2369c12a824f045e08b45db8bb505320a9c1348baf175a338c7578a630e06058c36641c58a1e154c18187410ec61b0c2018463065635c20b2c5c51992091412c87011962327c28785530b8e008c006830317ca) (ReplayFast.packedGroup 6 0xd7c61f51479e4a0d5462451418aca075289ec9e507d943ce879891ca25f40641f651258a860cba588c1211621014604780f100a144062829100911b233c451820f1119437e18390dea23b0b141658912a0930484824490f858a243a857c5d3215d446e0ac81e2a1e743cc4a551018a0e167a879c20f11ed24461628910929f253c10790e5859623ea4a7c2cb129d42c634e868f0d361a1c85850cf85820b52865c56306ed431e04983ec80cf019c0328138a173034415482288093012419950b1a0820612856c11f215942be7f0845ca14704ac160509781b62402848c27f036141d60ac815702b6432a833c6610be52c9e2a18b26802b005419950658a22145c2cf506384f209dc0788180a09304c405c5045823e0be2810c15702b609da80ec79f1f9d1d962cc876495bb3cbc56e8f269aff35fc2108d62a02f052c874500582da0a4c6d2440988120c2e237846b01e60cca183c30b060e11aa7fdc0f504fa3f3c7f0c15b0616177428e4fdd9f9e0a5a7eac15902ae2bc20d4c1a9034e4382790c00903091cee240887c8c3f11c4790846a8207040c39d861e9f5f036c46f4fab8a6a1832324c4c10bc619227cfc6d51c753dce0cf818917ed3d9e0d58191033a36726b4c6870d2a35a204ec019002602727b1c0f504f93d2e0ce8d0a9e8b2f44534834b1701337606d893a97a329845e88f411c3d29b65368e131a1209146e34b8199ba2e027a0c24504b23732796cbe3048630aa791c11f094d3c8607784189e3f37d40ce8c589c07380c0d5819f17b938f6094827c9c1300241994e039c1e067463a4e018d5a3fec3914bd194c2342a534ca6917a137c65ee8df106ae383a4fdc47d13f537ee7e180f69bdb0f9c7fc4de381a204e26eecfab19aa332c1c18ccc9bab043408284189b9f0d247a44da786923dda6d2c0f504f536668a086e89aef0d247b94d719f0a33e41c28f6a96bb03445ae4b41816a2d0405b4d698be21832683c0cf083133de5e382411859338e77682411b1131a66718c690676316a671c35506923d2a66ecda7179209046174cd999b22f1266dc0311d5d33661208c2a9963410c80a81fc993f0ccc04c81fc99372eb4027859d10b1325e025818297a3380c68382451b852f364c4848711052ebe08682c08b8b17147048df7070238625d6c04f03012e265e5819317c52e066d38be696db2734452847d138d2d8e6358c83067a31725aec2a9045d2d4e5a985a90b4e36225a9cd770b4a35d25a0c14907d92cfe34386950c291bfe1a38bd882d31bfc0b44b1b967e169c58d4b3f9c3a16a47084b35966a2f5c19d8bd8966b0d241aa8dec96570e2c1d14b27875a013c1994b1b8b4a383a013c02717ad2c4609880b49617132c3334b03828e400257fc6870d2a183257cc3a91f8d2bd636c8c968b8b17146f983871bdd17161c183991c090bf601785c505f92bc604881fc95d707dc2cf4ae199b60e0c66c4add870a337256cc11f025602d2563c3a91f991e56095879480b700a402d48af87c222ba562d10921612b0e6739100957b056c85141278a52049a55cc19f223509ce0258272956f0f3c7b34a1781a2285a555c02d1d5d22a601788a88c3f022c84b41038206187a3c5c14320cd14060148500806b00d455c477f8d661e2a17ec2fd0efd1d460a987508e471ab43914aa381263d8a545ce5b03d63902544c7c10fa60b1c3df41a9a1c2066c0d48be29507017c2ab81c094ff12441bc4a798c0e42e2539c1c7064528ce126825117cd2766026833090b3150c199484b8d3a1a5427280f308e2211602481389083212c420884507922762420c3df078a2102423c85907be0f741e8884690b328cc42c83d3108928ce1f083d513dd288e0d381ad21c922de2408487116d230e240848711850d165398a2314660d2c1a24a2394e6288c629834318b129ce53c8a3314e60d1253cca23189d29ce519835d1e890d161a28f5894670d445194a718a8205a2536ca6d048209647704a6d9af2090c69a4a6994d2090c1208d6894d334c412c8ecc94c3298477782591a6d298612182411b1528ce1ab833f1ee50d161ae83451e91288e5118c75067a3182511c34f0672319a36ac357067e38f202dc18d0daa016a50cc231031a062450c4a17825e04b450ad095045d27962738093027125e60ab83070a96403a466c141027a1fba45dc7530e8922d645a839907063cb245acf23070e3c82459c86501b6245a457c58701121c7c38e86df0e7a1dac83280ac8fcf0b4c84f47658b2a147216bc6ad05ad1d8e0a590c68e6701bc24c83788e5b1abc306472b8ba2106a393c5d322911c161a3836289a314e4227831c899b071c8794427878625e2202d021202d0c1629c8304874326241e2897a86c70d7c27284e71446410c50b432784d208aa0b2c5371f95049e31c85e4804b009419480250e4e00fe03981e2804b0f0427084e3007e0d8c012814f0a4e00b426681270d2e133c22883531642059459c4127807e0d8c01284cd005a0f04293814f15d62bd40b2812715c2109c1938af882cb0e2c2aa83a109a21074228845302c9049e093868905860be401685271d5e061c0d1818f04762b7455e840515b11c0e06480dc8d2f00b41b641c587da2c9a012c025038913363448697099a1832012c025142907160e28ab7007e0d8c45988b9153518d61f68b4e838b)) (q (ReplayFast.packedGroup 6 0x13de35e859109ee048c1dc4d2f9f4a0612682cd0504b2090c6974e559caa395c1a58bfc802f0bec14a86bf0b260bec814905503b207fc2be8577233e442400b51a98a960cca00bc291002e466c3064c678676319a8d3c60308e1341668282451b81469684a822aa347308419d8c1e9ac736146b183811add17667528e99071632f22eac5d90baa1a7a8d0c5ff0d3e1764239519f85be1afc27085930b9a40a417d90550cc214d42f986090ec61a7c262855d211218ca2e7c443209d17362e785cd0d3d4676169902883e3162c0b081f0a33717e42fb851ca333164c8cbc57f220d45be2bc916e815b050405650f58bf61832056d0f50159465610c918ca2e70f942c886bd0b8144f635d8b02a24b17bc396437186e20eea82cc6af0ccd414e2f3872ca09b17ec238501d8b12021c37050058a0a1424185861f0832004c199481390262574411820d12dd3f5e197912512a3151c34f481392a20864107881292a3254410888169f6f06fc101859d22493a9e35c84f4840b055c102472b88c21cac22c48af82821aac45782ec802b145400a44418a22012221ec43d1d163a9c2208d229f533a2c1ab8c129ee700ec18b4f678ace0dca1e3c2150b0e0f1c2d84f158d1e1a0c2dd4e7da03a3f5a73ac6830d1a1832722c5a31cf91c56346864d0e591c1638283c08c371ae47e442e98d56414c17445ab8d6e17021d1c19d1b01045e1b085870d4615bc25c861b0b561e0438a873d091e045c1d14e4191a6239c10788d89b2714dc2c1490f921e24724d6c9ad1b2538d62a785ac84e703341394aeb8aca2baa292c5330a49376e09d91729b4b17f480243a58b160e926c0c52d1555333e3038da4975b152c5d64ac78ac62b1a370c3e10dc1326e2a28c9a99670eb442c49ef9cea39bc1ce8cb293b7276c4f7838f072e332a4f7cccf073a3c0a4edcf151e120e4466a497387360e3466746fb892a043a0d7c1af0df61c6a1e2c9ef1f5225cc1e289da8f1f1e3c8268437084236024e6c9cd13f927be7d4897313dd27de1e9898892e73ea41e883bf13ed127e09484a6887f01bc24f810e884f376c73f43a1874225cc1eb8426887b10f4694843b1a3910f621f843d1d21269e1038215134d376e6d6818f1c49268e10389a29b3f16d405b4be9812202d24fdc54502fd27364e688c1118f11d446349cd890627ea4d6c9cd040e08544d641a383462fa26cec0b715b22c4489e4d939c8225b25fcc88310f2083c43a41ad835a46325f6c47913052bae2a28aea9797305c0d28db892cf259c16b897492e725d41e58972832f065c7228e1d031a32020cbc19717ca063c5fc4197834a065a5ccc543075a167a5c4c1ad207d1f565cc835719951e0e7398e6f06ae301a295c357067e3de20d6c7832315068e7b38f73171106864ab8969041e26020ccc7b30faa11f43eb41979b3e066470e4195832a06845f18bcb032e2f4a0d0c1a10346062c5fb41a197da30ea0cac52b035a06540d08d9c8a5714ac6c981991bb514ae0d2818d1c69149629585251c3938de293852d0a663daa715c54503012fb60c78bec8b93171c2e48c269b23111c82c4be99b2230545f48bce9b2338ac7db8d909c5706940c68e2a9b2b30540d18bce97d306940c78be897df36546248bd5031e2fba6cace371bd206646ca4e37831a069471b4e938416221a4e6c9cd04162662720c989041e256a02dc04100b52fd67208bf490970cbc42c918f1d26125442551699ac20d445e24e419c8206640d28d9a9c83383c0c68e40a00f0ecc8034e9390b2463c00984189d1317748b44e859d0a3a5c19d8e8c9d0b0d1c1a98e8486870d0c60a83551d190d0e1af835318150ce674483431d1a0ce474b4e899d123a4c19e8e9ea307460c8ca5187a30e0f4c1ee89b6a32b453c48e51938d3a1a6c8c8c0cf0829463e34a8543061644928c6c6ab05dd462e35585ae86870d0c1a78e84a3132e94672833f19d1461e4dc83d11399461607c8d3ca307453c09e886ea303071c16881e0a2ff1a3c0828de30581459686884d29f07197c27a4cd7987a028466b4f55897e0b624e3c56307520dca4a7c94f22c926c64d88219138d338626486668f0f33847c18787073e0e6c7aa517d82ae06d28bdc15903bd200e40188048c8f15bc3234efb8592248277acef31df60e0c77a517980d20782401c2c7100545de1298d78a2eb132c3365173827a20124d8c9c7041a26c24cec55b0b0526464ce82c9132145c68a081e0907320e441f516f8b021472320c7690c81415e34e869b22a2415c0c2516d9436185a8b5c20f100145a606a8418a2cf131c3335165923e44ee10888ec938f2744108899c93530b4c81549978596204241cc833041e216a416c997107220b24cbc997042208344e34997932e08644d448399072083c42947f3a2ca44ec3fa820f0fe5459645287fd041a223a22bc0cb08ad006e007801b00fd458e800812104f5449e0049126a2c3286c11741f3811607ca8afc381073633b28aec5350b05378e34e869b019a378a8adcd831c2e090477351598d560baa131c0e904c5455e2a183369e673ccc2d28f309a1b0e146b14c77841e26ba54fc56f1fb516a654f8d0c8b4f169c2d485a518ed169e63a85a7190145562e9822c9a73090c69c51538d1e075c15e9140a2a3012c85849119222247a8a7c145027e21928a5d14706a6) (ReplayFast.packedGroup 6 0xe740038ebf072e3b040b582ff868e3af2150c567092e0de20b5c3a72351054e1ce80071d85030624b8f66800f0e7c1c5800702a605ac1a480c082d70a8469b84511dcd054e1a380c1800e0e5c1c5839f0182054c0218edb236e34d20a9cd31236e3b22060ced3236e34ca021d031074e1cd4004800b153a0cca003c38b072e001c005804301ae1cd429c8af314d240c45364043808609641814043860614a40b5804308860bfc003841d071637246e280c10b8e119403884031b461b2c0a985570a0614fc6e6430382d6010c22783471ddd017e29c873480870e7c1a38ee6800f05ac1cb838b073e0fec2878aaf000e110c7698edb06062b2a003c3fb0a1e0e2c02180071da2017c763830386063efa02fc349155d001e55783fb0a0e143c0b5838b073e001c39a80090692017c19983a71da6113c76b405f9d92113c7664007955e03041fd816b083a00ac1c585c704b22b8c6e28dc30ad6368c0a9805f000d2b8e283850f0e6a3714181c009074e0cca021c16b072e0e7c76d844f1dc209646e340078606010c23280070e96100a557c16b073e0fec2838c290886113c61381510e690fee0b5839f07f62abc6148443184d2abe1fd816b15c6110c1cf838b072e2abc7688377074e0d247634ae3873e0e2c1cb83fb155e3b4c1bb83a715950fee1cb838b073e0fec7698edb06ee0e9c6148acb86923b221fdc16b089e035c1cb8a6d02d6113c565873502a20d241c58ae304b23b5c1fd8ecc95c737141fd8dc295970e5c1c5853915963b5c7708eef20622b8a565c397071609646e28dc720622b2a579cdc504b23b5a571c3471d992b2e6e683471b8505ae0b5800d062d05ae5718acb02d52a5e29c85f282d72a5c06b856d00e60c548de831702d60d7c7714acb95e62b2c54b838b151e0d7c76a4af3952e0e7c1af8ee695c72b2c1c5839f087210945718af3151e46f476b4af3a37a3baa571d1bd1dc92b2e2848314955f3b6c7678a7f1db12a5e1c5839f05412a3e248841885430c5418b85071852308c00582a114fe309a541c24304aa09646964a5194a209041298eba94a3355411d8d3a815340d40544a118a0e475241fc83f104a08644b8483f842a085c41f490783d62a0a3a7d11d1df6241a372c1eb0dc91b4616982f8881f139484c4221883a037c21e41118a12160a083c1bd044102be083840f094902a60548111015d123e16d80e90da106461188a1103222a3a1b0c4b106c20b643a7848e8e8f0e0c3a34a3f8c4e40aa51dc2d3236928b68d48a78942f09146dd46478d46191a506c1472005264e4fd85c0931f141428885f29173026c2ea8d068ff70a442fe86148f13157c1bc46f19bf604e236ccd051d8a09046b2450d8a3214342c1442d8a0a0cd2102c15904090c0635b82930c2901d62fe8278808b411c2dd403f807e10b457d8ae300ea0c040228b3705c21a7434582e305ca2cc42dd85a51326087c4c7403f80ea011401f4075952e2b8c03a8a3f0db20b941708b01163a011459b838b0aaa1e2436146d995c608c40c48a968d8714b47f18d8086572bd4378407580e6075c2168b0d141a2a5a022ca97008a0b841728075159615840ea8019141a0b84171822880eb2a5c16181bd03be01cc51d404595c62c340ec8301159608c459881dd147e2a5c88c802d0d2e0cac37486f1008a1bf436c8b190ea22c74361857f00ea027c052913f16451b0e17082df05a90fee1d3837686572b2c1188301031205a2180c23103d62b2a0aecd7f086e10947b0414f827a05043fd40bf856a285a012caaf09c2139c01280bf07820d7451640bf87da2da2012c02511722cbc01c91ec804b28b40128b570656138c273837306ea141c00e402587f62e142988a51004a0674579402580c20c040ae802d029e3abc37486c3017e00921fdc3fb168e0d2c1e043fb87f60cae1958b2e87f714e41fd415d89ca139c020804302b90cae1ab83c0817f030405f8b0906562dda8f6c69b0d123f042dd51eb87ae1aa28f4c5372215479e1f7801707e113ee01c807e82d3479c27e84fb02d207028f3ceaf1b321ba427f86fd038136666cc8eaea3cb2eb404d91a8a3c7048480051e18bf611aa8efc5f10bd214728eec2e50b361a7a8edcb971752090c5c951d9a08e17028ebc44f2379475628b85f285eb051c17a51d38c5214741b784a8a3a3043431882bca37b14e418a4309861214d48de51cf88722a1a8dfc431237d41f683e82eaa39b17ec2374ff98d723fe2837c10d20dd18a6314862d0a39472e04983b8a39300ec18e4ac180162b028e3c03900d601fa8e2c4311659470e35c84f0a38310e450751bf88722a028dec55f0a3944b689683fe8ab3137c26d80630ab20da27efc35906b628c27dec6b309e12a4e35c90f49177178c7de436789be136c1b34757888e2a4a261c4db09b246f21ffc4db09ba171c1ff442989b613742e38429098622ec1ff44c389b6136431c8429098510ae26d84dd0856171c7ef8756a37b18e42614fdf9fbe0ffa1b2c4df09b615541b2436780c20d9a8ddc4db09ba030420051b98a6e0c628dbc4511ee546d635a82f6a367004c0b982288d531aa416c4e01828a38028d8c5e70bda1d928d7c2e30bfa1a7a836c57720d946b62c985aaa03b084c355901c994701c465151ab87d202447e291a9809e46a28cfc5fb0c1d3e9604986870771)))) (q (q (ReplayFast.packedGroup 6 0x4f43d743cf82b6055c1498ed8879b087c16dc18902b6055c0ac8e4f1cc207ac716429f9fbe2c4a14dc01b0f81058600d87c102c2006c0c481570f72081c544842684c3062410387b882c31f4c00d816105961f020b0c18904c20a6c0b087b884c309843de429b82ae098400d87b905060a5c719426182b6055c0ac82bb05721a3471e425f852a0bda0c4c7bb02ae05645788188840b055c0d1418983121eec79d8eb707c60fca0c4c7bb04c206247ea83cf05b60f341f187ac83131eec0c48fd50f4506260c487b90f760984102825f090e1ed212fc15902ae3b240fe420584c213643dd8f3b02ae0564102868105360a7c88481fd0d2a1614040907504be1f6214dc7bb040a1a0410c815b02b2399414d8e4a8d030f8c3e842058f760984102815b02ae056488487a103fa1a3c85187e285b73cec0ab81590f421faa102cf3b043208143e4829f843222ba102cf3b02b20b0c10287df22f60784039856d156d098675b87bb1e761fa40c487d707c61fb42c384df02b6055c0ac8fd5221207f43d583cf0d2a1a3c040812b024641d416087db0fc2097c87487e484bf0b6c0ad815702b2086435581411cca392c714829d053e097c130868087c7055c0ac87a083131eec0ab81590f421eec79d8fd50f5206241e787ad079a1faa0c4c15b0f764424347815902ae07f409582c10d2a41d47ea900907c6085c3d387a5043e06246e343e382b61eb43f187dd07c61eda3d4c7bb1faa3adc0ab87ed0f56085c1e7900887c7087c0298c24879f3adc3dd8f3b079e1ea43d543cf9d6e1eec79d83e3079e1fa27bdcdc71bae08dc68447a987961ea2102c15b02b20ae415d812b0d1e081279dc09b0b3a081275bc7bb1faa44240ab90b502b21e840fe81230d0e43b26f3cf3b1bce090c75b4f678c4a19aa579c15915e5006e0ac8f670036077a13bc29102b6055c13b82750d0a478a7b3c1590fce428428681e09e4f04347934f6382921dfa7b0c5fd052d3d7e2da85b70b993cce2fc854c98cb0b2c49745c98b9230bc2e58c7a86830d041a4835b1ee10d06639834118c93cbe2c885aa9e4f056c0ac86310581204e00d917a8ef31de44094c238956129431284d6968f0b2c49e484d99763a1c1ce8e9a906f21345a3883710391ff661187fc9e2f0c1c2f485f1158538e61a58efe97ef1adc82a4bf397e62fdc19e8bf08dab3e7c36a834b1c7139661ab8e589e1717f413d4efb9f5a334274ccea50e8e3a62772cf6519ca0e247a948b5916a3cbc79383811e711d6e2c885ba8da3052c36846e1842e1b82320c6410eb53b8e6bd8d5f084a3d7a6aec21505ad107e20f8d5c9dc30fb41fb8edb81260eea3e5c6a701590c8619083a48f63079c0f182cd03a90c1e183847f0f610c1e18387ca97d741bc26946118bfa18420c4c19d03122faa097c12f0d3d3b662fe827690db14cc4364ed78d76408a17bc6bb05ed10162028eae860317f41804ed38d1a1a0c3084ed18d1a19a2541c1d7205d29465418a509d9f09c40c14ecd87063dea764c12321d13b1e16981e694770a5451d4ec58d6a0b3c822903c860f17ec1834c399e320d5c61c4671813619c275fc2910bfa09e409090029d7b141428880449d773ed485a4e6ba3ca0802731cf171c26091c79a4e518d6e46ac82d4df98c4a449420c4dd19bf23c2c1268d64847b08f412a8a50847b08f4687823f19fd08f611e82571ba136fe6f58dbf048a340a42cd0b510b2080a71dc1c716ed38de34f849d1b9938be8b284d69bf714d466e4df7874e32b26e6c5d5083137066e08988897712c425d89369113121c4444dc9855a078a6e2c6b90c29370e24389ac855b15a415681d49a0b127422f456b9a0a15aa4afc28b050a257a6e0c8210422256a6d1c4831041365e2ad855d0d3d35fe43a82110fe12c6658c82f89a77141489c46078c0e3fea611cc23042e08543fa4d338a6a27462e885f290b7216c10989d0906f085441b4cdd99ce14742b08200939f337443847fd8ffa220a4e4c9cf114f229c23e89c89a6317f487c4d2d8d5e1852683c55b0ac240ba664d0b5219633220e9c1d30b2e40ba407c80f041a23e2664cfc703fd30a62418a008ffb1ff410988a498471fc443c82191105102e2058b8581de47325bbc2d503cd2da630a86af0be52d5e2e884188a4b38dc2928df70a4237d24e1c5e70bda14723fdc6bb0ff526067da8202909b21344c0821313852d1e10b821912d1168e2d18f3294e335942188d5e8383151c2fd8336800707ac2ab8a710006070259bc38f06fe3d4a598c5fd04f9269e4d389950416270a597c6b723b120ae4158209040e20da415c995042620aa591c49108b92c7622980de80ef018403b4b0d9a1608f46e6483d907a365c0c98df4907b067c0c48e3a82a7145c0a947798ef220f45864b198246080a41ec209040e20f2586c8310426266a584c093011a0dda57dd17903cd2bd634286950b812bce2bf81e08cbf197c8ae4ae38d7217ec30a4acb8d5e19a4346872c955f02441014a9d99920c5a08bc3c3022d241e35c8dec8e27477c87a46d98c0e3d8a365ce6b048234a22b5c6d91bf1140e2488e8887f7073c181c62f0581054e0e5879081d70b2410f90bd0e2603aa003c007073a398c1818e2f02a60fec34b8dc087f7054c1ce8397000e3b041c58ebf0dd21bf44838e5122460bfa181c1530716) (q (ReplayFast.packedGroup 6 0x3da31fc24d04a2384a31ec63f0c7a3e525a7c82f040e20ea365c2590d952ce63dd846c80ef00b403b430b8bf60c2a590c2591aa12b9e2e1822c86f712842b3837a856f0adc0ea423595ce093411a8d3495cf35141208eb082130424082802088d311a48554acf889246f254dc5bd14c7059405b44ab87d216fa085c01902163f442554a5194a236fa457c537115d2966153879e94971acc839446788ce124c24a8a4789660074659404b8096011c09c45dd81aa17748a44a43856204e2513cc9b1cd62eb2511c4531f41287e04485870dc128561bb83750ace129a422c44d1a65007600e884492a300744a8497f803a3d7a4bec01d234922ae00e8d968f8b007471b4701803a3732378c01d0de11b9600e91dc8d3f00748c8469b803a4682348c01d1429019e00e80668bab00742ea45cd803a1732344c01d1fad18d600e8d2e8c4700748d745c3803a4252067c01d019d13ae00e862289cf00743e244e5803a3fd2270c01d1f8512ce00e869e8273007409c44af84fe288c0d48d9488eb228c23a88a087fb0ff4257897f08fa25f2257c48317d90ff643e887f08ea22021e0c01d0b850e3600e88450665009686e838c803b1a24531801d00490d8e0c68eae804b0f041a98362803b00741fe802487970024859437d83ce078c0e782d486c70d7c50f41c58966238a09bc3310a990076256801d09c204dc1e5869109ca13ac25741378586138400e84ad0d361a4409b8689038a0d8c1e582d30bde245433381450ada15fc0ec837d040224b4477858709c7083c5c444e189c2007449544af915622b424189dc8797007427084e312560e3649784b312510df61e5892c86c700742718b67065324a42578924838b00742738922803b00741b184e109ce0e341be8381038a0ca400e838d06c6138427383ed07120df45af4329803a0d8c27084e707da2ce200ec4e309ce0ca400e8372871b0d8c27084e70dca2c841c686348dcb0d8c27084e707da2ce45a78165072a291a1b1c69b0d1216ec34d86890b820d8c27384e314b20dcc27086e50e022c82372c36309ce138c52c837307820d5c513436387020e241be869b0d1216ec1e08a4b14862a6c5738a1f06c6076c567436380520db41a586e90dca0d8a525c4e109ce05943808a4a96bf05945254a5994b2143c28c85170fb51c0638083ee8dcb1bd43724a598d12296259ccb3907260e1c5a74b3996be0df45b84a598a0e146428b8044803b141c27184e720220dd400e8a5916720e7c5214a5987320e6c52c4b6789c2138c5b2c939125612d44a34b4d8bf217dc34a87db220d142e18b83150012142a45cc59d09ce0b9445c4b31892e3412597c481090a22c22d4c5a904b234e2592c20d0426256a589cbad14f117fe2ff80ef08d91ece3eb84870f652c161ec84bf20352bce12c8d2a95db0de41dd4ad1979e430c6024ac59a52345c1218cfc9587055c0da87b983461ee255ec56b067e2e0255bc53520cd21160268844954b026c7db470582be1c148204a898cc617446ea903c87472eb41db91a886570284014832b074517fe2358a790bfe08b253dc2af05a9162e312866883e7162c0f94a499f9a41ba50cc6a30ade431250bc6950d0e183a4e1c4c509ea048486840e18076032c22580e092a3150c4a84307860e2cba457c30719b9212e1838dfa90270c1c4e147ed860e45ba3f5c3071d791fa618390b682a70c1c0a94713860e1c4a3f2c30723bd1f8e18391d28c530c1c3144045860e01123f0c30723b11f7e183919a8fbb0c1c8d847db860e41b23b2c3070ec91f661838ac48fa70c1c56147d1860e339a3e7c30715791f36183906a8f930c1c8234791860e1e423e2c307203d1f061838fe68f7f0c1c80747bd860e3ee23cac3070f291eee1838fba80430c1c010451d860e14723dbca171b51039607282d4825f1a3c2e0412d825a04ba3dac15b02ae2cc2130c50904c108f6161823c8f5f189467047ad828240720f8c20903e101a6034915283df17fc0f74191943206420a7c145029d1eae0a0919489ef0f9427b47a98bee414a3d3cfdf14f51e967ef8aec8f473f7c59246d19fbe2daa340cfdf16cd109e7ef8b0488133f7c56843e39fbe2a921e7cfdf14910f367ef8b6e85bb3f7c5a642db9fbe2d9214ecfdf16e50a6e18381e90312414213bc5431095098628890ae83df144420441ed8a8a415a0c5cfef1961058604986f881cf17ec892401b81ce058400d82da82c3039c0c584268037039c00d87c1031209843e8820f048236b2073c15b02b205847d187bf01ce1acc16286d10f81062e00f800f01b90476359908c81cf006c3e080e702b605640b08fa3058a1efa073c0e70f7a056c0ac81611f460f343df40e78f9e039c0c5829b053a0b6a073c18b0312055c07381ed03de3892073c3cf0f72136413b815b02ae062416e87c1040e0514812871f023a039c598426195e605820c5c1610316427c409418b8f8205840ac81e10afe15b41f1818902ae1f3c0a287d10f8a09843dc858907ae3684711818b03590f8e3e7816102b207842bf87c10ada06240ab81450fa21f142c4820f07ae42440d6429b82b605640b08fa30f7d05860b0829b03660f8c3e944278312055c0ac8d1b1a2a07ac68843e385960b6c353827f02b207842b682930f7a0f8c10f875f0f7e1c6479387690f9a431425c87c487c7) (ReplayFast.packedGroup 6 0x3c54344801b169a1834883858d0fd61f942de8ac701660ef488190552142453c0f081b5037a057c0f68101097a13a426b88ad118622dc45a86a505b21d6438381f318d218dc1b08481134902be38c807d00f61cec35b864300362d3430684e90afa076c0da815f1ca208c486f80af20660c8c25d85f309a602c40598fc107821162057c7190aee1cec13f8643036a39445518fcd00362d3403e807b21be057c118856d2142453c35b860d0bc2229c1de85b512fe334c3ed861902ea1ab405787cc914f2a6c1a247198c86079c39d86b70c86006c5a6860d0aee15f405b81251622367c1de83e919a6186438c869b235206d238cc6432142453c2b686b700362d3430685e10e311ab632086ad114d1c6681886411fad1ab688e8e008c87190c0eb8ff30e760774161827f052a16f488381b5077a16342c7915115fe055c72887e5209a12f470090448c871cec8be873b052a09fc5a686b70c1a190c35691070fd616343f290508d5b02dc1de8b11024a1adc16184e90ada367c25981b50c32394482688a71e2604fc7ed84bf1159190e35b8b4d0c1a02dc1de82c30d5a380439187190ed2190c88387eb0b1a1f9425e46438bc22c4409286b7058615b46cf84b3036a1864728904d0c863f5e2438fd6a0a3121c2408868a08f15fc637473b974e1cea637c6b10fd616ec2c68d2e974f1f9c14b40af895a009405784bc974331bc5d08383174d31be1ce838518dd12f686a84bc8e570acc0ef445988b2033c395504588f612044df499385aa45040f247b9a23a236239dc73b02ae1ee239dc6b7132641542dd89fb0b1a43f43f5860d0fca068c243873aa083033c3804e338d6e38ca4c9c9931fe602440ed8fe9052d12f625e89249327264c81a44bd897a24ba81ec19d1c2d264e4c985b507d207740928ad916222ade14b8fe9028e0b340478e65026f15dc2be87df0d6e12cc30685cd156e1f6c31990d1026d3f5e23d88c89c6738cc2dd46418d4a190416c49939fae1adc4c9503b83ba40d68508296932702dc82d85bd132607740d190a111b122b623d8487115940c624390d89b2b17ec69644eb83661ac434590fd0fd636542758812a05730e4782440f881e12ca80fc6b70fd540760af8231215a012a365c0d70d95378e6f18228a0371f7c8925015966a355c129914aa01f1f7c39650098fbe3b6432584b29ff70aac1154ff580de0dd27f3c04b03013f8e15586909faf0b9c14b4fd58d1e19b27e1cc49068e31027dfc15f02fe1c161188704966327645d690f1065d1f163f291bc8acf12cc3e285d51662159a589cb130db13eee353864320f6434a7dcd0f508924732258c4b111c53eae25f88e49ec30afc0828ae705753c4e45088a295eb3d8430649858d6e2bd418385350c1d12ee35b84ba92e70d7c6064885930a221423e898a89772bd47d58306865312ec19444af895e438234dc69b234e1472301c6030a990e464b98f13072233427d1c2e102713e8627080cf08b93ad61bf8cec8acf159c3194ae19d6a2b827cfc01102f93e56769919f0d113ad61c58eb4945b28b436c455382fe154c0be4f699cfe30241ab8e789b5b36b473f81a51811394672891289af343f40b14d2f90262bfa31fcd2f0c7e093c6bc4f5f8276203279dc60504f121fe440847b10fd3cd68648fc49e43181413e4efd8f7a0a5a6cec14705be36726c3c0db10bd35be160862b1add2af66e68d8680d701ac1dd4a69957a29a2779c5cd0baa11726f8c6b92031139617084b309ca37c2099c699026611c276cc7df0c19228623d88a0975f18c45d74ecf8a6a25fc2f94ec9820a04e406682c09b47368c3f84ebda1ea0cd275bcf21036904d62ea903a824b049409a80b4825f1a0c0974eb186be2f42735c01d06693996025817c80cf3954033810e9cb31c1431a465d8ca6197272ac0b3016204e2727c6050965392e17281ff0402011c6fd4e3d808e060a71bc683058136f66ef8dbd048a3402719c297167d38b635786229c53164c0f4818905ca1adc712c7df0965388e4428487131537ee38281828bff3fb42ff4df18c561472207c40f0c06147223ac475137e27046f5c47d10d111d623a848308f227126eac13f0fe935be317851c844f089c160863108253436172895120293256067903a8cbb19742594c8f9a1a35ba646cc8d192a0e0c6474dcd886e10e42198f689b8f25441994d579aae35845e2833f1acd355e6ab8357067a2eea6abcbb90696355a302c6050c0214726dfc1e90312166c2cb87e515fd36ee2b384b29b43440c3094d9788b641da669c6090c1612ca32dd1890ad70d7c1a38b9e88d315ac5c0835717a103f6328865b096503ee07e80fa809b0134234469d98620d54779468b8d161a742dd4c018f7627625ffce55180239645ff4c01867a0cfc60047d58faa334a6caca17220d35462a48ece81f703ec5db4d3da30a30c269ccc23099d34d635786689a6737c46998bd706ba37d2699c34f06a22f8a697c63f1a1134ae77e82591a79345e0648ae696432c8479a4d15833e06746244d118bea0e82682c7df09cd339e35a8b1899c319542e64cdd8b9a147265cc505030932c61349128993709446f54bed8e0a06125b9c1630c2614d43ef47b781920082365c6cb0f6d274629c844913a12dc640580db0fdd2dbe1a38cb896d709341288dba96cf18a42514b5f819a))) (q (q (ReplayFast.packedGroup 6 0x85c4e7460f8d5e183a748c2431db935fe6bf88829cbf36ac68c82411cbd2c8e59184609b7717bc8ae4cfd8be625de83285cc8ac7158c6dd451392ee0f744ba443d8a2610f2208c4112399144e248851296d72dac67e824f1a5139463f28a16958b2b146db4e4f94224572720ce2d052d38ce87f81de9c4f193c73a4e058c4637ea6fcc30705a937ce2f786129bdf1ea43e88c0090971aec2fe884a9bd70c1c1174dcd8ad215946694dcb860e1b326cfc28d10d12b16692888584b23aaa171c2e30bfa22aa365c60b11091a6e3658ac48b6716cc34d4d799f5a332a660ccc11e0e0cec7864cc1868e0d4c77f46798cf2420a65bc6b90c1930a61718e4e8c5b18b484d8cc0957b474476284d295131ea43f648b18b023002316c38311610dde865837706ea18b466945f59d7617d250ccabd1512085472048b1871632da456c1cb14310b6645682d91161231e61488c7119d30a623c8c28934f12cc55782ac8343269c0d04d4d9296153c4724ca987da0eec653cca323a22c0255ecabd123d32962b0915c98031abc8044b41921624f41638916965f24e449acdeb126929c65388e8c958f1f441014abd9c82081c47c4a899c82082c4764a719c4e063c6d7499f82f2267a50cc1790a3928367e78e891625044628b8110933f07d43f5418b975a152c0c549939326094c11d8d3693273ae41208d5292af0b2c31b48af9a4a36dc1208e6889d709a42e184ea8ea3381c76a82411ad91b3e3a886cf2241229e45388af1be60e2465248af87020e1465448a7994e37bc1cd8e04910b182445587e490970a448b1482b958622ba310cac31e2d170631085c08fd72b0c4254015802a30023f4c44515111f4e25c8a188f6744243f441538a0e054a1e3c6ab078d098628b82608f232b0c3e9475f95861e42382c5db1ff5190624884430a0e0de400c8509083118fe0af87048b831a346fc454d80d22d021e3c54f078d13ae2be8ac30fb61f242a644ab897a24e21f5c1d91fdd0fa612982551a9906f621781bc8747373453841bd886a2af2057c82b015d04de7488daf04b23472057c0af12d102fe31f9104815f2074106895680d30fac034857f015e17f405f84eb026e01f403d81bd02ae31ba0dec27d03461ecc3de4137837a01a603480af141a0b8c1d185b507d201f403d81dd02ca006c3de8e55026e452c88e890f0953121c4324137815e17f405f807b00fa077400d87bd04fa15f42bb8105026e1d7a1f4c0af0bfa1adc30685e100d2283405f8b1100ea09fc27583a3077a0fa42da86230c3209f48d484a902f241341b091830ada12ac818864113922cbc44244aba30640c47ed8e01139108fe12a823f1b9512a61d180af0bfa2c443da86b7095201a21d1c0690aee02bc2fe80bf0d6e13ac2e080b7209216447e6827d0746229a254c2e30fb625fc30641ed986e228c146896c80d302bc50680bf0d6e13ac25585bd1e2a41542dd858f0b1a07b409480f101da2c440348ac70f9907b62fe9063077a28343da827d235238ac00884a90c1a440c3f29051123a07b474244a9a19609fc4c98ad9057a0b0c30687c50fca135c2548787122a1fac4cf4c3785160a244404b479a2a2f540d58de884f309e481087bc958f433c00d42759e76055c13a40bf968e30dc05f86b7015e0b8c058807b02b601f43de80b302722b1c06885fd0d9a18324cfc99f12e930de05f80af02b628340f3830718de0b525d3c1e3060e07525a3c0bf0b792cbe872820705ad267e4db899f040e0d0a563c2a9156f0ac40f04a9b986e06746eb468b80220602183c1e3054e079a0bdcfc703c504de0bd87cc817f02bc17185770d6e04dc03d815b00fa1ef42be8605060e16d472a80bf096504de345815b0aee04dc5b9432582f23f1209bc137015e1adc134904b0aee15fc1718d9f0b86188c192872b15352a8e5a3891695371e7c319810b169104de05786b704d609a42bf815b05c6367c31182ab1fc6004c09b43078d6e15f40ad83070b82174c57f4a5589ae134c24a845c8e7701443e64325995a0c9400c8fd089d70c04057439587221cec1ca8cca833315fc27540af815e06644fcc1b3138b2d340b1489985160a0444c49a5929a130449c48c387063c3a45bc0d102711fae0128e008faf041472a47bb8d6e183a3afc6b70fbe13923acc57716e51cee1c88f04833302bc0cc8d788e3343f430a41998aee02bc0b18b730bf6055c0ca81988d5b04143e64643852a0b520f9c13d05961a9c83e41ed91ee081c47240af815e07b40f9864300362d3403e807b07d606d472890df06c11a2e1f48f2e83e707b41f580af0c8607740da815721fa1adc88387eb0c1a16343f281f28c8707b458883eb015e06d4728904d06c118de3538a550ebd162e337858b099d07b65d381ec8977228c23f89c486c321bc23f894085b311fc4f341ed8d6e0fac05781ed20aa16ec4fd81a311c907b681d86b703da446c3f583eb015e43f42dd8e330c1a16343e287e509ae3fa45848787165e2782102c47f13f107b60f6903483e721bc242893883db07647f983eb015e02dc0928ad91622367c1f48ab7040a1f5a057c73b015e15fc8be8c6e837b15fc88d8c6e82eb1eec23740af8c86006c39d84e90d6e2d34306871900f602bc2de910720aa1fac2c68ac70fca135c8b88673036a05d47289151209905d635b84ab0d16) (ReplayFast.packedGroup 6 0x19ae1aa8f528cb7417c0e3908681370d3404d81dd0cd61ee44a783430cb633843bc82df059a0bc417982911df60d0c3bc829105be2cd45618d3b20b605fc29581a3048635fc87a91a308fe028440f4ce18f72253c04d8b350cd606d41498295158634ec84181850a5609641e58d56929f1ee4335809b129e0b7c16682f105e60a4477d82df158634ec82d846907963af24a7ce8d129d317e19e8c209663317c636833d18a126c636c8b308f73433404d466b81362b0c2c085790cc241b41fb409b869a026c3dc90290cd6253e3bc83428cd7026c3dc90290cd6253a41cc9b1107119ae3dc809b0d6615e42c08ac3036a19ac8a58cd50c9618fc409466b973244a44bc8c2888833fbc220409b869a1ee4335902919c22b0c172905b1af102667db809901360cc2670c2e5158616042bc8dee8cd71ee433583f120523fbc0e3870b8e9e452a335c2e5158616042bc86b307e242d42ce809b02e21e443df8ce10cd6103c263870a9f53356c6ba8357177d327e7d48ea2888311048d48505193d253e1a1894f22951ee61fb834c83230b840c887b89bc702c486b445788ae11820fdd12b12fa07ec6f1429b853607f283dc1f70fb12f8683d8d2291af06ac0cf8be08207040c46b508d88822eb274ece9d19e202846395083a0b60b8416a507d8356067c5eb507b978602846485075a2ba41ce2b081de929f253c4cb50458292057c1189044a0db1ae476c504595b241125f4c14917d1186e7f7902f04020fc4091861aa0d73fbc65186709513006c54481b4a0cf05640b881f71a093a360da8293225136be6d78e8d034a302a184c1111a7614d4184899d07754196134912aa0b734ec3658e4e9e8f185c762d16d018a031c72a4a8982be08c42bc85811d8a2a225b2c1bf1f9e44a2194c32916c931de16288d694133d1c1a58c56900731dc504475f92221ee441f8217100511067f791a90ebe11040fe505782da06d2829c18505260602828c15f046118d60da82930c690aa609482a904f9412e6df81fea08b34ec31a503b9cea0b026d9ce031b663a7c0d28c10a06b36fc819c29b040140c66da8ea3034a304a55ac323156a0de21a6c34d20620d4c629c35f18a540c61a68f5906aa31d2810c26b04da0ad4096813890d721ac810410391c6234c08188dca0430954641818d1c8d21ae12a81a5031e2fea1b0c361090e11ec4354047975a05f44fd80470775402649782c912113fee1968a788b3f167c2594ff387ae2442258c4b111c93f1689783f08c070cb430149558b12161c4aa4f4d8c7e1fb2517ca2f007d3356295825516691cce3998cd485d316241744f118d3211ba1a6c35b069a0d6462c4d6584a609546b2459f8c7e167a411c3d307aa208a6ccc5411b310ad609c82b507293c263de827c9df708a44be822b116e0ec4832494991d2130446d44b5898212d44a445b382be3ed411884710d0a16ca775c5890359379e7b28cf5070a3e0211fc23f1bcd10fe069843e9dab22ac32f4e139c26386e115906512f9384e15f8f61025641947d64d098c1236ea11fc23f1c3608ec77546998d1a1a5434c840e96c73b541164b2192a2147240ccb211df6384c12b8d088eb70e141ce8f8487df01a41f785bc826b004c09a452b96c614ac7a6834b1ed90fbe3ad83ee87bf20645af83df12e93c1625e892a9e072b0c4e24c39873630e2780c5f91e0533561d5813899a30acc7e24ccb8ac63ff2035c06500d5265e4cb880496bf0f541e888209487332c521839b073a3c6a521ccd507323342461cb5f148522864508f010732230a450cf091e360e04788489982861fba25dc4bb090e228244bc899090e11ec14088969e033c141c38f0099973c24782839f1995069e0d387f09fb73c2c43b4fd18efe3f42611cc3d04b22ed2209c5d50825069e43c820d10e9066e0cd81a717b9224e5d784d290ef224c43b4135899e04d46114fd7a3ae4062087c013021d3f46262902c9dc714dc7714e738a723b8c3b14c079ce60d7c6034e9b87023a6a7e2c5690c65151e8d485469f5b22dc1164c4f86be313a7d1c04d0775333e03483ee93b33b4c82c4547999e0cbc4ec854704f53c0e2fd833490ff21fc4c1c48708fe260a37dc01100261bec00e410f8022043c0254ef7827a46324afc2551ded21de4af88769dc7113c18a4e9380b2301a6e9cfcf1f6a11ac2368549192d35ee243896c9a5734ac6e94395916e08ba1c8c39507223c0a20fcd7b1dc610cc20f43a38c16173474941bd837a0e8a79dcedd0482383a78bcc930482331a77dc25522ed2c865908de49d2718cc6694a5184d60aa409c48b18af222c211ec23d14a1319663289149cc3264c6f449f78b3a455a289c51307a227da22ecdc31149106e230841b08b9333630985fb23c234b44e84bf98c52129a122cd1b1d060914730420b91de082c49648a597f233344478207114922de06688b69af30a5c35c85fd0c19333610a8e9290ef21dc1408878991f37343f24c8d9f5a3bec6bc83811999257e146895e939b3234647838b073a3562463c8c713993c4e0bc8f329c7738ec0f14dbb915636ea787c56306e537162fe8dc4951f29fc28b8a8e9dff45542e98ed581a203347d1822a96d72dac6d58d1904b239da20dc495083521362b183788c5b18b44264893851a0a2414188929d8b15146004ebb885e10dc6914eb996e2)) (q (ReplayFast.packedGroup 6 0x249a401c0691392200c86c847d1289391679b835f188d33462e18cd1096537966f28d1c9c332e7407c89cc972f2e5c0038c2c8cd31a1c34786689bcf14ec76c45a38b4639125b4cb690c25337629c860b1b9a33726e4c951066936be1aa835317c52e860468dc8973b2e845ce45699a1a36ba096cde722be3b92037c3bb00de386409642b78c4e34d2036c06d025a15a415b4e3384d244cc8a44cb9862a32e40da4d8d914616948ad45a98b523bc471082411b1900860ab804f0041386625083789bdf026483542b185621faa6f2cd2506ae2ec26efcddf18560d3c60f4ddf86ba0d447614dd798f22f741218c24961b28bc72a834c846b08d47bd499393262c347304dd589323fd23adc75b07163d4a670c74f15b92f5e5eb835f1be92b8601a81e295bb2b8456e4c6380d2318c05b40e5a1f603922f2c5230bc9235e46b8ce09b9f06747034da38a4e148c2908e209ad730541a48e969aab35546c983491ad536767ce82431dd9364e7968c829ad737fc7bc82431d9535561a3835f0dfe30841218c6a9a9f385c7cd82431dcd34ae16f8ad91fd63992694c0691b392cee1838b3b174d318e86380b4973f1f3458846ff86be1bfa573c34706be318c0a88b9e93173f0c1af898986923caa451ce191b0a0904774414f829e2b9a41dc14f114604ec41d4975931225d42b7898a9a37073c0f048a3829e2b9c4514d0da0fa3c7a628c399070635aa5cecc5b18a20e2c5ce45ff94f217fa576cbb115da3062573c1431ba9086e10d8ae6942b28542524b2191562c8254dcd0d0405233646688649127224c16a49f589b2137426f89f48337066c54d4d0f841a234a408c57f1021340e81b82d499c340f463e481185a619841fd480d901a201c25f881099ab18fc0c24c9b9f5623a2012c0251256253425c8946814b06740d580a11955028e74e80a5014530460cf81ab17552fce2bc8d0497d72394241885c8bd717ac32586551e99064e7b88c7306963e2a001c193000508ce11982469753166c7894ac795862b1a44cc6831131034e20b80d28c071664301441181de104228ac515203d054e561815286f701bc1bd47b782b61eda033c0b300cd2e8e8898f94930b26142de41f3851607ca44cc68f1fc5089e1658fba81a7034c11346019b462072053c4830fe1029605380a5174504fe09f889887d31acc2638f6684971444300906284931f44100424787d2091c1248c9b1a05092612582491a1d0fa669583e91bbe095c68046998d0a1a624afc95f1cc6092c1278de497272524255495f9cc6257c6eb494f9726253a123c24d048e093c6aa4b93972634a41248e829727092c1288d1a929f39b473b82571a311fae45b82288ccb1fac490435986b20d6c62443fb806a19944a783fb0d7214dc6c98d3b0e6a0b8c0048297030a06d24a7c0350cca0fec4a78ab4966b2ec4576c259179d2ad61fb884710b5253e3bc82930a6e34ec75b873487f7253c33281d9006a14dc4ce858302221cd40ff8201001a04ac8a483fa8ccb2b0c01a85370af241b442383f70a5700d429b8315129e1994168852b08b61e7c5364a8997262e4412c8ba8948f2fac16a49b782ca41cc6c9498d852606d40fb90b0929f00d40b2891b806a14dc7198537158615e4807489f843244ea42dce9f06be3042023cfb50ce2011a41fc705217239623f5c4b912351f6641f885b13190fee1fd82d48faf413c01a40a39826028c65e47098432245236ac5331d45196e0b7907a8ca305bc3ec4635848639a2299cc1306963a52295d1b9006903f607e8d3a88bb227c24389b6853709b415584b28463353c12c8f2884370b84114419183920a6a04dcd6104823b0a01ac0350685012617087d6806b0d3404d809f03220b7c17387e7028e3b5c14a829103ba07645888ad91fd63fa44f28e65034634ec0248b3517fe14cc01a4191813606440ee812515b2086c118814917d2143469d90830c6a35e2118c21b0322026c118852b03b207744a7845c8a5714ac0da4533966a14cc2938dcf18b114ae14981dd15b207644a78d3b02220fb40c280930022004c116864305822ebc1fd868f15d908c60ec84411d1a117210dc09b0322077409281d90d5e198432882d1129e086c0a483e70efe1c2434480df166a14ac12c8d56843711740da82930c7e41940c283cb08d1064604d821b03b602cc058865b1a76044436a8231229606443f5801b114a12140d086cb1af11fae81787eb15fd1c2635c85fb145e13d476a860c8463044400d81b50526057c118914b1f5a416c3a78e7505751b5610d865b0222026c0ed83ed1fde28641f68fef016202cc0da82931d1a057c8a582310e9e3eb47d98ab505761a3c6f1465b8136086c059801b0b0215e432d86af1f063b6232dc5790b02086c0ed801b07da3fbc54489ad0902406c0d0421b81361b5410d814907ce41d405a8d3b009233548a5421b8daa196c10d845c8dab196c0ef856101362b64092801b0b021abc3ef86d502922fa405a808d03aa189c523914b19aa197c80c46d58136049422e85810ac237ba32dc09b036a0a4c544865b17d2411232dca8903be026c10d914b1d1a0a4c0da8ad91a7604441f681850126004c3a7822d057a1a3c654421b81362b6432d870a806b00d475786ed0e12086c0f586d517e5253e0488fef0a991ee62209128867b3d447c0833d1edd) (ReplayFast.packedGroup 6 0x1d940b0446d81221e420e0c46f038211b23dbc5b90f6d26ee0b28034869f2f141a78bb8937326e435586a713e126e64dc86a31375362e12c8f6c97932f241af8d8a9b570e9c89a4da98efe052c1fd4d6b8b1e3cca6b2c38b1ef90cb619691e08a87150c2074d639dc62bfc2d54d5987323a6a682c91f113e2012517ca2f221930f68879116912f225c25d4a2f863628ba2ffcf0904fa01f458844178bfe105a54bc44f152d031e06380dc983730f41218c1a99cf013c0dd47959fe632722e1c5c30f29337e59f8c00999f13043234ca98d0a09b410d46118d760a44308477da14a1df20d7c059027a1aac2a781af05dd162e357858a993b2454162890898d72b0c2be857720da3b8c1a646078c0e0a5a633cab90d2d30be6338c2e89ff149c00384fe98cf0d7c77746c38922328a27fcd810d861bac27f913698a30b2c46c4701909a00643804c25874e3302054c21901521eaa307cbdf0c1d2fb63e8914097bf1a1476842319aca08c25e8cd6318a2357c1c38d588ccf3b4c3334ba19bfa38541a58bde967304c47d14b2ba1de0fd2586c04f15eb41440da4aa585be07441e049a7a21a013c57a47b1821a2ebc13981388f2b40845b145659fda43ec85f413388d604cc2b284b28e3f475c54945bf98d22e741a483551e860e2c66f4565892641022abc5fb0e2a12ca279c4f309ea1af41f843ed999e0fb2177c215051e0bba258c3e50b7d0cce5348d2a815706b438f86df0e7a2cac055401f9dae01a4199803503a2051c16f82f3078204ac0988b0d01ba032c00f82df028e0f042dc83cb0e06024c04882df1742371c59c887f1aaa2c743b1433381be07440a382df08a21d8c1e08c6301ba007c04983cb08a23d1c18c88db0f2a14142588333068107460a386bb05f243ac01b82911a56155c16f8ad9162227947f5800b0012078c3d88b3b03a237340e08d548aaf01a401d80348387155c0e141d18aca07444d34a8383c62bec0e682d4949339bc4368daa887739bc6d58e711cee10ec43649c39eb63d3c1c38f56903f0e6476647f18d0e3f52389c2d319cd071647288e111d2101c0e240a780d21fc441089c3103e2b0c35b85150b76163438980a710391fc603489c3103e2b0c35e85bb0b1e1634389881d090a1fc24e1c0690d6e16ec2c6851521fa2b0c23b860d0fca20724dbc4c5080e270c27a868d1e4526c6259826d12f919c604c8670923715fc01a490391de201c106891490570d4c1aa8c66903339a460281a51b5119ce8358f9f06f1150e3018628894f32745ca81a5197d08fe11f834706be31aa09ac6ff026a2f8a11fcf790692320a047cbad1361013e11f8303009e08fc0478f4700d2246a047c04f047e3d1c14981d915b206d4541808e847f19cc1a68673016e19cc02780df1ff2114473a905901c200ec06e80c7094e009438190eb047e075c2a148039cea4162350c407004919ce0278f4703ce013c7a381b521d6013c06f85b9052634148948b3b1aa909c6259827117d9168e6ef8c251dba0d5c7604549897224da19bcd751f260964707404f809e0cdc05b442d885a1cd2118c2311bc10cde19b81b502ae152473a86af0f523d3469a4549836a0cdc16885490f520c9a2a4c33703ae06d40278069214e0a4c57f902f2252472c1e28a6c866f43ac2a481b5009e0cdc0348ff915fe168c65891cb078a20622d1c1b50a92013c7fc918315fe177482491cd04d2057c19b821d04fe01a4339905f205e1a843a781db0b46200c175871b0e1e272413189028ce706d4034809102e219cc0f08035022220aa339c1b502de09a44c681c712f90cde2a4804f20e206d42ee833705aa3fe457f905f1962472c1a68735062e141c22d8a4909a50cde1348147201a0cda2a4c23d009e42b40eb90eb0a8740ec16a40fd81fa19ca181c06914c600d20c2c537006903f62a19006809f03f40278069006a06142bc85370036403a0c2c069136e00d207ec04f03b206d40ee8ad915060a4c047c15700d200d429b81d903ba03f4009808f1fd22bfc458858302220b548a4830281fb42c40c2854901f92a0e57f902e92e709a45b1483f9d622e02027d0eb009d12660eb87b8866f0bcc41f4135869237fa027c135009e02c414980b30d7218342fb8b63036a0f9c8d48f44856335ac1a38972809f126409a80b3016206d403e807b05260ac4027854b00423a340678b85154a0cda158ce751a6a2bfc0f081b500d20ac465481c711871d3c4c542b185621fac2ff804b118529a63478a82893304d405980b1036a01a403e807b03ae0fb47f784990042033c5b24499826a075c03483ed1fde01ec05980b1036a055c1498e7515fe378c24c82d51d921f3402590b9021a0de42838fcb14d1126616886af20b22fb472c8499021d04d60f38135036a078c18382d523660c9c357898d0b8511f65e885a50b5104d609a847d1a0b078c04881c705aa1abc3d790f51bde153223ece8d1e8904d60f18d0508fa04d40e382d51e8a026465cc5fb0e5911f64c68009062d04d634d8e8d0526341456c81b5026a05240258cb8826b078c5888ad900d204d416884d7209a231c23e8d8c826b0b5458086af1cea413482c813517d9341629d81e3036a055c1498e6102e2072c0e381f71a0a0b52730d12914d12db62d28c7c939301a4438480380d22db223ec069100643cc86c84bf08fa))))) (q (q (q (ReplayFast.packedGroup 6 0x79a25bc2d1057d10b62f685e708d90b2e14482930595100e144829505950afe0488ac3057d0e8e4968709100d0b2e0dd8288832300640c842358ca21eca05fc0bf159208d2144c59b11b60a24216886701be135c4958925097a036c20142898b360a2446d81a30416241c1658be9235241dc03d83a3219607dc4338069041607a402c8bff16621b3c24584d5125a24bc492854f096e31f2216c28911b6082c0488dbf205e049482e83a30512082c0488fe916ed0e8e105809120ba40bc0eb8ed7193a2d1a165c59b11b6068c144820b0122052435c8dfd1b7e40bc0d487ed20ba072c08783a31aa21832144c8db138a082c5fb8ba5109210b43fb8903106a0a241658835027a15dc105857d1c5218642b686370bc22a3a5d2c7ed04162fdc02b89031586164c35b81a3174a0a5c0bc87db0b9a2a3a5d2cbf7171715dc5618b729207082c5fb85930b56422462890091a2a2f522cdc59b232e166c48188db138b201c10b892c9207236c10587e7155e40bc25789030bce17b44568296920712bc3f386af134d166e10585970b362b0c697420b9206082c477820911b5082e1058069100d240e1058ac312060a544e2420b925a082c4774b59859a097a105c20b0422201a105c90321d6082c46d490396b201a44814b7d8b22441a5acc91511de083c4964b398bde43d259bc7ed19f92bd62c99140951f15f42bb86b715863b62253c569151e0e142534ab18fda055c7124a8f9b9e31b2542cf4b1789298621a843717910e3e1c78f7f07023e3251fc7ed074528be0df840b00411f3e37e86f5000515ce2b986e88efb2edc1af8d528d5b02440e381fd0f9e01f456c42bf838e08040fe816f0d1e427435682be8573071c15c812b0ef9288e01f8e1c93cb32941fb48cd9f5e21723f6caf518791e566ed88cc885f10bc436470180361cb43d485f90fda2f7a335cc7f06be3e62320c795121d176e3158627152d10b602b80590fed062e6e9818a880b0e2c7ec435d8922271c380434f9f5245a47d4835d069d100e6c181ab17850fe603482292172386c06689e486ff34941af8bb086d702f41cf836b06fe475c7ba437f81c602f41cb836b073e010c8eb8f8a86d702f4071839f072e0fe41bf836b080646dc7ba4403808646dc7c543f99f26010c7bc437f872e038c12c8e0f008637fa1b5cd750086359a05ec0bd195506363208443063a002c0068a8e817b0634679839319ea02f41b5825919250dae0c68cf3072646dc67a418d81c6010c085cce906922e92071c66b07060e2c01f8ce5147e10b407191b71925038e12c80bda3ae33ea01fc66b07060dfc05e8f59007e28fc216852d01c63db40858d610062094c120824d1e4a3b0c78381d70ba6395c0c680b301620e545288b62831b174c50d86cd22920a642ed840482173b1451140e38cd60e0c21680bd01c609646b040e38cd60e0c1bf80bd1eb200fc7a340bd8cd60dfc51f911f017a3e4c216907708a209646ba40bd947e10b429680bd223e46dc83b8bc908863e5c88f8c8301f2093478e8fcb0a12035c88f8c8301c6027c05980b100b629844b98e4681c714241fc80d7223e2e2c01c825314c23cfc50d807f045a08bc032810b14a20b4427784d2817b28bc216852d147e038c5588fcb20ee142420e84431afa2f140c684631f9e0dac2e386e90e8244542018d37017a08b20c6cbc51f9614145428039223e06fc19a832f1a2600440c6807f19ce241c43f4ab1947e038c5e28a3f01c645321b5c02906d63aba071c03901c528fe335838706fe3e2c1c58cf516fa3d1c3358387071633d41c18f65147e440c7cd4a3f8cd60e1c6c18a2f84b210b6216866b070e385a216c66b070610b46fa475b8252048409888b704d633bc114442d8cd60dfc7078be30cd60e2c6558039085a038e2288a2f1d8a038a216c66b1a160e2c655911f0eb614142848e1f069237fc7a0907708862ac488f8e1f0072095c6f48b5d0da610b473580b3224d1b4e5c286d28eb70e2c7e58caa8cd719ac676839f1f0215b43ad91b70ada19ac676875b073e3e046b68e0723ae2cda335cc6d0cd628fc7be8b391ada2d647a34b399c0e440c59bc2591f0d28fe59b83bd147e41dc1bf8b3707263e0488f8f8708a235b412c8e06947f28fc1cb8eb4947f3594679481fa286345a349c15917d90bbe09e82ee85c30b84764438f871e207a2f5c1570bd50ad634982b4931b1acc6f144b18d7a12c241dc69519510dc634a8b38859f0b3c51f4097812e0dc20a7c83b09d2053a44cc693113106162be8184824b01a40924249830614440ab8505049205f2275c26d09d516ce4c681ba8a1b055c2d942e585ca419a184c50d061129c674681ba907b0b847b045db907a29c20fdd13103f50ad62ed82b49cc328bc7a34abda0522af2456c1591159396640990589c2b17bc82c4dfd829213147534de38c4a459a6f0c06903ce04940ef4ddf829201a401a8b0d0d723b8c27a4ca58b220fb2420c0691081314603481d91fde479a253cba5094e06746554b9981be00f2027c04f052d049609285611732160c0c2861297331604092856102b2403a563cc5111d11f060c28582824b076429a856102b2076c05b8125158e32943258655062a1f0406f84b3202a0eb45cc8be907d92b1e29a85610bde160a4f8c091158d0b7e0a382df03463fac56c8fe682c3) (q (ReplayFast.packedGroup 6 0x22642bb85b50b6e3252106c537063209641bf406b80d60834002406b83ba01ac0ed8fdf09ba0c8c0b2803512be059401a81dd07ee0fc48148fef105a1ae48cf432380d6076c26c8365187a0c8c0ee816507da00d47f782f513590c8e1b28c3d00d6137c1f38165006a06a446e406b800a01ac106c1dd1522095456f406b83b60d9420083ed1fde05942db85b509ba13640ee857d0aee15fc106832312822b0c20786990a8618a42a5806b121e452a035c06b00d2424c09081231436418423985670775083603484db09b2215c4d5820d0412272c12f898688030d941f284df09ba2a4c4994365800a07741f18255053d0a76592896d04122662002c005171e0d9452d81db15aa2aec14e8005171e0d9452d8af702ca2cf451b819d067e2a9c5a586e91b561dbc2ac8b6086cb0d94200841516c110060028b8f0cbe2cf48dc904f1792107455d859707122e0c2e78b7b2376094c3a28b170e620764200465f870a165a200c55915a9001655d800506cb2cf41aa8a36800b28dc014852d0cbe296c5c681a519320a745c684df09b613743b7874106962d2c0218b6120ee15541b28369083a0e1c0028b830802110c5bd465f946e197c1a48b4a8cbf28dc14e804316c20cac57b459781d22bda20ac29d171a010c1a38b4a882701d443b43b18d22104c1d883f10b2610522bdc4a50756285220ad193013a10522bac6bd0b7512ae0748342876f20ac1db8349068e31621dbcc4f1e91068600e8330816b068441b81e901690d764818ed8846700d40f34193975a068a0b7c57b0aea2312069c8f1016b05bc0698233016a01a40c481930b3a241c85a8fef02be0d74434828f076e27f410a81ae876f0244434828f0396049482e8069076e12b419486250d5e18fc72c43b785ce0b5c700821512210d762ce8fef077a0edc2fa8ca30c4a38b20c9c233016a064c034893a82df08cc05a806902de241c49d819390d21aac177871d0ed60f1c498416f816a0b9c551823300d2064c0b78215207e1c743b58869090e0a3c10a81af078e057c85a89f28467034c46f41939182121c4fe416f828a04f445f416d85160a0444a410598fe2db460940d391e202d417380d305860afc5a0810502de064c0b682328327024455781fd024a19a20b7c2e705860afc2168b40820b10b458640d3836a23c405a82e7031230f421680d315b2378416a81c7206e29740f140d3987a10b40dd8a110c1205bc034807d0f9a457484282e701a6075c8a540d380fa01ec0488fef040211040f08fcd21be0b548bf810501a605240598d39095609940c941338f0e03a2077c4770c4a25f205ac8f101de051c04890eb0d76400c17c80b50fce07740eb8af11f6a01a483b893b127a24942b78c6881df06244ca886901de121c4e040f3890e21a2077cff9136a1ae40a4809110d201a41f3847f1f8a26fc2fd871f01be22cc079813301de165c32f8afe81e702448d48441155e21640e386fb231d03be2fd904d23c203bc079835d0f9a273264acc290435324e1af8d8895e736f45798bc9191f09046174af384862bca636cff7126d1fb6134870486bb1fb41ae404f8fda013a3adc7ed0eb50fe63f683f88a871fb42a14c3d8fda339a600c7ed19bd155e3f685568f631fb43d849b18fda26c25ffc7ed1b91170e3f685c294a31fb452842718fda09c25f9c7ed19a12fb63f68cdc97bf1fb464747eb8fda1faa14dc7ed05352c863f68b20978b1fb45f9459f8fda167a5dbc7ed1c251cce3f6873291631fb44584ba58fda3422209c7ed08252dde3f68cca872b1fb41ca410f8fda043a37dc7ed0df521363f6884c96631fb47d048b78fda22da4e2c7ed1b9926e63f68c948ac71fb42b1497f8fda36ea4bec7ed1e1d25de3f6897686ef1fb41bb49518fda381222cc7ed08b113ae3f684ea8d971fb436549038fda3b3a207c7ed081d23163f68c008acf1fb42b3465d8fda1972455c7ed1de5019e3f68066910f1fb472a48498fda371a420c7ed1bf520d63f68cd28fef1fb473244678fda119a025c7ed00950e363f6838c803b1fb400e47ab8fda2542384c7ed12fd1bc63f6897c8d9f1fb4455469f8fda1bc2348c7ed0d3d1a263f686908bab1fb42ea45cd8fda1732273c7ed0d11033e3f680ce89c31fb427343c18fda0f02259c7ed09c111de3f684b282731fb409c420588ee12141024477918a11dc45f467786be35da24fd0d1080e127a328c9990807121c44343a3849e2f22189cd1f1a4a0d2c5d842eb827641e2055c1410432161c04480ab0f550b2e3e8902e85130c4c2a8426590820f1211ac00b003208d20c8c00b0321098e2938d988417071c0f040e9859603a443341078c4243d2074c403122a09941d180690806041c4dc820b051204f414382eb0e361c3c13180e8896f037c3be42639586071c82f8af10d1e057c0b78263043a0b0408287cd15b109961d184030512082c16182bf1939041e165840304160a241d184b701d33274034820b10ce24b448a8909027a0a2c0749159043e1c6c38b870f0e22098c132815f0cee041c57842cb859623fa1d1c4030ca20e8a272c5770afa164c56181c720ba1e8409581710a3a13942eb8d6e8ca3082c8cc8ac3169a1adc49786150fda082c8cc840304fe31943ca8ac3169a164c35b84b30c322fdc2b686510bc218dc48a465184162a3c5fb459ba2da) (ReplayFast.packedGroup 6 0x1cd4007800b062a113c56784db09b2039408d860900c205ec0a8894682371adc0028539062a1cd40078009089e2b3c26f84dd2072058c2fd87df17fe046c27b89328237136c26e84d913fe27d41b784a281cb044c08d8113000a14e418a85ef0bd21cd4007800b089e2b3c18d84db09b218243058ba500c203940a886d3140e27b450280250ade228a0a8d1cd0252127c314832d1429039626e84d913ce280c500856f170e0d7c51a4061800a14e418a85ef089e2b3c8e18e731d4e047c090846f00c2129487d80e50086230a08dc0050a720c542f785e90e6a003c2278acf2072046c287815123862b8c75386b91f8a047c3f1806082a3143c0a88b6706de0c2c4fa4151800a178433d84db09ba136450389ed140a27fc465856f0bf6089c30a86bb1395046e0028539062a17bc39a800f089e178433d84db09b21f7c30a86b90d76046c50389ed140a272c465856f044d046e26e84d9093e2502039c683093d01ae04b8b4880c3136c26e893e805f0e7c0744005805e01ac0308a3904ae0012030c02f00c201ac52b8073000a046c52685c702a2107422883ff149e1d0431c87850bca294a0a8cf7300e501ae035800502a20d7c543825915650546002806b141e0964509411b81c201ca089ca1d06be2cca039c07300ee044c537806b9cc201aa089c077000a096454c407786aa0d4c5184073805e103a035c005005e0f3c1f182590f4e090c7f28426805f01dc0028061079a01ac34083e3005e0b6c21883690eaa1ddc12a878d04860a7c2048a59084d01ae03b800500c20f341f1811300e601ac16e802f05b609643d38243088e0d92089c3e3005e0b6c12c80e10f4d00be01787a302261a0408d84510709046e1f1825901be1e9a089c39f085100be017847280ef00141b68077005e0e74215844307d201dc002836d073a044c08d81510a520d9c1dd415189b6124419189df074e111c19d8a74823700bc294839d06221ca43aa83690e4a1bf4556825504862c54583879f14b20a6455f8ad2822700141b683e900ee00bc294839d06221ca43aa836904b22ab4002836d07d201dc294839d06ce044c0748ae88227136c248892880ef044c106807707d20db4002840701c2046c52f8a8106d21d543bb82550f1a090c3be8a6514b229aa08dc00500ee0834089840701c205441f5804302350fae1f4836d00c2001426e84d90c720e7c1b487550eee09643c68a8d194610044c683ea880f06345ad835f1449044e106807707d20db4002811316a20ffc3a2875306d22d548db8150822708340218407082a044c8f0817a8237046c5a2417b89ba13644a04113808605ec0894415953a2de420a8a2882f7436c34289b6822701844c683e906da01cc002811302f5046e1a38b7e822713741f283e70226210c42a856f10a5044e33f8113023619d426e843513d627744f48639098a1b845ba8aad225a360221ac9450ade250a203c4db09ba24fc02191e08803278c20389ea87d70fac4f0420d800a2a641b683e900ee2c7c106840116520e7c59680730d8601840f1440187fe1d2c3a186f30e9a360426e84d90912016450e4077800a01dc1b643eb89b6137426c89e7080e27b203bc4df0d8a1dbc3b987370de61b6c1c585550a5219fc089811b0cea0fac03b8d810dc215c21f5cab306be284a1f4c005083a0fa41f58435237e3dcc59643eb883a0db400283eb086a10048db84c3163e1d5c28b8ac114fd130e26f85291175100621a843909be29bc0c68a5f239e29dc8e085730a010fae1f58435080111ce1ce842a87d710748db843907d5110e0748aee882b0d2c5a143eb953a29f21f4c43100090db60308a3500c20d7c5c34369873e130a191c4df09b613744ea89d7080e274a106c0e915c901ae1e787a30a5e10d41b34061800a01ac1068323082a01842af80431f82002c6568789001e413c1b4853709ba110c1b6847307ca1314885876307d20fac416447389ba136442880a114420d1c51844438abe01a4807910a86d310545058043148a0d2c52940618646001403591b900c228e412bc259147901861918005237201840a8ca7704b22a82030c323000a08348278fc101d20e2403081511452110c515406181d20e248dc904f083a018412b844315020964556425794fa0964554406180c2137c26d83ff0e961d1437987310ab20da427e825714be0674555425784ae096454a81d91519105629b8319070b1e9c12c83e286cf0e141b3872f11510c8e191861286db1a6486d4323864608340358005030a00d4074857706da10542da85b708e6103e2078a4088e72b0c2d084731666148c54c802d033e123437486eb0e821b1c1ff8b290baa147429e855088e703a41cd835316fd10561e7868107361e8a1b6c36d0f460d4c368440f86a6294a1b6c323030a00d42bb85b706d90eee1a98b5a86db136c26e84d906da0eec87a89fe87772b0c836436d89be0db48b984c512610db626e84d921ea2502191c20d00d6001421a87a314820eec309803515862ccc20781d915322b34016836d0dd21dbc2ac8b1f04b2090c537832315f9103e0028435161e095454c440188462ca21ddc005086a4712106c20d00090d962818426841b2b0c1068a90864716dc2da81850abe032440f84eb192a0e9c060420d8f4a083412c8a6704aa2b7c127824315b62b5c0c280350192))) (q (q (ReplayFast.packedGroup 6 0x3a41c48d43176a02b46a280430696350204bcda11a7e351c0568d45012e2ed468c80e90702350c6d5833f1a81025e6a38da11a7e352c1cc8096815b0d6c5da40a586a6352204bc0e91a31021e0b78c6e810719f4133406f8c12095c2f385ed0fa1012e095806e802302940d18011030e1aec02380870c7e025c16982cd205a128425782f100961fdc19983cd0022061c0d180470756021c042809705a61aec31f82cd205a34ec07484a1093a125c3828fb5095e0bc4025824903ae478434f80a91d4e020c5cb824117ca2f645d08be30b4a11944a140978022021c2cc81a3030e3ed435d808520520be4811812307ee0ee2043c085030e068c008817f0bea1aec043902920460fda043c6bb030e00440d1817f1fde12bc0e585f5211216740c183cb192e38f47da8047010a0bc40eb873300960b7c054806f087e3ae4304845a810b068c0ab80110d76061c2c885bb0afa15dc3ef80a5008e3ed40428087012e0d8a052c2910351021e00885910d7616ec2bb81a302ae15f43ef8477030e011c2a58085093a47848b98360810706740d580a5101a385a008c0830d76061c0438515034616ec2de905502fe06042c6836f1d7e00445d3408981120cec611408997a628cc5d54087810e0222054cc111509021e05481a32352021c14886bb030e3b5c0a387e71a560b340fd80e9015a407408783ed1bfa41dc686830f01a607a40bf898f1e8902b64208a6902f902a60d180870522061c1e5817d0112051c0488aa48113021c05486bb01120fd417890ee810f1aec58182fb010e0362044d02905f2051c1fa40838106022435d80ad16060bec06ccfa7033502b601a8165016e02a627c8fa71c05020e04481870afa15dc8408593034627ec1488082811303a40c386bb07da052c81490030112005c06081a30fee154c0be8fbf055e0dec253810f033e126c4534089830e0fb481483f1233a077469d82de810f2c0c17d83f4810b19cc02340838bfa1eec561812f130a38a42e9824a81033e3431d8f8e80f3193432b8476805700ac2438866805724ac0158069100e45cc49183c910ce015409d80e919d61b7439c8707011201e44978081122a005c3fd88ef11fe0c840f8892711b60a54571408190ce03a435380ad04fe0a9203cc867090a11fc49280e7124d00ae4958867125a03ac0158079100e24b448a86ab051e04f407487ad035e287c477815f216a248a03cc0eb122a1aac43382ef0e3a1dac1e38907124500ae495886700560bac35c90191526475c255402b91b624b449588070056219c35c848508fe249459c89268057219c02a83e101d6245409e87c30f8e03a4497808104fe3bdc3e580a90e36046404180850dc603fc01580d90d921b5c03c4081925e219c02a83e101d6245435c80e9010e23bc1f588ff050e1f2c242847f010224944938621233d0fae6d282eb88fe249a043c86700aa0f8407589150d5603a404380ad054b0a1c6e288fe81d7052c075892f0efe24942428866850701645d840eba0520b0c80b88db059a24243b1861d095a0a9432285e10bc6184449288ff098a0a0c49480eb1526249a152d01711b613e41de82cd1212187436086a301d21e743c9879b0dbe1c443b5854f1ffe16c447785850b0e248c1528ded10ce0bac40343e99d1e1d1c743429d853a2d3c41043e3824a40ba1e7c3cf084a10dc62a43cf977210845e0405b8142016a1e6c5f502f90eee12481a286df030435b85bb0b1a43f428a836f158618343f29077076d0e8e75d84331a390e3e45a80e8870b1adc1f7436f8d6e0dbc65980c10b750dbe034912686db0db41aa835319010db67b5835f18b50da66d78bd686cf1a342fd8bfe821715ac085436586be2e721b1c4770c52213214dc21b05361a2219dc24d07450ce61c789c286470e744364311948603a4524430b8bda179c3e88e2c8603227c8b542dd858608bc0ad8911042e0854402422f84161de20adcc7711b1044e2f680d50226056c2e98627064e27c41178019211e07820adc6af02260354336815b016e447c1a6415b82b6047c09088870601044e0ad8121023e0354089415b81aa01a42e9815b06220c2c32a864b024a0b745db875b04da2c8419181138672044c05b4339910e3782191c26902b6034439d8ad8861703542e9830b072a3bfc1358ab702710c2e185830101620d32188c9f1012225ca185d103060303546f042dd82b61d9404985c284471acc8ba40fd8032088c0ea40d58ba62d7433186590cc2193c0ad8e150bda0c0431187c90eca1f4418580d51f9e463c16882d3117a08bc00680cd063a107c0f182dd110e406406988c708ea083c19c40d581aa1e7c20b80fd08310c2e2e982a70dce0064349430185a22b2216ec2d10ba6458216dc63f03010a7e56187c8831307a40c487d0800b001424742578cb2193c23b420d906a06ea0edcd1d1a420e0c69341c1a0862a6a0bdcf150c45054614a81ba8237070419840c18182044e0b2834c818305945478b8b0b6a20d432581dd0182044c0d1811b158e452a08dc11303462a3c5c585350d6e182436781dd0e122b0c28e80c120520fb4301887e82272a3c5c585350d6e1824367870915861474072c54b076d0306180816503b606d43dc83b680ef00a41b1400580ee0012039c9b70d0a01ca030cdd5018213bc276801d1091001608980050a72) (ReplayFast.packedGroup 6 0x1304178c67917110bbe25f8a9e85d71a947aa42df879602443db42bb896a152449e42498686142c15842278d8202e4581421b9d4218320fec21b1e8906a641d8f4483030d9c3064061874e01841f6417b909a1e1a0b1c3f51f4e216a06cc46b1f9e02865388296812300ec0118342806f20544b1821912c9008e04880230076003c00680a102c600dc48d81850b6a15dc2db860502f6036423b8f3503021e8206cc023012202840b1803702f6068c0da85b5001e15dc0c286050b6e11dc30c803b123615b403480d9034e18342f088d9044e343c412417b8122008c01d82930352011c0b1403782c6024400480370a2a011c829403782f600dc0f380d9004637e471d86d9006e079c0f1800b055a058c01d80090d6e2ffc1db417b806e078c0f381630046002c35882d115ea05ea0b1c0d9012200ec01b80350466058c01185fd006e38ec048800f00de1cb20d4cbad076d058e04880230016003c01b80d9007600d400681a902c6028406f81d1076e3f3c0b58447026507460df83b682c7058c2fe85fe835337ac28b8ba682c70a4c3bc40d981220a44011409181b2008c425809081b302440dd802303522eb40df90891cf9024604880a180760d32048c09101be008c2fe803703ce00ec0508133163a111c87b8d31148d0286048803703c600ec89183b68123008c6e280230bfa058c048812507ed02460dd809107ea3fbc3bc4091804617f40dd803b006e2c447858d2d0c2621140c583b680470244011803b036a028401a8047035d028601181b50122028435c9017007600dc00781e703c6037c0d781711c7603647138b0a835f44a41db40a1804602840da87b9035300ec1db40a1804600ec050812d94e20eda050c023001216cc0da8091007600dc0e3817103ea037c31080a1006a08cc29d82bb0c850286007800b169a441c2be85ab0d6e0fb487a83630ce102460dd8023806e0034048802305f606a409681e7059a08a406f86bb227a4004090885d035e1ffc4c180a1089a47320d7c85d050a2352096c0090122008c0d482fb05ee44f487181d90246092478181fd1afe121c6e04023812200ec0d7803501be03a42bb86bf0b42061401b8023001e002c00480471db205f422987e50bd214f46b587e11bee04b407388a6835f00dc0f3809101be0bcc0f181d10076003c0058009076e0d341b38cb30c1a11dc2dd8bdf089a0ab41f8832d0131024614b88770076024401b81ae81230a5c781803b01223ed41db409181221de401d82df08820eda16fc0910ef200ec01a8195038e07640ad914a81230b7c14b8877007602447da8cc08123024401d800910b2330216fc29710ee00ec01b81af0076330445280df006e02dc0048487135a1bdc0a485050a1e1dfc2c142d382d60eda15dc1cb05c90abe0e782ba854b2bfc2ca85990fc90a6e28285110bf22da2143c5930b1e164434590ca85070a6c53641178d7a31ac278409d8b26164404e40d9938a204a063c875074a21ea05cc0c7077a051c05c809309f20992063c287054a0a0c87580c7055e2392063c2910d76051c76b82cd05a60a0c3f38069018e241c08b82df0b4a0bac2d48d3b01b20e347a242eb8d761824739828906d90b7e34d8e730685045e8758907018e0a4435d81471dae0b3416982df05060a9408b8011115d045e46d848511ba237c08b8dfd11c50b7e15287e71dae0b3435d814705220b4c875890511d2244c10f801100b23012169c3f901221faa157c0110a9e016460a4283854a43ac1488ed7059a031c157801100b20a0c5e78b35048230645648c04855f01a4473428380220a0a063d0eb0522051c0e88aa5018e007c04887f703450a960348871050e1f9c8758ed705860b3442e8873005600442b78e350ef61da43e9856f0d46051c3248869054a22746fe889a854b191c2568ea710dd0a2636787c0850f0a4487584e9090e2174240886900223b5c166886106c2218c10f840b04522062133c399182d098e1208bb084af03a473f424b967e3cca0fdc0df1166025a0f8c47d0d3507ae4e680e8835f078c0748ddd13b6448c66040a1835e335c0508cc3048632820d7cc1b17a5066e5b888b30432273a01fc189040100ce01f8d88804f00cc0188026832f1f3c3744073898a01ca0c0cbf30c621a220b7c6af0f5d057e464847b11a1055e5b78cbe82370ebc08d413b85b6068a08cc0e31f31043e0cb8c851c423e747568e5d1c9200a402081eb04c503fe1298255179103b6134849881d703b45cf40d983ba2b6203fc03900fe059457d408787b60f0c40440859f260d7c63c40478d6e164c82a80d315861adc82a8759008e1adc82a8ac30d962a3a023c5930b561adc82a8ac30a0a143c2fc86e51db22dcc042804701b20fb42778fd109ca071c14b81790f41011e2c985ab00d22b0c04387fb002e479c14a84d3216a125c02340858d6e01a4561850f0a0a41545b985930b5603ac3fd801723ce0a546289093216a04842a5850d0562021443f40eb8d6e41540348ac30a1e141476c8b730b2616ac06c83ed09e6048c3108325052d036628880d881cf067c293828881b342d47f7899f02e20a5a069c577015b2b0c04385ab0d6e15f41ae40a594f23f3c2338e89162622e451640978c26029469f91d7012e322c6a38d011a3235240cf80ad1a7e0e6c21740ad812e322c68c8d491a8e)) (q (ReplayFast.packedGroup 6 0xd3201ac1d9219d003e0078035237a003c3058ba4801f003c1fd805b852a00f2007c00f007a049418183ed01263fbc02d8035237a2b3c0da85eb16ca0c2202dcb0d0079003e0c2803d001e26ec01a8de1209e40a40ef81b507f617ac87f400f807a00d439a800f00b6377c01a803d036a1cd400481d907e220447f78d3b20a5016e01a904f09f2298c1fd8811014500f6088805b007a01ac1bd8da900d60dec01e805b0d662e92035c05b0d7200f40c2803500d61f04144899d06321cd45d2855d05c617ec0048bff001a07f2035c7d7007b016c01e876300d616d42bf803d00b6052c84982cd0aee2a3c05684c5147d00f608b805b0d7a0444561827f030a15dc0ec803d0b6a0a8c047908d052e1864346803d0b6a07642bb857f05861af42b682d51fe218ac190802b029e32dc2ed83b6829f2b0c83685e10f2a053c19c86650562081c10986371065053e1d586d5034e236410981f2811f045c0ec87a11586061401e85b500b61af42bb82a322e615fc14b80ad1af21b2c16a8d6b0556023a08bc11700b615fc01e83e52352053c563898a829f00f4088805b07ca045c023857f2352053c4cb82b10412084c476414f822e016c01e83e52352262a08bc03d034615fc563805b1af2452c384802b152e0eac722406b822e016e088805b00d600d44dd81851586413c39a80091aa2053c1fd815f03be1cb487f415f90220bcc144414f8bd6028e69d86ca80b701ac08883f7029e0a940358bf50222216c07489bb006a0eac7718e0d1f1638fc6788c730146149c02d84871041053e03582a50a5601ac1528111006a1f0429b81650e6a0c641fd855b0ac200340ef82f3050501ae01e85b7022227942bb8185158601ac0b28735001a0ba414b8c2905ea053c0238b1310fd053e088818500d600f44f285b7158615dc1748297185218640a783150afe09fc2b681a304de3ee40df8a8f0bc2011c25d89570562057c243829c85d301ac1748291008e154a174c1a3063d01ae088803d0b6e0fb44f28577030a2b0c18f81a315621a34197829701820cfc19c83411fe218a417481790a9601aa1a0c57f09a50cfe2bf8025022200f44f281850b6e15dc18f81a315622b0c0728628865f0cbc18f433991ae40c2197c011068507ce41281f3102d0c7e42e848711c90ba60888ac3007a06144f285770b6e0a8c24984970afe291a152c2650222211c1de8f2e8223061403480350e6a003c18f89bb022202dc827806907da0a9476d88b123d104460c28069006a1cd40078009209e0c7c4dd80b9024a09fc2b68441175a3c048928111077a077c16181a311ce2174243896d05d2256a192cb1123990c7e0a48ea7017201a401a8ee31af10be617c80690a250c0609f8f5e85b72f7463c82591bae3ec45df41ef83de016402b87f883df207402a887c807b00f42de857d0aee04bc0f78e29175907be0d18f030b7a15f42bb857f025e2b0c2d086b71e5e1f843d584e7109207bc3cb80170c0d00f616d85bd0afa15dc0978e2900790b6e06085bc807b0b6c2de857d060200f401583ab0682358c2de403d812200f216dc5bd0afa068c5d6812f0d6e0b6c00483018e6a0d1217ac68311321cac34442a38fbe11da12dcc4506be3cc208ac6bb022908e675d83a31d1506b60d68c5f185506b619f83571d9503ee7d380fa82073a646ac83e8802f2334473801702062e4c26b8d7306b62f0a081cb9300d20dbc26b8be10c01005e015902909f20ef43b184ad0296239c8458017035a0b3408141ad8ec613141dd40a5814a0a5a0b0c5f70bbd051e6828301101d040601190a881f7216c19c80e8818f01a450c408b81f634f2002c005044e0bd40a381dd18c500161de8069024a110418f80c7110625bc4ae813d02c20f9c0a4854712f6258404583a50e7e00140808ae3034105860348bcd018f0494220831f0ada031c0b081ad1af505862b6831f024a110406383bd027a096c243816105862e2411c895507ce256a12dc56d063e049422080c700d2370c0d6c06907ce2b8c35c832f1746139c3258d3a82c30c7c17a80c7027a0ef40b083e712aa151c43b81ac82c30ef40638487027a256c2c48c370359031e1de806910ea229443c858923161e043ae873d018e0f9c0158881075605148f5411180d2044469d853723d21cd40b08e08849f01a448f42398b12138a05ec0bd19f1087e5798325049e08e20c7c4bd134a3c1208ac7df0c29020e17d8291029643a44e7827f20520b3416186c1233a3f241de822716e2020c43480f91f5e085c49e856f0fae305a041c43901b6218c430887310ba333c10f856f0d46085c3cc87930f361c3438787110ed6096c15185ad0b5e063c08a80828787361c47843ab87860ee464d88e909720eac47143c38772252446f43ab90ba122c23f83aa87730ee41ddc85d090a237a1dcc3b911ca17bc42e847f152623821dcc48710b90eae470807311c50e6e0c383ba871b2f2c0d5819f17c90e06060836f0b790dee2bf87d681570f0c05542cb95860b2a1b3c0b922790abe31782ae82df17bc0b7409d80d202721b1c6af0aad0d7601c8ae6869703a44b341c5838a2e4a109c2131a1d0ba610782e882b305645f643338b022f12128c15917bd08e611c825119fd0c965e48c2f046e2bca190cac303fe3fbc0bc87db07e10c3e51381a285f32d7c1ef42f78ade) (ReplayFast.packedGroup 6 0x32e065893881fb01841db40b99826099c6054005817201f40ee800f037612bc05880b3078200b40029014817302e4007802d1622045c07e810110ee3f6c1a187b5024a031c1f18d0717523942092c125144d040600a8d2881fb045c092800f005a3304187800f005a001466040b9801e01a405c81b301fa184c14d83331c9d03f60078b3e8173003c89e81250ada00541de806907da3fbc06f91830172025c04e81fb0786031c77540b9802a07b42408110814b00541f640759622079c6fc807481472c440f189f11e4203f46f5408d80f602347f48a8280ef3c6473885a51e3500b60169103159e2c448e6801506c100b601680b9002a2c3457f8e75052e39042fe8077034609bc1b08fcf1c5e028c19c4077802a0fb401680b9161a0a5c43f8a79074e3f3c07a846300d2239c2fe8e7515fe390400780771c5e0714074866b0b4a0462051c6a1031d01de016827f0172005458683bd10fe32e42fd846300d2239c73a8aff001e0fb405180a508d63b6c0c68076814b04a41f683a720d2388c26988db004a15bc33540a38bf6118c8e68e2f00ef0714335834b11ce15bc4ba82d712e101b61c690e6805b06ec00a913d0056184c8eb8acf063646f42f484af10fe0eac7e786d310ee3acc04b82411bb100560168015037500b60168015044e0f9c03683b70a8e21da036c0150d723f5c309402d802a00b411380690146239c03b806d114a083c23f8ae312b1028e00a83e7014a0d7c1a480a31e19029661d8347186a028e8d4819480ef21e423f8ae312d501b6603801580ee2c3400a814907ce028c6f891d700da0eda051c077161a00b400a814907ce01a435c86091d4e029423b80a3088a463c8f040a3a20225dc13b80a3166d029658680690d72052475386090e2a0c942228493200a2cda03bc1491d4e01dc35c822715263f7422280a480ef0524753822700ee475c6bc4077876e00540a483e700db2b640d04063973a0d7c0718d70805b2fa400ac01500c601dc11391031af1005603b807d00f6089c5618063020239840588149002a00b403686b9152622ac598841a80db0054016807700c63d8c0588149044e01b2067c8ad155d01b6094800f0d7218242f485f1106a29ec15a829703c209f4456806c805b05241f38aff1d4e11148c783b6802b01ec03183e7019e145c00a8377005900560348015044e01dc05a80b102921e3c54989b8819f0f9c7e68127005b01a400a822700ee02d40748063001e02c40a4802d019e2d5c24a8ea6805b05741e7802d01c5049e11380771af2018a080cefd110d005600a82b0810b15bc178401587ce01f403d80150d7202141a18fcb1f720ed2042c3e70491018e1f386b915c640e430984e700c500b60d5802c80ef01dc0da408181d231a415d80e3067a0e0c504407787ce06ec8d48b0d00c7440c1db4041800206146d9831b0c26018c02081b480c7018c007831b1cea34d47b9845104b6388c31e808080c746dc8e1404180823dcc22891c30896018a020c01f001e0c6c586859a800306146d9800100760c6c00f91b701c2470c02080639ba621fa020c2931cea1c0c0b08fb105b60d7c7078e911f2500066d98001030900a642d85bd005100b62d288e68003000418d8e431b3600ec12187031c61007e18d86128003010407080011c16171c21191b91c22007c18d8da30a82216c58d8551236e1dc47068767024d000600f8041063646e46d1803b10b600042d2870304863b7a000c5410aa2039c3b68001005a1bd428d82430e06394c0eb8cc480830c6c04240298b4a06d4473401f8636012c18d801f03ae383c7c98f9110b633cc6c086ef0ece03847c484230b8e090c0938edd1f161144080401f90b6383c0f18e5b151606d47c985310c2631d4020802900ee05a437480630dea3df40b391c704ba007c027418598a63d620b2c1e914e1057e3c3802a829f01a4446413996ee324209bd111170a08a2097c12f18721f52097cc8d072204dc781812e826f290c646855f07222c24612854c825f30cc78383f1074e38e208bc00f037504466cf887d051625a2085ca611eba10e46ad40fb801e079a07bc0f710ca0a0443040f785160a1447e40f381be022a06cc7dd09c1034e24082048197036c43740c58bce062427040c181220f02056cbb90482307a051ca4b0c3d020e7e3806b87e603ea029c05301e624e2029c053010600aa029c2fb052a037c8ce893b00a6213c40e806b0145014e14a80df10d2014c46f40a3801e349c2b7802a80a701ac0298bb0813b037c4e7809680d7004405a405b8d1e0ecc7e988488097003c309403d958a0d4c09b400f801e0614034803d06320244025805b029a03741e0809d0b560fb41d783b68097003c0c28577007a02448b986bd06322b0c1e580dd018a032c7888331076d00f60078185007a012c097806b0e6a06d400491ad0d6e0a4c66a406b869a012e051804b025a00f2025c06b001e01a45618a8f0d9614f401e829505262d3406080a30b6a16dc2bb857f0b423f0477189d114e2321c004800b001a03648aa80f701a645cc025814d027215ec01286d5015a456a069c00f151e00f41498fc1001a455456180a3001629c4771802b00d61b2c29e80c10b4232b41588c87021602b48ad83890ea102b607381348147011c007408f82e242d2035c00f00d616d4069406ba09e)))) (q (q (ReplayFast.packedGroup 6 0x1a46f081e31c76023416a82ad194600fc0dd81b50c1600847f8403f803600140f18367009a37846fc808d1c760ab488d8069007e0a5c41a85ff07522baa01fc005009a0d9c6f08df91c762c44016801500d212bc20988e7148601dc5c980c7083a2922012c01d003601341b380250a2200fc0388ca3009217cc028806700ea21dc20e8005005a12bc1884075809a006c1b3800500e9019e2888ca300e2001400d911b06ce182c14b80a30a8a05e47f881d480a3144400e846d03aa18c40dd81b50a8a20d2024cc3d004a00b4072800506ce009401f8071194601240278511003a006c88d80a28093144400d8367000a00b403480490aca21dc521805113e212bc50c843a80a300141b3804d1c7605f41e5821e8093007400d8b1106ce01a413a827b05be05e40ea82a71432253a01fc01b000a078a012c01d000a006c88d8ad9009a0d9c28e80250ba22fe46518d0303c9009600e80050036446c28e8ad9009a0d9c0168025081a328c0f282d51ade3f8416f845e804b006c0268367000a00b403480df1bc237e410f8b0d037a02d434d40218752167a00ec01b009a0d9c002837c803701341b38015016202cc00d82d503ae012428385170a3218bc01f82e10f9a00740458025004201440338877018e39c2033c1bb00a30084026836700360b540eb80b10166012428b8507007e146431782e10f9a007416180c10102013c3058562804301341b3801b05aa075c05880b30092146431782e100f601f401687bd110e0aa401083b6803b0d9c02682d5002a134c449810d0f622d8c00e80508093006c0eb8367009a0b5405880b3018200b400a804909a6135c449810d1e4e221c049826116c5012600d81d706ce013416a82c3016202cc060808b1ffa019c0408ac30091020613f804d06ce00140168015077a013c14b81b5068603a40d78bd10c420282024c04d06ce006c16a81d7011602c405980c100f601f4002802d0f7a294444380491e120424010817702e62c4c22c80810139022e0868f27175e221c049856480cf3ff405880b3018200140168067000a00b40748bd10b8a0934450401b8036022c00a804d014a134c1b380250e9e033c19c8ac6819f00b415f812c814b0d9c026874f016602c4052810d23a2221c1358efe811700b48a5401b811602c405980c10036091a052c367009a1d3c0868a7323a2221c13981b1032a2b1a00dc01b00f601f40268367000a00b400a8b0d009e1ef444380a518ca1d3c08684d31ffa040c06386ad0571029603e801b00f60d9c02787bd110e09fc05880b301820134002802d002a0ef43be80a1014a12b4012845f021a1e7c21f838f0489029605880b3018201f400d807b06ce013c3de8887161a09fc00a804d000a00b4052824f005624842b78a551e71029600a804d000a0ef40348e010056252c4a688e50ade085474040a1831e0292045c0b1016603040268367000a028406780d703c2073c4e2874f17de022c42e40d7809a145c0588367016600b406b829316c60abc38540d7814206e2067c517016202cc0608005019d028628b80b10166030400280a1019f346c1ca823c8143145c287807b00fa02cc058800503c2346c4e281cb072a06ec13c817e813b00140168067820600aa026c06706ce00b404e83b7009a0282052c0cb1c0222ca026c067009a00b404e83b70c12044c1498ac3175a024c13e409d809a179c2f6806706ce10b41658189019e0a5a033c04d0bde06ec1b3802d002a01a469685fd0bf621dc04e81fb07fa08543c1404d809a09fc0528d3100cd0296026836704fe1abc8cf8015112d019e00280dd00ce194c026827f06ce005450b8e2d0cba17ec44b40678d5e013413f80050ccd01361b38005005a00541de804d014a019c06f80eb0586035c02785fd0d5e03c482c86250652380401588b31b0a357c5e8839d027103c616180df06ce00b41de84ad0cba38041d688b31aad03ae033800501bb00542c5406780ce01341b384a880cf037400280670586183a033c005058619bc256804d06ce0ef40348b0d024e019a06ec04d005a0ef470084ad08c2115c04880dc81af07ec70084ad13b1019e0ad8d5d122101360158367000a00b400a80690202049406b8129009a2c34093890f00ce0fb41d68c691a9a038a049c0f101d5019e1b38b0d1c821abc027802d00ce194c2304067802a0fb404980691dc217f4002802d00362b74059807d00f6170c5178f08809b04a40808367000a00b400a8069114237741f6814f1dc2013477a8127121d013605980b1099200b4168865d009a2cc4033414f805a0eb46604149802a0d9c07c814e8253049406b8101005a2c8c09280d702020d9c002802d1946271c0948b0d1c82118432981e0825300b40948c25202104a6034801506ce0014016812906e60dd40e990f313dd04a60168c24824b0404002802d024a025c2dc8e611bba290c2648c2506e904960808367000a00b400a804f0bfa1abc0b78125024e243c09481490c46271c0ae8e610c590576002802d03b505260b786af0ca6118473085b902f504a6002802d0cde34d43be8e610b720a8456e412785a20ada092cb0d06ce005403481271239040600a80cb01be0d9c0928101161a04a4054896c825300540348127929608544724125800a005406f802d1272088406584cf087a076a080c0df012e) (q (ReplayFast.packedGroup 6 0x2e4032800300b9009e00785a500520dbc473400388822eb4074806d0a4a009c1b4834d06da3abc03080e30dd20d7c1a986fd0dea2ff40018bf080db03a409c803909a23f2c28f806d04b2288c1af8be50b4a0732036c10f01c60d7c6018be717f6065c66d4065817201740af81d7034602a45138135076e06740cf803909a2320c0d1800f00da03a409481390372038c03281ab033e0e6c1348d8e81730d0c05c805d02be00e4268837f020a096460c410586be221205ccbcf06be36da02ec15f03ae0434082805d017204e40b38179060a11240d1818b0e4e0c4c120881882f32bb40d28ac482cf003c6dc8db51b620e1c01540b98ad2003c1aa80b900550176082805d02ce327a02ec05d02cf0eac015405d82be04140dc805d03ae04340078d231b6a3934752852d0482336c73386e90dfa070c14c86cd0f3e365a082c00f01d2059c0bc81390672046408281cd8702239a082c35f020905e60bc815f08c206f40e980110399074e23081bd11bd07360578047016905e60b3910302f20d7c1aa8f6482f331f41a98c5682cf03a400783ab00da0e641c38d0d0272038c0d5819f17b5028e0bc8167077e0f5425880a2838b07c4473404595860112002c0051569019e5618066818b2b0c06240d9958603620dcc00509f504565618114836700141804083800a020a029c00500a5058e0028162806f001401b41ad9586379a0d3c005165501fe002807e810f0014043419b800a066a037cac300dd068600282dc831f0014117418d95860c2a0c2c005076105ee00281ee82f300145af4177800a1e520bacac3208d04265618108828f00140a34173800a1f620b7cac3180105a600284f282cf00144114161800a1d7a0afc00522d904fe002813e82bb00140d3415b958605d2057c005015d053e56187c4829b2b0c4094149800a1ff209dcac30fc904e600291c6825b2b0c3ef4129800a449a092c0050fe5044e5618764821b001450d4107800a43ba081cac30f7d0406002814c81fb00143ff40f1800a205a075c0051001039e002883281cb001441440dd800a209a069c005105d028e002881a80d700144054069800a1fba026c0051061012600287f4805b00141f8401d800a0fca00dcd570482028a00ac06b000b01340028015161900160738015009a0d9c14b80dd0036007403481a304d2001415c864101a5001606e81a306ce006c0028bad01ca3e940244015805a0052073c01501ce00b6881802c81cf00540eb8005215a01341b3829701ba039c16a81a301ca09a471b40e786ce1abc072c9a700990376034801b0a26007206bc97908ed034e1ac801c809b034c034801d00560f4c00d83d1119e01340dd8e9305f1034e034801d227a00ac1e9801b07a2233c8c3828f0376144a067c0710e31011635b8044813f086410b88d9113e168404f8865019e247423f891901a6121448b40d38d7243bc0918106819f086425440c780e215d2060c071220d02361bc815e8063022c61f80311896003c29b8c3117aa0c64126877c8063007c290808b187e00c45cd80c7181216945ea86970dda1dd4202808d188500c65ea801f019e003c62580c706de0014604819f0b4a239c57d81e1036a0304830877d0062039c29f8c41037e0fdc38f914a8183007c067800f1896031c1b7819f0b4a239c12f8293188e034c62680c10efa00c421980e7127614f412840d3988e312c06380050bc218e433788390486071c60e825921761df2067c6132206452a063c3591889030618d914a816f168405880df002d02ce03c80ef0f0d02c61c080711d8d02960388f150275028e0d682ff1d85028603890fc813b00141fb409382da21a414289b2811b010c4c5401f803e02348a38c490086262200fc01f1df2003c79e80e304ad007e00f877d049a37a200fc27f003e451a046c3591e61022e186914a81030814069893480fb0fb403b407b80e20e1203bc0710b7901d633b8c61068e31d2038cac3001e1d62033c6090c16113c29c80790b9a28444c7851c80a33cec6ba404f9676078c0e69144809b013400e800500d203a41e983d12016252a026c005016e01a400e80e907a6013447381bb000a2c34881834c809b01a40c3801d01d20f441df83d306ce26b448389a313790126132801c807f048c310402594c2317421c8bb8803b001405b801d000a0094016c00506990096186910300820d7c19b401d802a001400e81850082440c5df8bdd04b231e2010d1a906890076002830d0699006e0028ff8802b02dc002c0050d2a1a3400a820d1879005600280150036182425785fb10fd006e00283670bfa013c3094005803a00b407e8021007e0094016801b000a07aa01fc0250042006c002802d009a00fc02489c8809b0d9c00d8015003a2c440268e2f0975012670c80e8807f0094024803f0042006c5888005005a083c02890d101d22e7470c814908f6222a028c04d003a00542694049800a006c02683671c7500fe00e804d002a135a012c015009a006c588801d000a00b43168e2f05b1008600e8021005a03f2010c01d012236441b38015000a006c026802d0042134c52380e920de3382010c091003a037c20e8d91003601341b38005005a005404f862d18ca291c73c8e81196a0bf473d401d80360074016800502bd0076012801d000a00b429d401d803a006c0268367000a) (ReplayFast.packedGroup 6 0x5dc48b893b00b61aac3be819b05d9012e31286270c9e17bc02980671272037c48b805b0efa242c0258c6d046e018403280df0efa066c736829302f600c2030c5ed0bde1abc03040538162014a033c5ef122e17bc27486250c4e016c485804b18da08742f681030bde2cbc4808ffb1459019684b889480c30e04325868f0d1a45cc01583150165016e162890a809742f449b4047858a218a022c071008900de2f680d8806b1a1c02d4011802226a2016cb471b5900861eb82ee803b00b442d40198096005c008c0110005005e00b85790a6a003c0b74017801e06ec03880030a6a267487f8e4f0c361ae44bf85830aba442c69d80170032003c0bf800103462b1c00e811f024200d47ed8e6c803b01c4007810706e23f6c6034019802e006411685d722aa003c87b8002803300640688013002e01c408b805d030605f42668d3a803300ac00180171fda006400e800d1f82000c0668013001e330408d81b7032a22dc1d584ef205500760088017001e06c443b4019801a3f041a64017801e37140014011801e0bea001c071022e0014000c0170002286400888e711a6084407e40018006000401b801900420074304800f0f5201bc2f6818903ca20d403c81c9039618940464021800200dc0078e7515fe00843578e2d1c96072c0d640218032000c01b801d801e38ea00cc003006e003c00b81a1006e00a40194003806e0a4435d908900020edc7da8153216a00643048021000611dc2e6820303fe2c6438986330262075c20890d117321eca001c03700020edc1488fb5216a005c00888e7001e36fc46680df16a6007406f800f076e3ed40c89029199203a442e80031c3100860008099076d00663068e7515fe17ec0e04001806e0004148800f002e17f400c80b5224a38ec010807e8033006401b80010522005c0a4841d01b6037c0544041805201fa00cc01711ce00dc00082910031000603080170022239c8448041006e003c000804700ca42d42ce805d01d20eac0e280671b19019600b801100da0192023c0170082004400086bb211200dc007814b205246743b1802903c6217402381c5089e274402991e108f22382036c0170039019627c806500e9000635d830d01be0c6c1e591b71b7e39d44a88763163242d4032801d0001010601b830d001e005c7da90b50346239c030802d09f2169c1d0806d00822d4a036c0f910b9018614b8037802e184c81c806d011e00dc2f8845500c23ed404190b520961ae400e83c5038e02fa030c037011e184c224806d1f9e026201bd0390c26023c2f880370d761fec0414037802e052401b828d10ee0a2c6e28d7a806f005c0a48037012e03e46198353187500de00b8613011e17bc0b990390bd217c40c4802300c212bc01b82c905aa1a72047c017011e052405a80db012a037c04b4095802e023c05a8149051a21dc14584831b8a25b2047c06d0d7640040918b3f0ff62602041cb3f0c2a392c0e5812c80db184c1db8539167e020c00b8ccd011e37cc22780950396071c08a806c812b3fbc1008123034e3a9c1e28074811f12bc29c831d053600240c18dc507f9020e309815303462cfc1258203027604c482680830a720eda041c12d0c2a1ae41fe406d82c20b540194065877a3442030c1c7079640cc08480c905810176114822b002632ba023c7eb03f21bc200cc0fd0432236200bc6b700e216ec57f86b700e216ec2c685150276037c00b807117ee1adc2dd858d0a2a04ec02e80b702b9005e038807706de2fdc35b85bb0b1a005c5d380191b95005e35b80cf00e2145435b85bb0b1a053409d805d014e011c5fb85a1002e0a5c0578b1308f225aa02ec07706de1adc03880e917ee16ec0d180a5050e2c9c00485bf062e35a439a4047808e343a01fc07116f900ce00f835f0061005601f8015006500fe0148aca8067195c326812917fe447c1db4015802a189c1c08029001e01fc094810d2302078402e81b500660af4653812b00c209c432b86b3007e020a030c1b523021fc485887e91f9d0176007801500524604313838100ba063c14b800f000a04741118a0c80bb003c00a91810252017471580290fe2043455e884b22a9017608680150052003c02e82cf157a01e4136915480bb189c72040158052003c00a8afb03c2423c8a08834802b01741c0800f00c20a5c35785ef0c1217b42f38305018a1e440c4808f02460d8c0b480ef0029018608680290d6a409c09085fb239a17042f684710f56031202ec10d01ea47342e0818c807f027437c402983ae000c01482b1088229c2019c22520c900a601082d1070200a4001815f03ae04a40da8033068a34cc1a780ed0482168a019c1b5013a00b43598fef20ca11a4327863f20a500860108295000500860148003004207440da40218052000c0af81d705aa00cc0da8381052606bc7f7801d004100ce0da80e9021a003c1c082930d722a4c0d787271fde2ebc808803317a213d401f819a806717ec26a84450c4204c4237402980060a540868003037200a404a823503ae1a5401c9035060a1832014c381028d000e00780b901d201740af8003076e04e401c84d1047e009c37f835f068e09645dd402781c6369c6404003801e02e40748065014601740af8003004e00cc0308d74804f075c0af80b908822eb4001800f01d20194051835f004e2f1a001c1d7001e))) (q (q (ReplayFast.packedGroup 6 0x601280210032000406480431c6600d40154001804a000400c8f6904a6379201ac86b000900ae5f78004804b008401280c9001e006430b81e6804f03fc0458230804b008400c81b51962405200cc2df006e006401081b50fda06d4393801304d217742e9860b106a1b4c66a89f7076d00860dd801d895e001200cc019005202241aa80208033009c00c800f007a00040c38355004a00741918a88804f009c1af8066804f2ee412c8c5c80430cec0238dd0803300640c3800116d500660dd8004802f18d47554007800e03a200ac259191d00460078052801b068c002c005001a0c7a002c3b911d2006442e813d000203f4002802b006a0eac1ed8084800b0ee45634003800a000c86080388007000c4764005800619440088015004e097c0028003080500461668038800b0054013800313322d6401c4003800a13a400180170022008401f88fa804300142748003002e004402a83dd028a1aa43b087210042039c86980688043001402a84e90006005c00890e50f1500460088126802f00141738021002e03aa002c02b01d6015410c800500920b9c022804d11e2217c02a8219028215bc872907f11ea11fc03988f2809b012402a83db04320504173804521ca0bda024c2e711f60116004801701a500fe25f802a804300842438890804323ac30e8039007e013406e813f058e0084072403f8072050c01f805d008a0f6417587610e42434c02d403f828623ac30e84e9007200fc22e8991004100fe1638219160a222201cc85f0072121c00a8027001a28ec4d7403991d6003402a861d002a009c0d988f704be0b0c010802a802b061c0138001002a011401c803e802b009c0248057002900fe000803e809300040728039004e00fe0c98e84804f00040328952803b32145e3825917c9006600c88d900ae012200cc05911b200562a78001182900360a586c120020a54005c02b000200e401b4009807e0064263806b0d6600ac00a8315062e46f428385090012002c0068379083206041ae8026802b00fc0158019003a005402f801900c5017e01f84c71946017a01fc019007d01ae00c84cb007d019e6c58d6080cb00e41a14035806a239a030c0350465017e01a8ae080bb00d44cd405b806a223a02cc035123d013601a804c80ab00d447c4045806a2682021c15f01be003c22a845300860d0c1a6813302d606d4000404388aa0eda01cc05500720164021804500b20d7c5ca404380720164022835f072e216c1c5805b181e010c606405b807201641a3804480b3447c020404586d60d2460a4039808a00e402f8040808b011465e839310b60e1c65d804302ad01162b68044808301043094045808a0e7c1cb85d91d46216c021853280ab00640224053860e09a402e4005806a0012025c23b185d011660b835f1d5100fe0088802806b00ac01f8381006a01c402580a100f61af4063858f0b1a0112025c0010c5900fe01f804a809303c402c804880973f1c1c0807103c500d603b836f0182164403e80a1018e1af42c7858d006a01160a7860c806b031c2c6804500e20d0c07483b7006a0d92022c02b009601dc022807101c604e40f18af90181012e255804501c601dc16981b4808b01c402280e91d5101160388c81008a0db4038834900ee010c7bb404580e232044fc836d00a6012c64991b700820112029d1d722060112025c0711c3a09647ce404784b2025a022c0e3017a04641c48f84806f00041a14017802e004465c8360802f0074007801700221abc01b801101be011418b872d0012003478081a8808b037c008804500560f540858868808b037c0078011131a1abc43481bd0f1e13bc5498184803b0044309401782ea015400e809d00320044357801701be00de265821a802f005c16880110d5e184c73a8aff13622e0200ec02b07aa216c243801d02ea051c23f8037002232e404f8942806f0064008898d197237ba00ec91d02ea08644a540178e020046025801d002e189400840178096007400b90390021005e2f785e7002e4214006841900960a540008609003a1d8c02285ef02c600dc1968080802f012c00e8749002e014c14a804680a7012c00e87630bde3654040404b8e92011400e80170bce17b42f786af062a08e4000804b076e06ec0da81890c12035a025c4850249011e0008238803b007433191d72295007600b85ed0bce011c14f804b003a1214438401d8056179c2f6804703120a7c0a38113010e0072025c5e70bda011c34a80170bde2da414a804b17d6179c2f680470ff6062434a85ef16d20a544fd81a28097198c81440478cc6193441a91b50bda193435784770bf6198c00b804b058a01844868479008d012e32686af106a188c2f780f703f5005e2f7804b00ca1abc00b84770bf62cba00bc5ef00a6012c03280170d5e20d431185ed00ce016c3368fbd01aa05b406f8097005601ac1b7819b1cbd01ae18a812e80b7019c2f7804b00ca17b435788350cc6016c079886880b7018402d406780961abc03288350c4617bc029809303f501962f785e70bda0a7c49d811300a601ac48b8931005602ac145886880c3188c23b883d039e04b2022c5e70bda0112025c6270bde014c025805b122d012e2f7864f096e17bc029806100961c4438b80cb122e1c8c812827f022206640cd406180961c4438b86270c9e17bc029806101be) (ReplayFast.packedGroup 4 0xd7c009401181f60026014801500220d0c01183b7036a0024538401580220d7c1a98026802300a400880e10076010c0da8527001e000400a824306be30648ed85c9190a31ec34b85a501861ba437681e3001202ec3ba840518e22c0414c815504ba44a46aa4015801e0044021835f00022b448ed8c2d172e319a004c00f03c607d432d84b31c76002408040118052061c00a81b5001e078c008817103ee0562008c187190e123437687750dd202ec00a8acf036a149c007802b04820d7c00e8bb1172200942d284050b96030c5de8b010532055412e9129068e0042015c187190e1234000835f003a30145cb8ab8802b003c0148001002a16a434d8bc90b4a090c27f8c88804f0004056401b8002006a012c00117820904613401d800233da00cc00119b1004e000803104a608ec5d9401180022eec1208c20801b000412a804a8003006400e801900020044020801d0052004c0064011803200440064019803206ec0da80251fca009c009c727002609a4564800f03c2082c15990b11069009e07f8032804b006407d81ba803306ec01481bb036a09a4007804f03c60c1c0e583270a120b9432140018032008401280430002061c0d1802d2026094c0548312800300140108025001e000400c905704162b22012c0210032009c064861700c1)) (q (ReplayFast.packedGroup 3 0x56c19a40018042001c002800d000206740cf80090086364a006c00d000200240218ad1034a005a006c00700090026004819d033e0062004c001002a20640d28262800f06ec00480070002264c00f80430019001e0048007001e010c0008d9306aa000476182431ed9003e0038029001200540078001036a006404d801300220d441958051003605ac3a84015800222ba003c029001e002400a8043000e00046ce4007802a010c8db80090002353c00b8007048600bc67d4007802e00040038cc6802f000400b40158052003c004801300020064457834906d603a2009c00119c500460008f1680130544008815f0012) (ReplayFast.packedGroup 2 0x580010376001c006800501220a4c0da81650f72000c5174007800200340dd8293036a05943dc81bf0a96001c004813702b220fa000c00102690036000836880070724001400983ee000a003c1c7000500165608797239200ec0708f010a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24724 : (runProg 6 (evenMask 217) (s24724,get4 s24724 0) p24724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4753 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1179 u88 88),Z5857,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,(R (R Z6790 u68 68) u116 116),Z2105,Z2105⟩,⟨(R u127 Z3057 127),(R Z7263 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4933 u76 76),Z300,Z300⟩,⟨(R u26 Z1395 26),Z6155,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6881 u68 68) u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3247 63),(R Z7520 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R (R Z5120 u14 14) u78 78),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z7041 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3521,Z7644,Z3521,Z3521⟩⟩,⟨⟨Z966,Z5295,Z966,Z966⟩,⟨Z1929,(R Z6692 u116 116),Z1929,Z1929⟩,⟨(R u86 Z2797 86),Z7162,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3831,(R Z7812 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1261,(R Z5995 u68 68),Z1261,Z1261⟩,⟨(R u44 Z2138 44),(R Z6809 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3151 127),(R Z7292 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z365,(R Z5006 u76 76),Z365,Z365⟩,⟨Z1469,(R Z6203 u82 82),Z1469,Z1469⟩,⟨Z2341,(R Z6905 u82 82),Z2341,Z2341⟩,⟨Z3264,(R Z7556 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5147 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),Z6540,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2542 49),(R Z7087 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3619,Z7689,Z3619,Z3619⟩⟩,⟨⟨Z984,(R Z5478 u102 102),Z984,Z984⟩,⟨Z1977,(R Z6723 u68 68),Z1977,Z1977⟩,⟨Z2859,(R (R Z7188 u82 82) u88 88),Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4868 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1296 26),Z6063,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2156,(R Z6830 u68 68),Z2156,Z2156⟩,⟨Z3198,(R Z7380 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z415 1),(R Z5039 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,Z6250,Z1499,Z1499⟩,⟨Z2365,(R Z6957 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3300 127),Z7590,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5179 u14 14) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6572,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2598 49),Z7109,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3697,Z7732,Z3697,Z3697⟩⟩,⟨⟨(R Z1046 u22 22),Z5734,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2032,(R Z6742 u68 68),Z2032,Z2032⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7217 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4908 u14 14) u76 76) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z6104 u82 82),Z1356,Z1356⟩,⟨(R Z2188 u108 108),(R Z6849 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3221,(R Z7490 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5067 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6360 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6993,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,Z7617,Z3399,Z3399⟩⟩,⟨⟨Z922,Z5244,Z922,Z922⟩,⟨Z1873,Z6627,Z1873,Z1873⟩,⟨(R u113 Z2733 113),(R Z7134 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3764,Z7757,Z3764,Z3764⟩⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5798 u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2049 36),(R (R Z6760 u68 68) u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2965,(R Z7238 u82 82),Z2965,Z2965⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4760 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1188,Z5870,Z1188,Z1188⟩,⟨Z2112,(R (R Z6795 u68 68) u88 88),Z2112,Z2112⟩,⟨(R u124 Z3101 124),(R Z7270 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4957 u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1405 26),(R Z6160 u116 116),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6888,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 Z3251 127),(R Z7524 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5129 u14 14) u78 78) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z7046 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩,⟨⟨Z971,Z5307,Z971,Z971⟩,⟨Z1933,(R Z6704 u116 116),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R Z7170 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3848,(R Z7820 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4804 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1282 u90 90),(R Z6007 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2142,(R Z6814 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R Z7313 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z376,(R (R Z5021 u76 76) u102 102),Z376,Z376⟩,⟨Z1479,(R Z6211 u82 82),Z1479,Z1479⟩,⟨Z2345,(R Z6913 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5160 u14 14) u78 78) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1784,Z6547,Z1784,Z1784⟩,⟨(R u49 Z2546 49),(R Z7094 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,Z7696,Z3637,Z3637⟩⟩,⟨⟨Z988,Z5496,Z988,Z988⟩,⟨Z2006,(R Z6730 u68 68),Z2006,Z2006⟩,⟨Z2878,(R (R Z7202 u82 82) u88 88),Z2878,Z2878⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4875 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1300 26),Z6075,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2170,(R (R Z6836 u68 68) u116 116),Z2170,Z2170⟩,⟨Z3203,Z7397,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z440 65),(R Z5046 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1507 26),Z6290,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2380,Z6970,Z2380,Z2380⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5186 u14 14) u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6590 u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2635 113),(R Z7115 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3704,(R Z7738 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u86 Z1052 86),Z5742,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2037 36),(R Z6747 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2921 49),(R Z7221 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4914 u14 14) u76 76) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z6116 u88 88),Z1369,Z1369⟩,⟨Z2235,(R Z6854 u68 68),Z2235,Z2235⟩,⟨Z3225,(R (R Z7498 u88 88) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5072 u14 14) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1628,(R Z6371 u88 88),Z1628,Z1628⟩,⟨Z2454,(R Z7006 u116 116),Z2454,Z2454⟩,⟨Z3488,Z7628,Z3488,Z3488⟩⟩,⟨⟨Z940,Z5261,Z940,Z940⟩,⟨Z1894,Z6640,Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z7144,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3773,Z7765,Z3773,Z3773⟩⟩,⟨⟨Z1129,(R Z5804 u102 102),Z1129,Z1129⟩,⟨Z2066,(R (R Z6765 u68 68) u88 88),Z2066,Z2066⟩,⟨(R u124 Z2994 124),(R (R Z7245 u82 82) u116 116),(R u124 Z2994 124),(R u124 Z2994 124)⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4767 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R (R Z5962 u68 68) u82 82),Z1192,Z1192⟩,⟨Z2122,(R (R Z6799 u68 68) u88 88),Z2122,Z2122⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7276 u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4965 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u124 Z1427 124),(R (R Z6179 u82 82) u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2326,Z6897,Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R Z7530 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5135 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,Z6496,Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z7057,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,Z7665,Z3589,Z3589⟩⟩,⟨⟨Z976,Z5443,Z976,Z976⟩,⟨Z1937,(R Z6713 u68 68),Z1937,Z1937⟩,⟨(R u127 Z2840 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3868,(R Z7830 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1287,(R (R Z6019 u68 68) u116 116),Z1287,Z1287⟩,⟨(R u44 Z2148 44),(R Z6818 u68 68),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3166 127),Z7325,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z383,(R (R Z5025 u76 76) u102 102),Z383,Z383⟩,⟨Z1490,(R (R Z6222 u82 82) u116 116),Z1490,Z1490⟩,⟨Z2350,Z6931,Z2350,Z2350⟩,⟨(R u127 Z3292 127),Z7571,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5165 u14 14) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z6558 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z7098,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3665,(R Z7715 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5507,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2013,(R (R Z6734 u68 68) u88 88),Z2013,Z2013⟩,⟨Z2884,(R (R Z7207 u82 82) u88 88),Z2884,Z2884⟩,(R (R (R Z4052 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4890,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 Z1304 26),Z6088,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2180,(R Z6840 u68 68),Z2180,Z2180⟩,⟨Z3212,Z7413,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z449 65),(R Z5053 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1535 86),Z6323,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2397 u78 78),Z6978,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3327,Z7606,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5211,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1831 36),Z6607,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2669 u60 60),Z7121,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3739,Z7744,Z3739,Z3739⟩⟩,⟨⟨(R u86 Z1059 86),Z5751,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u36 Z2041 36),(R (R Z6751 u68 68) u82 82),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2946 113),(R Z7226 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4918 u14 14) u76 76) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z6132,Z1376,Z1376⟩,⟨(R Z2240 u108 108),(R Z6862 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3229,(R Z7508 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5095 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1644,(R Z6380 u88 88),Z1644,Z1644⟩,⟨(R Z2501 u108 108),Z7018,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3495,Z7632,Z3495,Z3495⟩⟩,⟨⟨Z950,Z5267,Z950,Z950⟩,⟨Z1912,Z6648,Z1912,Z1912⟩,⟨(R Z2776 u22 22),Z7151,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3797,Z7778,Z3797,Z3797⟩⟩,⟨⟨Z1154,(R Z5815 u102 102),Z1154,Z1154⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6769 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u124 Z3005 124),(R Z7250 u82 82),(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4775 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1202,(R (R Z5974 u68 68) u88 88),Z1202,Z1202⟩,⟨Z2134,(R (R Z6805 u68 68) u88 88),Z2134,Z2134⟩,⟨Z3124,(R Z7288 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R Z4987 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z6195 u82 82),Z1447,Z1447⟩,⟨Z2330,(R Z6901 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R Z7542 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5142 u14 14) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6534,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),(R Z7083 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3615,(R Z7682 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z980,Z5460,Z980,Z980⟩,⟨Z1941,(R Z6719 u68 68),Z1941,Z1941⟩,⟨(R u127 Z2849 127),(R Z7179 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3876,(R Z7849 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4853,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1292 26),Z6031,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2152 44),(R Z6825 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3194,Z7353,Z3194,Z3194⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z5032 u76 76),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1494,(R Z6230 u82 82),Z1494,Z1494⟩,⟨Z2356,(R Z6950 u88 88),Z2356,Z2356⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7585 u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5174 u14 14) u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1819 36),Z6564,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2575 113),Z7105,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3680,Z7728,Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5722 u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2028,(R Z6738 u68 68),Z2028,Z2028⟩,⟨(R Z2906 u116 116),(R (R Z7213 u82 82) u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4898,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1308 26),Z6096,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2184 u108 108),(R (R Z6845 u68 68) u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3216,(R Z7458 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5062 u14 14) u78 78),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6352 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6982,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z7612,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5216,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6618 u116 116),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2719 49),Z7129,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3758,(R Z7751 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u86 Z1111 86),(R Z5792 u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2045,(R (R Z6755 u68 68) u82 82),Z2045,Z2045⟩,⟨(R u113 Z2955 113),(R Z7234 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4438⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z4926 u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1390,Z6140,Z1390,Z1390⟩,⟨(R u44 Z2246 44),(R Z6868 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3238 63),(R Z7512 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5099 u14 14) u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1656 u88 88),(R Z6400 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2505 u108 108),(R Z7034 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3506,(R Z7640 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z961,Z5288,Z961,Z961⟩,⟨(R Z1922 u102 102),(R Z6663 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2788 86),Z7157,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3823,(R Z7795 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1171,Z5839,Z1171,Z1171⟩,⟨Z2083,(R Z6777 u68 68),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7256 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4744 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4756 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1180 u88 88),Z5859,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,(R Z6792 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7264 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4934 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1396 26),Z6156,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 Z2255 44),(R (R Z6882 u68 68) u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3248 127),(R Z7521 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5124 u14 14) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7042 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,Z7645,Z3524,Z3524⟩⟩,⟨⟨Z967,Z5299,Z967,Z967⟩,⟨Z1930,Z6699,Z1930,Z1930⟩,⟨(R Z2800 u102 102),(R Z7167 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3832,Z7813,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z35,Z4781,Z35,Z35⟩,⟨Z1273,(R Z5996 u68 68),Z1273,Z1273⟩,⟨(R u44 Z2139 44),(R Z6810 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3152 127),(R Z7293 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,(R Z5008 u76 76),Z366,Z366⟩,⟨Z1470,(R Z6204 u82 82),Z1470,Z1470⟩,⟨Z2342,(R Z6906 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5157 u14 14) u78 78) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1771 36),Z6542,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2543 49),(R Z7091 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩,⟨⟨Z985,Z5485,Z985,Z985⟩,⟨Z2001,(R Z6727 u68 68),Z2001,Z2001⟩,⟨Z2871,(R Z7189 u82 82),Z2871,Z2871⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4870 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1297 26),Z6064,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2167,(R Z6831 u68 68),Z2167,Z2167⟩,⟨Z3199,Z7382,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),(R Z5041 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z6256,Z1500,Z1500⟩,⟨Z2369,Z6959,Z2369,Z2369⟩,⟨Z3317,(R Z7594 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5180 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1824 36),Z6579,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2632 113),Z7110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3699,Z7733,Z3699,Z3699⟩⟩,⟨⟨(R Z1048 u22 22),Z5735,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2033,(R Z6744 u68 68),Z2033,Z2033⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7218 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,(R (R (R Z4153 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1362,Z6106,Z1362,Z1362⟩,⟨Z2189,(R Z6850 u68 68),Z2189,Z2189⟩,⟨Z3222,(R Z7491 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5068 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6997,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7620 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z927,Z5247,Z927,Z927⟩,⟨Z1885,Z6628,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z7135,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3765,Z7758,Z3765,Z3765⟩⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5801 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2050,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2050,Z2050⟩,⟨(R u26 Z2984 26),(R Z7239 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4761 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1189,(R Z5955 u68 68),Z1189,Z1189⟩,⟨Z2113,(R (R Z6796 u68 68) u88 88),Z2113,Z2113⟩,⟨(R u124 Z3110 124),(R Z7272 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4960 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1406 26),(R Z6170 u82 82),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7527 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5131 u14 14) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,Z7651,Z3553,Z3553⟩⟩,⟨⟨Z972,Z5309,Z972,Z972⟩,⟨Z1934,(R Z6706 u116 116),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R Z7171 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3854,(R Z7827 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1283 u90 90),(R Z6015 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,(R (R Z6815 u68 68) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z377,(R (R Z5022 u76 76) u102 102),Z377,Z377⟩,⟨Z1480,(R Z6212 u82 82),Z1480,Z1480⟩,⟨Z2347,(R (R Z6914 u82 82) u116 116),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5161 u14 14) u78 78) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,Z6548,Z1785,Z1785⟩,⟨(R u49 Z2547 49),Z7095,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R Z7702 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z989,Z5499,Z989,Z989⟩,⟨Z2007,(R (R Z6731 u68 68) u82 82),Z2007,Z2007⟩,⟨Z2880,(R (R Z7203 u82 82) u88 88),Z2880,Z2880⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1301 26),Z6076,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2171,(R Z6837 u68 68),Z2171,Z2171⟩,⟨Z3208,(R Z7404 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),(R Z5047 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1513 26),Z6310,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2386,Z6972,Z2386,Z2386⟩,⟨Z3324,(R Z7602 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5187 u14 14) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1828 36),Z6599,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2636 113),Z7116,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3706,Z7739,Z3706,Z3706⟩⟩,⟨⟨(R u86 Z1053 86),Z5743,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2038,(R (R Z6748 u68 68) u82 82),Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R Z7223 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z6119,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R Z6855 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3226,(R Z7500 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5090 u14 14) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z6372 u88 88),Z1629,Z1629⟩,⟨Z2478,Z7012,Z2478,Z2478⟩,⟨Z3489,Z7629,Z3489,Z3489⟩⟩,⟨⟨Z941,Z5262,Z941,Z941⟩,⟨Z1896,(R Z6643 u116 116),Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z7148,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3774,(R Z7766 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z1130,(R Z5806 u102 102),Z1130,Z1130⟩,⟨Z2076,(R Z6766 u68 68),Z2076,Z2076⟩,⟨Z2997,(R Z7247 u82 82),Z2997,Z2997⟩,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,(R (R Z5963 u68 68) u82 82),Z1199,Z1199⟩,⟨Z2130,(R (R Z6802 u68 68) u88 88),Z2130,Z2130⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R Z7277 u82 82),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4980 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u124 Z1429 124),(R Z6190 u82 82),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2327,(R Z6898 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R Z7532 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5137 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1758,Z6507,Z1758,Z1758⟩,⟨(R u113 Z2532 113),(R Z7065 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3593,Z7669,Z3593,Z3593⟩⟩,⟨⟨Z977,Z5451,Z977,Z977⟩,⟨Z1938,(R (R Z6714 u68 68) u82 82),Z1938,Z1938⟩,⟨(R u127 Z2841 127),(R Z7176 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3873,(R Z7831 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4812,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1289 26),(R (R Z6020 u68 68) u116 116),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2149 44),(R Z6819 u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3175,Z7332,Z3175,Z3175⟩⟩,⟨⟨Z394,(R (R Z5026 u76 76) u102 102),Z394,Z394⟩,⟨Z1491,(R (R Z6223 u82 82) u116 116),Z1491,Z1491⟩,⟨Z2351,(R Z6947 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3293 127),Z7574,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5166 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R Z6559 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z7099,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3666,Z7716,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5601,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2015,(R Z6735 u68 68),Z2015,Z2015⟩,⟨Z2885,(R (R Z7208 u82 82) u88 88),Z2885,Z2885⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z158,Z4891,Z158,Z158⟩,⟨(R u26 Z1305 26),(R Z6091 u116 116),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2181,(R Z6841 u68 68),Z2181,Z2181⟩,⟨Z3213,Z7416,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5058 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1541 86),Z6335,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6979 u116 116),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6608,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2700,(R Z7125 u116 116),Z2700,Z2700⟩,⟨Z3745,(R Z7745 u116 116),Z3745,Z3745⟩⟩,⟨⟨Z1065,(R Z5789 u102 102),Z1065,Z1065⟩,⟨(R u36 Z2042 36),(R (R Z6752 u68 68) u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2947 113),(R Z7227 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4920 u14 14) u76 76) u78 78),Z247,Z247⟩,⟨Z1381,Z6134,Z1381,Z1381⟩,⟨Z2241,(R Z6865 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5096 u14 14) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1645,(R Z6388 u88 88),Z1645,Z1645⟩,⟨(R Z2502 u108 108),(R Z7019 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3496,Z7633,Z3496,Z3496⟩⟩,⟨⟨Z951,(R Z5277 u102 102),Z951,Z951⟩,⟨(R Z1918 u102 102),Z6651,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u22 22),Z7154,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3810,(R Z7779 u116 116),Z3810,Z3810⟩⟩,⟨⟨Z1155,Z5819,Z1155,Z1155⟩,⟨(R Z2080 u102 102),(R Z6770 u68 68),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3016 u90 90),(R Z7253 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1203 u22 22),(R Z5978 u68 68),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2135,(R Z6806 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z7289 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4997 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,(R Z6196 u82 82),Z1452,Z1452⟩,⟨Z2331,(R Z6902 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3260 127),(R Z7544 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5143 u14 14) u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u100 100),Z6536,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2539 113),(R Z7084 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3616,Z7683,Z3616,Z3616⟩⟩,⟨⟨Z981,Z5461,Z981,Z981⟩,⟨Z1942,(R Z6720 u68 68),Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R Z7181 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3877,(R Z7850 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1293 26),(R Z6034 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2153,(R (R Z6826 u68 68) u116 116),Z2153,Z2153⟩,⟨Z3195,(R Z7359 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z5033 u76 76),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1495,(R Z6231 u82 82),Z1495,Z1495⟩,⟨Z2359,(R Z6951 u88 88),Z2359,Z2359⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7587,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5175 u14 14) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6566,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7106,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3682,Z7729,Z3682,Z3682⟩⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5724 u102 102),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2029,(R Z6739 u68 68),Z2029,Z2029⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7214 u82 82) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,Z4902,Z162,Z162⟩,⟨(R u26 Z1310 26),Z6099,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2185 u108 108),(R Z6846 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3218,(R Z7471 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5064 u14 14) u78 78) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6355 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6984,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,Z7614,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5218,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6619 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2727 113),Z7130,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3759,Z7752,Z3759,Z3759⟩⟩,⟨⟨(R u86 Z1112 86),(R Z5793 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2046,(R (R Z6756 u68 68) u82 82),Z2046,Z2046⟩,⟨(R u113 Z2956 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4454⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4929 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1392,Z6143,Z1392,Z1392⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6873 u68 68),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3239 63),(R Z7514 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5101 u14 14) u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1657 u88 88),Z6410,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),(R Z7035 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3510,Z7641,Z3510,Z3510⟩⟩,⟨⟨Z963,Z5289,Z963,Z963⟩,⟨Z1923,Z6671,Z1923,Z1923⟩,⟨Z2790,Z7159,Z2790,Z2790⟩,⟨Z3827,Z7799,Z3827,Z3827⟩⟩,⟨⟨Z1174,Z5840,Z1174,Z1174⟩,⟨Z2095,(R Z6778 u68 68),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7257 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4747 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4757 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,Z5863,Z1181,Z1181⟩,⟨Z2108,(R (R Z6793 u68 68) u88 88),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R Z7268 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4936 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1397 26),(R Z6158 u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6883 u68 68),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3249 127),(R Z7522 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5126 u14 14) u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6423,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z7043 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,Z7648,Z3525,Z3525⟩⟩,⟨⟨Z969,Z5302,Z969,Z969⟩,⟨Z1931,Z6700,Z1931,Z1931⟩,⟨Z2806,Z7168,Z2806,Z2806⟩,⟨Z3842,(R Z7815 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1274,(R Z5999 u68 68),Z1274,Z1274⟩,⟨(R u44 Z2140 44),(R Z6811 u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3153 127),(R Z7309 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z369,(R Z5009 u76 76),Z369,Z369⟩,⟨Z1471,(R Z6207 u82 82),Z1471,Z1471⟩,⟨Z2343,(R Z6907 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3267 63),(R Z7562 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5158 u14 14) u78 78) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1774 36),Z6543,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2544 49),(R (R Z7092 u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,(R Z7694 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z986,Z5489,Z986,Z986⟩,⟨Z2002,(R (R Z6728 u68 68) u116 116),Z2002,Z2002⟩,⟨Z2872,(R Z7190 u82 82),Z2872,Z2872⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4872 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),Z6067,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2168,(R Z6832 u68 68),Z2168,Z2168⟩,⟨Z3200,(R Z7395 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z434 65),(R Z5043 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1501 26),Z6264,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2375,Z6964,Z2375,Z2375⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5182 u14 14) u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1825 36),Z6587,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2633 113),Z7111,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3701,Z7734,Z3701,Z3701⟩⟩,⟨⟨Z1049,Z5739,Z1049,Z1049⟩,⟨(R u36 Z2035 36),(R (R Z6745 u68 68) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2912,(R Z7219 u82 82),Z2912,Z2912⟩,(R (R (R Z4154 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4910 u14 14) u76 76) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,Z6111,Z1364,Z1364⟩,⟨(R u44 Z2191 44),(R Z6852 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3223,(R Z7494 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5069 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6998 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,Z7622,Z3465,Z3465⟩⟩,⟨⟨Z936,Z5255,Z936,Z936⟩,⟨Z1892,Z6631,Z1892,Z1892⟩,⟨(R u113 Z2739 113),Z7136,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3769,(R Z7763 u116 116),Z3769,Z3769⟩⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R Z5802 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2064,(R (R Z6762 u68 68) u82 82),Z2064,Z2064⟩,⟨(R Z2986 u60 60),(R Z7241 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4764 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1190,(R Z5958 u68 68),Z1190,Z1190⟩,⟨Z2115,(R (R Z6797 u68 68) u88 88),Z2115,Z2115⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R Z7274 u82 82),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4962 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1408 26),(R Z6175 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2300,Z6891,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5132 u14 14) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z6494,Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z7051 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3566,(R Z7657 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z973,Z5311,Z973,Z973⟩,⟨Z1935,(R Z6707 u116 116),Z1935,Z1935⟩,⟨(R u127 Z2834 127),Z7172,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3861,Z7828,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4807,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1285 u90 90),(R Z6016 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,(R Z6816 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3164 127),Z7321,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z378,(R (R Z5023 u76 76) u102 102),Z378,Z378⟩,⟨Z1482,(R Z6219 u82 82),Z1482,Z1482⟩,⟨Z2348,(R Z6915 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z7566 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5162 u14 14) u78 78) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6555,Z1808,Z1808⟩,⟨(R u49 Z2548 49),Z7096,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,Z7708,Z3641,Z3641⟩⟩,⟨⟨Z990,Z5503,Z990,Z990⟩,⟨Z2009,(R Z6732 u68 68),Z2009,Z2009⟩,⟨Z2882,(R (R Z7204 u82 82) u88 88),Z2882,Z2882⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1302 26),Z6079,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2172,(R Z6838 u68 68),Z2172,Z2172⟩,⟨Z3209,(R Z7407 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R Z5050 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1528 86),Z6311,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2395 u102 102),Z6974,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5189 u14 14) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6603,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2645 u116 116),Z7117,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3726,Z7740,Z3726,Z3726⟩⟩,⟨⟨(R u86 Z1057 86),Z5747,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,(R (R Z6749 u68 68) u82 82),Z2039,Z2039⟩,⟨(R u113 Z2940 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4916 u14 14) u76 76) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z6130,Z1371,Z1371⟩,⟨(R Z2237 u108 108),(R (R Z6860 u68 68) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3227,(R Z7501 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5091 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1630,(R Z6375 u88 88),Z1630,Z1630⟩,⟨Z2494,(R Z7013 u116 116),Z2494,Z2494⟩,⟨Z3491,(R Z7630 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z948,Z5264,Z948,Z948⟩,⟨Z1897,(R Z6644 u116 116),Z1897,Z1897⟩,⟨Z2753,(R Z7149 u116 116),Z2753,Z2753⟩,⟨Z3793,(R Z7767 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z1132,(R Z5807 u102 102),Z1132,Z1132⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6767 u68 68),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u124 Z3002 124),(R Z7248 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4772,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,(R (R Z5964 u68 68) u82 82),Z1200,Z1200⟩,⟨Z2131,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2131,Z2131⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R (R Z7280 u82 82) u116 116),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4984 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u124 Z1438 124),(R Z6191 u82 82),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2328,Z6899,Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R Z7535 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5139 u14 14) u78 78) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6519,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z7071,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,Z7671,Z3613,Z3613⟩⟩,⟨⟨Z978,Z5457,Z978,Z978⟩,⟨Z1939,(R (R Z6717 u68 68) u88 88),Z1939,Z1939⟩,⟨(R u127 Z2846 127),(R Z7177 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3874,Z7832,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4850 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1290 26),(R Z6023 u68 68),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2150 44),(R Z6820 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3177,(R Z7340 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5028 u76 76) u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1492,(R Z6226 u82 82),Z1492,Z1492⟩,⟨Z2353,(R Z6948 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3294 127),Z7577,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5172 u14 14) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z6560 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z7100,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3668,Z7717,Z3668,Z3668⟩⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z5718 u102 102),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2019,(R Z6736 u68 68),Z2019,Z2019⟩,⟨Z2888,(R (R Z7211 u82 82) u88 88),Z2888,Z2888⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4893,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 Z1306 26),(R Z6092 u116 116),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2182,(R Z6842 u68 68),Z2182,Z2182⟩,⟨Z3214,Z7444,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5060 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6347,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6980,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3352,(R Z7609 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5214,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6615,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2706 49),Z7127,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3746,Z7746,Z3746,Z3746⟩⟩,⟨⟨Z1075,(R Z5790 u102 102),Z1075,Z1075⟩,⟨(R u36 Z2043 36),(R (R Z6753 u68 68) u82 82),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2952 113),(R Z7229 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4230⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4922 u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1388,Z6135,Z1388,Z1388⟩,⟨(R u44 Z2243 44),(R (R Z6866 u68 68) u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3235 63),(R Z7510 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5097 u14 14) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1653 u88 88),(R Z6396 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2503 u108 108),(R Z7031 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩,⟨⟨Z953,(R Z5281 u102 102),Z953,Z953⟩,⟨(R Z1919 u102 102),Z6659,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,(R Z7155 u116 116),Z2781,Z2781⟩,⟨Z3813,(R Z7791 u116 116),Z3813,Z3813⟩⟩,⟨⟨Z1167,Z5824,Z1167,Z1167⟩,⟨(R Z2081 u100 100),(R Z6772 u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3037 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4777,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5991 u68 68),Z1235,Z1235⟩,⟨Z2136,(R Z6807 u68 68),Z2136,Z2136⟩,⟨(R u63 Z3128 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,(R Z4998 u76 76),Z349,Z349⟩,⟨Z1464,(R Z6198 u82 82),Z1464,Z1464⟩,⟨Z2338,(R (R Z6903 u82 82) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R Z7548 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5144 u14 14) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),Z6538,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2540 113),(R Z7085 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3617,(R Z7686 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z982,Z5463,Z982,Z982⟩,⟨Z1943,(R Z6721 u68 68),Z1943,Z1943⟩,⟨(R u127 Z2852 127),(R (R Z7185 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3878,(R Z7852 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4856,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u26 Z1294 26),(R Z6035 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2154,(R Z6828 u68 68),Z2154,Z2154⟩,⟨Z3196,(R Z7367 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z5035 u76 76),Z406,Z406⟩,⟨Z1496,(R Z6240 u88 88),Z1496,Z1496⟩,⟨Z2360,(R Z6955 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3298 127),Z7588,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5177 u14 14) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1821 36),Z6567,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2594,Z7107,Z2594,Z2594⟩,⟨Z3686,(R Z7730 u116 116),Z3686,Z3686⟩⟩,⟨⟨Z1023,Z5729,Z1023,Z1023⟩,⟨Z2030,(R Z6740 u68 68),Z2030,Z2030⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7215 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4904 u14 14) u76 76) u78 78),Z194,Z194⟩,⟨Z1341,(R Z6102 u82 82),Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R Z6847 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3219,Z7488,Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5065 u14 14) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6356 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R Z7615 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z887 u22 22),Z5219,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1837 36),(R Z6620 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2731 113),Z7131,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3762,Z7753,Z3762,Z3762⟩⟩,⟨⟨(R u86 Z1122 86),(R Z5796 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2047 36),(R (R Z6757 u68 68) u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2958 113),(R Z7236 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4458⟩⟩,⟨⟨⟨(R u86 Z285 86),(R Z4930 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1393,Z6147,Z1393,Z1393⟩,⟨(R u44 Z2249 44),(R (R Z6878 u68 68) u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3241 63),(R Z7515 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5116 u14 14) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,Z7642,Z3517,Z3517⟩⟩,⟨⟨Z964,Z5292,Z964,Z964⟩,⟨Z1926,(R Z6690 u116 116),Z1926,Z1926⟩,⟨(R u86 Z2792 86),(R Z7160 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3829,(R Z7800 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R Z1176 u88 88),Z5847,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,(R Z6783 u68 68),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7259 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4759 u14 14) u78 78) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1187,Z5865,Z1187,Z1187⟩,⟨Z2110,(R (R Z6794 u68 68) u88 88),Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4955 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,(R Z6159 u116 116),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6884 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3250 127),(R Z7523 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5127 u14 14) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6435,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z7044 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7649 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z970,Z5303,Z970,Z970⟩,⟨Z1932,(R Z6703 u116 116),Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z7169,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3847,(R Z7816 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4802,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1280,(R Z6000 u68 68),Z1280,Z1280⟩,⟨Z2141,(R Z6812 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R Z7310 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z372,(R Z5011 u76 76),Z372,Z372⟩,⟨Z1478,(R Z6210 u82 82),Z1478,Z1478⟩,⟨Z2344,(R Z6909 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3268 63),(R Z7563 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5159 u14 14) u78 78) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z6544,Z1783,Z1783⟩,⟨(R u49 Z2545 49),(R Z7093 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3635,Z7695,Z3635,Z3635⟩⟩,⟨⟨Z987,Z5491,Z987,Z987⟩,⟨Z2004,(R Z6729 u68 68),Z2004,Z2004⟩,⟨Z2875,(R Z7193 u82 82),Z2875,Z2875⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4873 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1299 26),Z6072,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2169,(R Z6835 u68 68),Z2169,Z2169⟩,⟨Z3201,(R Z7396 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z437 65),(R Z5044 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z6280,Z1504,Z1504⟩,⟨Z2377,(R Z6968 u116 116),Z2377,Z2377⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5183 u14 14) u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6588,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2634 113),Z7114,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3703,Z7737,Z3703,Z3703⟩⟩,⟨⟨(R u86 Z1051 86),Z5740,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2036 36),(R Z6746 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2920 49),(R Z7220 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4155 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z4912 u14 14) u76 76) u78 78) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,(R Z6115 u88 88),Z1366,Z1366⟩,⟨Z2229,(R (R Z6853 u68 68) u116 116),Z2229,Z2229⟩,⟨Z3224,(R Z7497 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z512,(R (R Z5070 u14 14) u78 78),Z512,Z512⟩,⟨Z1606,(R Z6364 u88 88),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6999,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R Z7627 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z938,(R Z5259 u102 102),Z938,Z938⟩,⟨Z1893,Z6639,Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R Z7142 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3771,Z7764,Z3771,Z3771⟩⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5803 u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2065,(R (R Z6763 u68 68) u82 82),Z2065,Z2065⟩,⟨(R u124 Z2992 124),(R Z7244 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4593 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4765 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1191,(R Z5959 u68 68),Z1191,Z1191⟩,⟨Z2116,(R (R Z6798 u68 68) u88 88),Z2116,Z2116⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z7275 u82 82) u116 116),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4963 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1411,(R (R Z6178 u82 82) u88 88),Z1411,Z1411⟩,⟨Z2319,Z6893,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z7529 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z5134 u14 14) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u36 Z1723 36),Z6495,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2530 113),(R Z7052 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩,⟨⟨Z974,Z5440,Z974,Z974⟩,⟨Z1936,Z6711,Z1936,Z1936⟩,⟨(R u127 Z2837 127),(R Z7173 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3866,Z7829,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1286 u90 90),(R (R Z6018 u68 68) u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2147 44),(R Z6817 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3165 127),Z7322,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z379,(R (R Z5024 u76 76) u102 102),Z379,Z379⟩,⟨Z1483,(R Z6220 u82 82),Z1483,Z1483⟩,⟨Z2349,(R Z6916 u82 82),Z2349,Z2349⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7567,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5164 u14 14) u78 78) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z6556,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z7097,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,Z7710,Z3661,Z3661⟩⟩,⟨⟨Z995,Z5505,Z995,Z995⟩,⟨Z2010,(R Z6733 u68 68),Z2010,Z2010⟩,⟨Z2883,(R (R Z7205 u82 82) u88 88),Z2883,Z2883⟩,(R (R (R Z4050 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4888,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1303 26),Z6087,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2179,(R Z6839 u68 68),Z2179,Z2179⟩,⟨Z3210,Z7412,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z447 65),(R Z5051 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,Z6312,Z1530,Z1530⟩,⟨(R (R Z2396 u78 78) u102 102),Z6975,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3326,Z7605,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5191 u14 14) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1830 36),Z6604,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),Z7118,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3735,Z7741,Z3735,Z3735⟩⟩,⟨⟨(R u86 Z1058 86),Z5749,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z7225 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4917 u14 14) u76 76) u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,Z6131,Z1375,Z1375⟩,⟨(R Z2238 u108 108),(R Z6861 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3228,(R Z7502 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5093 u14 14) u78 78) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1631,(R Z6379 u88 88),Z1631,Z1631⟩,⟨Z2495,Z7014,Z2495,Z2495⟩,⟨Z3493,(R Z7631 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z949,Z5265,Z949,Z949⟩,⟨Z1911,Z6647,Z1911,Z1911⟩,⟨Z2767,Z7150,Z2767,Z2767⟩,⟨Z3794,Z7772,Z3794,Z3794⟩⟩,⟨⟨Z1141,(R Z5811 u102 102),Z1141,Z1141⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6768 u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u124 Z3003 124),(R Z7249 u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩,(R (R (R Z4733 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,(R Z5968 u68 68),Z1201,Z1201⟩,⟨Z2133,(R (R Z6804 u68 68) u88 88),Z2133,Z2133⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R (R Z7287 u82 82) u116 116),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4985 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6194 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,Z6900,Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5141 u14 14) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6531,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R Z7082 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,Z7672,Z3614,Z3614⟩⟩,⟨⟨Z979,Z5458,Z979,Z979⟩,⟨Z1940,(R Z6718 u68 68),Z1940,Z1940⟩,⟨(R u127 Z2847 127),(R Z7178 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3875,(R Z7841 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1291 26),(R Z6027 u68 68),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2151 44),(R Z6822 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3186,(R Z7350 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z5029 u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1493,(R Z6228 u82 82),Z1493,Z1493⟩,⟨Z2354,(R Z6949 u88 88),Z2354,Z2354⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7584,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5173 u14 14) u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z6562,Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R Z7104 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3670,(R Z7727 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z5721 u102 102),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2027,(R Z6737 u68 68),Z2027,Z2027⟩,⟨Z2899,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2899,Z2899⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4894,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u26 Z1307 26),Z6095,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2183 u108 108),(R Z6844 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3215,(R Z7450 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z459,(R (R Z5061 u14 14) u78 78),Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6351 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6981,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5215,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1834 36),Z6616,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2707 49),Z7128,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3756,Z7750,Z3756,Z3756⟩⟩,⟨⟨(R u86 Z1110 86),(R Z5791 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2044,(R (R Z6754 u68 68) u82 82),Z2044,Z2044⟩,⟨(R u113 Z2953 113),(R Z7231 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4238⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4924 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1389,Z6139,Z1389,Z1389⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6867 u68 68),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3237 63),(R Z7511 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5098 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1654 u88 88),(R Z6399 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2504,Z7032,Z2504,Z2504⟩,⟨Z3500,Z7636,Z3500,Z3500⟩⟩,⟨⟨Z960,(R Z5282 u102 102),Z960,Z960⟩,⟨(R Z1920 u102 102),Z6660,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2783 86),Z7156,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3814,(R Z7794 u116 116),Z3814,Z3814⟩⟩,⟨⟨Z1168,Z5832,Z1168,Z1168⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6776 u68 68) u116 116),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7255 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4742 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1236 26),(R Z5992 u68 68),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2137 44),(R Z6808 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,(R (R Z5003 u76 76) u102 102),Z353,Z353⟩,⟨Z1465,(R Z6202 u82 82),Z1465,Z1465⟩,⟨Z2339,(R Z6904 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R (R Z7549 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5145 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6539,Z1765,Z1765⟩,⟨Z2541,(R Z7086 u88 88),Z2541,Z2541⟩,⟨Z3618,Z7687,Z3618,Z3618⟩⟩,⟨⟨Z983,(R Z5477 u102 102),Z983,Z983⟩,⟨Z1944,(R Z6722 u68 68),Z1944,Z1944⟩,⟨Z2855,(R Z7186 u82 82),Z2855,Z2855⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z4858,Z88,Z88⟩,⟨(R u26 Z1295 26),Z6062,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2155,(R Z6829 u68 68),Z2155,Z2155⟩,⟨Z3197,Z7379,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R Z5038 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,Z6242,Z1497,Z1497⟩,⟨Z2362,(R (R Z6956 u88 88) u116 116),Z2362,Z2362⟩,⟨(R u127 Z3299 127),Z7589,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5178 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1822 36),Z6568,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2597 49),Z7108,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3688,(R Z7731 u116 116),Z3688,Z3688⟩⟩,⟨⟨(R Z1044 u22 22),Z5732,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z2031 36),(R Z6741 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2909 u88 88),(R Z7216 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4906 u14 14) u76 76) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R Z6103 u82 82),Z1355,Z1355⟩,⟨Z2187,(R Z6848 u68 68),Z2187,Z2187⟩,⟨Z3220,(R Z7489 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5066 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,Z7616,Z3397,Z3397⟩⟩,⟨⟨Z917,Z5236,Z917,Z917⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6624,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2732 113),Z7133,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3763,Z7755,Z3763,Z3763⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5797 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2048 36),(R (R Z6758 u68 68) u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2961,(R Z7237 u82 82),Z2961,Z2961⟩,Z4482⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z4931 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1394,Z6148,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6879 u68 68),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3244 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,(R (R (R Z5118 u14 14) u78 78) u102 102),Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R Z7040 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3519,Z7643,Z3519,Z3519⟩⟩,⟨⟨Z965,Z5294,Z965,Z965⟩,⟨Z1927,(R Z6691 u116 116),Z1927,Z1927⟩,⟨(R u86 Z2794 86),Z7161,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3830,Z7801,Z3830,Z3830⟩⟩,⟨⟨(R Z1177 u88 88),Z5853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,(R Z6784 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4751 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24724 ok24724)
