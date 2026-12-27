import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s37712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 1044912086612508684) (lf 90117)) (node (lf 31338833174537) (lf 774698303698042896) (lf 909830486607085628) (lf 31338833174537)) (node (lf 1810573) (lf 9150512907644345892928) (lf 1810573) (lf 1810573)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 945866977925742612) (lf 7453250302387237781643)) (node (lf 4362412049) (lf 1008892084880736284) (lf 990902975944425546) (lf 4362412049)) (node (lf 64327135043605) (lf 860288693024784392) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 120959097798748) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1080971123422527516) (lf 91267250618406) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 864791188308672552) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 107758515421204) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 7305739390291907379208) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 954870335600754742) (lf 990889782341763122) (lf 270359)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 1004403883919212594) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 8117315066942334484492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3359055) (lf 990885382684229652) (lf 1597587)) (node (lf 102816082649227) (lf 7084324422609508073488) (lf 7969885260326791331908) (lf 102816082649227)) (node (lf 1974479) (lf 9298239982621621616704) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 1044943978019749958) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3539321) (lf 120954064437268) (lf 10537279629)) (node (lf 133603213631667) (lf 8855274910680699322396) (lf 118755041312856) (lf 133603213631667)) (node (lf 47834326425623) (lf 74774039224328) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 6936606350433440595976) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 116553870016547) (lf 7969876238833885413418) (lf 14429905047)) (node (lf 68723570860077) (lf 981890277923356712) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 127550328922132) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 7305793433487435923464) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 927848738507571264) (lf 882806689282687032) (lf 1564823)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 122607492759602) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 801717706734059532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 882806686598234132) (lf 4764803079)) (node (lf 12684992683) (lf 7084387473004291375120) (lf 8560262135479863541828) (lf 12684992683)) (node (lf 102158438020455122562727954) (lf 8265123246295321624660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 111057922941002) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 13086556195) (lf 8560118003799113007142) (lf 13892722831)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 882810539720867852) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 945830694041583624) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6107144219) (lf 878301994438541356) (lf 93466273873962) (lf 6107144219)) (node (lf 139100906021021) (lf 1135023662652096552) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733455517) (lf 1004410480183771174) (lf 121510733455517) (lf 121510733455517)) (node (lf 1827007) (lf 7969939270536971042824) (lf 1827007) (lf 1827007))) (node (node (lf 1319057) (lf 963886881576763476) (lf 8560235107285029503032) (lf 1319057)) (node (lf 4765294601) (lf 8265105211006091182126) (lf 4765294601) (lf 4765294601)) (node (lf 16040927463) (lf 122607895412792) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 7969840193544191967244) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 103361341259796) (lf 9731907719)) (node (lf 3154485289) (lf 8265123208911926280208) (lf 972886378411655238) (lf 3154485289)) (node (lf 48933972369429) (lf 9298239996915272777818) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 990910678095855704) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 981891930814890000) (lf 7969885243834116915238) (lf 720655664502898824)) (node (lf 12953526455) (lf 963864884028997672) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 122604942622732) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 7231889363602151653384) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 878301994572759086) (lf 7969876243231931924530) (lf 51129237020685)) (node (lf 516143) (lf 7822203208151649861676) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 860288695306485802) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 846753699786293260) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628003266567) (lf 1117015865977405536) (lf 8117450201319434911804) (lf 56628003266567)) (node (lf 12175328519692063694914) (lf 9150593966940080570422) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642281) (lf 1044940129527726140) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 891789699281633292) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 828753594659684372) (lf 155659)) (node (lf 7046897705) (lf 864770297587630096) (lf 945859283626115132) (lf 7046897705)) (node (lf 61028197556295) (lf 9150539929242110165056) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 107764958199876) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3178869) (lf 111057922768916) (lf 24740957921293)) (node (lf 11216124835161132335144) (lf 7084324429206577840156) (lf 8117540285406610391122) (lf 11216124835161132335144)) (node (lf 121510599237829) (lf 882810539452432392) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 127550597431391) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243039678521843716) (lf 94562496643112) (lf 7305739408983605051434) (lf 1243039678521843716)) (node (lf 138001260109979) (lf 1080963973643681832) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 111063492804628) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 8560117987306438590472) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188431) (lf 1080971125167358006) (lf 7231970454783723536440) (lf 188431)) (node (lf 680003) (lf 8043735273822407524396) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1004411580500721714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 6789167508031340363788) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 828760191729549332) (lf 1409359877)) (node (lf 1053944578930204810) (lf 8264916043329066860560) (lf 891820486144081988) (lf 1053944578930204810)) (node (lf 1974497) (lf 9298113889528636407886) (lf 1974497) (lf 1974497)) (node (lf 7449927727) (lf 108859436556358) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988677) (lf 3391869) (lf 6789167522324991524902) (lf 11610988677)) (node (lf 1515699) (lf 7822284264148849655836) (lf 127551134335080) (lf 1515699)) (node (lf 103367511432038939215052822) (lf 122604674252808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 7969624018563054534664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416458889) (lf 117653516083240) (lf 882798993238163498) (lf 12416458889)) (node (lf 68723839311901) (lf 1135012667535654952) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 14966161428) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 8117450172732132589576) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1008913531800387648) (lf 7969885253729721565240) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 7084369475098456277038) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 882810542673657912) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 7305739392490930634764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 972878680487821332) (lf 11208302727)) (node (lf 103365704237196) (lf 7896071233846752313360) (lf 990899677409542212) (lf 103365704237196)) (node (lf 133605361361107) (lf 9298167936022699835476) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 122609103437898) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892968591) (lf 138551552344099) (lf 7305757421183091310630) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 909832137485139980) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302006923448) (lf 74774038609928) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550643867) (lf 878307491996762156) (lf 828760195219259442) (lf 12550643867)) (node (lf 106115557073053) (lf 1135024762163740712) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218709) (lf 1004421475300212774) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067569) (lf 8560262102494514708488) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 1117009268907638868) (lf 8560262128882793775160) (lf 15100813457)) (node (lf 7047159877) (lf 9150593962542034059310) (lf 7047159877) (lf 7047159877)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 846753703544717324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 945863679390810132) (lf 1006739467)) (node (lf 4362461225) (lf 9298167898639304491024) (lf 990900777458040902) (lf 4362461225)) (node (lf 64327135158341) (lf 9298276029010826690656) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867109) (lf 118754504335448) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 1135014318145765392) (lf 7969903258232626429990) (lf 5570207763)) (node (lf 2039993) (lf 1116987273641295912) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 105014500835348) (lf 16711950553) (lf 16711950553)) (node (lf 9298289549712696230074) (lf 6789203534629336137736) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 878307492130979886) (lf 882803391284674610) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 7084369473998944649260) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 972854491231715340) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120682653817520134) (lf 1135043458626453624) (lf 7453376421863937851452) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 7896071256936496496698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 105015977869372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 8117477196528920117260) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 945847186716147732) (lf 1138821)) (node (lf 32438747504683) (lf 981863889644093456) (lf 972880881390387260) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 9150548936441364922432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930605) (lf 107759924928580) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997285959254020) (lf 3342709) (lf 1044950569250865172) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 7084333436405832597532) (lf 990907373990936658) (lf 11289920813158002606098)) (node (lf 120960574963908) (lf 1004413776705437704) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130775) (lf 127551134302303) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 107214061027368) (lf 828755797172748330) (lf 1237139)) (node (lf 9224227824150620029082) (lf 954865381221548072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 122609640030228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 7305757404690416893960) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319055) (lf 927848738104918074) (lf 8560136028093227171896) (lf 1319055)) (node (lf 1728707) (lf 9298113870836938735660) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 972882534818578482) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 765688909715030028) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 909824986230177812) (lf 4630683653)) (node (lf 3020251149) (lf 7084333429808762830864) (lf 909834884116725828) (lf 3020251149)) (node (lf 131956429406352) (lf 9298140911126400680014) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194319) (lf 972888583004946506) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3539325) (lf 801732000385220646) (lf 3154255887)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 860278797688422412) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 630578722407284744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165808402568) (lf 131948911853603) (lf 7969903260431649685546) (lf 101165808402568)) (node (lf 106115557187757) (lf 1080977167783411752) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839366271999406669852) (lf 14966226964) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056431) (lf 7969885227341442498568) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 954876383787122766) (lf 891813889074315320) (lf 6509830173)) (node (lf 118211393151111) (lf 7600923345159537033262) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 909828286174543928) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8117396131735627300876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 101162854842388) (lf 11208417415)) (node (lf 7449468971) (lf 9150449830861283524624) (lf 107759925035076) (lf 7449468971)) (node (lf 8929206034056162730178) (lf 9298140915524447191126) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541480) (lf 1004423677276291154) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 846767996659007526) (lf 1140957193)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1004418175020449804) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 6936723444023752441864) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 1008913530458210348) (lf 7453331380370105925682) (lf 12550627467)) (node (lf 16980091053) (lf 1135026961187029032) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1044957720237375526) (lf 16980353237) (lf 16980353237)) (node (lf 8658034785) (lf 990866692060708872) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1080981571400237142) (lf 990893080339775544) (lf 417827)) (node (lf 1477237858288320580) (lf 9297996782744185028662) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15503777959) (lf 909832140706365500) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 7969876222341210996748) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597722763) (lf 3260777) (lf 107759387836436) (lf 9597722763)) (node (lf 7583834159) (lf 783712100156768284) (lf 7969939306820854759498) (lf 7583834159)) (node (lf 64327672078421) (lf 860264503768612872) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250681444) (lf 118755041206360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 8560235097389424853030) (lf 5570453523)) (node (lf 33539064487963) (lf 864786790262095912) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626206978123) (lf 122606955347988) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 7748434226463977652232) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 981891932828155950) (lf 891810590539431986) (lf 103914654638221)) (node (lf 8657575993) (lf 9150404810258172526636) (lf 8657575993) (lf 8657575993)) (node (lf 12987084341976450695200) (lf 972882534281707562) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 76973598736396) (lf 3162371) (lf 3162371))) (node (node (lf 100067236438150) (lf 6862891436130552741904) (lf 8560181066288524214332) (lf 100067236438150)) (node (lf 1663173) (lf 9298023806540972556346) (lf 1663173) (lf 1663173)) (node (lf 131957033582820) (lf 909834889686761540) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375425) (lf 945832895347048460) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 801734195516096532) (lf 1204359)) (node (lf 96218878664843) (lf 1134986279256391696) (lf 1044938474891575356) (lf 96218878664843)) (node (lf 16040714439) (lf 8855446067257749012544) (lf 16040714439) (lf 16040714439)) (node (lf 13429788191944845590572) (lf 1004421477447696454) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3424633) (lf 118754504278036) (lf 10537246859)) (node (lf 16308953267) (lf 9150404801462079504412) (lf 990910672525819992) (lf 16308953267)) (node (lf 65426915254355) (lf 1004423672310235144) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 14966227052) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 105557411561507) (lf 8560136020396645777450) (lf 12282159251)) (node (lf 35738222026797) (lf 1135009369000722472) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 120959097602068) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 8117414143935113560072) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 7748515317645549535288) (lf 1269903)) (node (lf 11953940565910645915652) (lf 8265123224305089069100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 1004423675128807474) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7748434228663000907788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3473751) (lf 1044932977064558612) (lf 1155205)) (node (lf 4094009357) (lf 9150368766067990708240) (lf 8560235113882099269700) (lf 4094009357)) (node (lf 50033483997203) (lf 8265105231896812109908) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3441023) (lf 7305739406784581795878) (lf 5301985295)) (node (lf 65424767508519) (lf 8043735265026314502172) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 860288693293219852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 846751500763037704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320429704) (lf 136347495456808) (lf 990885383758381098) (lf 972878685320429704)) (node (lf 12685107357) (lf 981901273039798312) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218715) (lf 860288695038050342) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 891787500795248648) (lf 2023647) (lf 2023647))) (node (node (lf 1319069) (lf 1080977173353726030) (lf 8560199078488010473528) (lf 1319069)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1004421476508172344) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 7231970430594467725324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3473761) (lf 945859281344233492) (lf 1122313)) (node (lf 855780147877691534) (lf 9298113855443775946768) (lf 8560235114981610897478) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 9298276023513268551766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 122609640243282) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 878307490117713936) (lf 7969876236634862157862) (lf 9731956873)) (node (lf 66524816023593) (lf 837764092583575592) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509781) (lf 1004423672578670604) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980599019) (lf 747672312182259720) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1116999921515298860) (lf 846774593728774194) (lf 1286173)) (node (lf 1564735) (lf 1117024657037197352) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 105014501474342) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 74774576201736) (lf 8657838145) (lf 8657838145))) (node (node (lf 15302230148) (lf 1080983770423492698) (lf 101162855268408) (lf 15302230148)) (node (lf 1477237858288304136) (lf 8855301946572114755638) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 8121032807) (lf 1004418178241675324) (lf 8121032807) (lf 8121032807)) (node (lf 3326259) (lf 882782500563746828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624270987) (lf 3260781) (lf 990900775847247892) (lf 13624270987)) (node (lf 7583670313) (lf 927827290380107804) (lf 8117540281008563880010) (lf 7583670313)) (node (lf 64327403610133) (lf 860278797419986952) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250566740) (lf 120959097733212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 990883184735125542) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1080959575597105192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 122607894986772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 801715507710803976) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414157133615939724) (lf 1135014320159031342) (lf 972875383295377458) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 7822284272944942678060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101272225) (lf 122606955888682) (lf 15101272225) (lf 15101272225)) (node (lf 3227907) (lf 7231871351402665394188) (lf 3227907) (lf 3227907))) (node (node (lf 1035927981531652230) (lf 8264843985735028801552) (lf 7969903270327254335548) (lf 1035927981531652230)) (node (lf 13624713357) (lf 9150666026733141884986) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 945863680263340100) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 972854493111320588) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 1044912087149379596) (lf 155653)) (node (lf 57728185999399) (lf 783705503087001616) (lf 8117513251714218213436) (lf 57728185999399)) (node (lf 14832672909) (lf 9298086860234290741312) (lf 14832672909) (lf 14832672909)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3457393) (lf 972888576092618772) (lf 1155085)) (node (lf 7583834153) (lf 1080949679992406044) (lf 990902976481296458) (lf 7583834153)) (node (lf 121510599237843) (lf 1004403881100640264) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 120954064461916) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843730) (lf 1116999920441557020) (lf 801734199945347114) (lf 1243039678521843730)) (node (lf 138001394393259) (lf 954863182198259752) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 122608700391444) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 7453313342881852227592) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 963877534855512118) (lf 1044932977333436466) (lf 270351)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873778601320824964) (lf 3408207) (lf 1044928579017981972) (lf 873778601320824964)) (node (lf 837765199746654346) (lf 7822194185559232315408) (lf 8117459212916736180292) (lf 837765199746654346)) (node (lf 1695889) (lf 9298276011418640646208) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 1044957722384859206) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021453) (lf 3187075) (lf 127550597431316) (lf 11611021453)) (node (lf 133602945163411) (lf 9150422815860589019164) (lf 1044956067077619804) (lf 133602945163411)) (node (lf 103367511432038939215151174) (lf 122604674187272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393785) (lf 7231754255613330292744) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416376969) (lf 116553870237736) (lf 8117450191423830261802) (lf 12416376969)) (node (lf 68723570860061) (lf 1008911876090232872) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 127558314950676) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 7453367386077380771848) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 954870336271843392) (lf 882806689819557944) (lf 1826967)) (node (lf 5839118407) (lf 9150666019036560490540) (lf 5839118407) (lf 5839118407)) (node (lf 7315726437) (lf 105015306780722) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 801717707270930444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 891813885987192852) (lf 4765048839)) (node (lf 11611234445) (lf 9297996761853464100880) (lf 972885278900027460) (lf 11611234445)) (node (lf 120410953392339) (lf 9298140914424935563348) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 122609103372362) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 107215269134371) (lf 828753598149492774) (lf 11745222795)) (node (lf 101717107859607) (lf 9298122869240100470812) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 882782499154460684) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186360) (lf 972852292208459784) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107389979) (lf 878304193461829676) (lf 7453313365971596410930) (lf 6107389979)) (node (lf 12953559213) (lf 1008923970718318632) (lf 12953559213) (lf 12953559213)) (node (lf 16980353243) (lf 1004411579695415334) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 8117513223126915891208) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1581217) (lf 981901280086278228) (lf 945857084065988664) (lf 1581217)) (node (lf 7047159879) (lf 9150548926545760272430) (lf 7047159879) (lf 7047159879)) (node (lf 16577798375) (lf 105015709433912) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 8117414146134136815628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9731907717) (lf 3228003) (lf 103361878130708) (lf 9731907717)) (node (lf 4362461229) (lf 9298140877041540218896) (lf 972886378948526150) (lf 4362461229)) (node (lf 51132995625029) (lf 9298276025712291807322) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 990910671653404760) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 8560181054193896308774) (lf 1204243)) (node (lf 16711622839) (lf 981879282806915112) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 105012756643852) (lf 136904298930389) (lf 136904298930389)) (node (lf 16846250203) (lf 7305676339897124077576) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 878304193596047406) (lf 8117450195821876772914) (lf 51131384569877)) (node (lf 1581247) (lf 7895990184446622285868) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 860290894329774122) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 882782497342128140) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540137479) (lf 1135030264486920288) (lf 8560172059089269456956) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 9150666024534118629430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161833) (lf 1044957721713770556) (lf 7584161833) (lf 7584161833)) (node (lf 3359035) (lf 891789699818504204) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 846767993437601812) (lf 286739)) (node (lf 7046766601) (lf 927820693310341136) (lf 8117540273311982485564) (lf 7046766601)) (node (lf 43435743043599) (lf 9298113881832055013440) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126030764498567338) (lf 107759388057668) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 80999653353768227677749252) (lf 3228021) (lf 111058459639828) (lf 80999653353768227677749252)) (node (lf 11216124825265393434640) (lf 7822194192156302082076) (lf 8560262143176444936274) (lf 11216124825265393434640)) (node (lf 990910679573217476) (lf 1004410478170505224) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 127558314983528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 107213926793256) (lf 7453313361573549899818) (lf 1237015)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 111057050353684) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 828737105475076104) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 7305757431078695960632) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1004413779524010034) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 6936741460621285212172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 846774590507466772) (lf 4630585349)) (node (lf 1053944579064422538) (lf 8855211853688846254096) (lf 7969903274725300846660) (lf 1053944579064422538)) (node (lf 1843345) (lf 8265105228598277226574) (lf 1843345) (lf 1843345)) (node (lf 7449731119) (lf 122608835002438) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119757) (lf 3416479) (lf 6789203551122010554406) (lf 11611119757)) (node (lf 1548467) (lf 7896071240443822080028) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 105012755857420) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 8117197971152999383048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942537) (lf 117660831105064) (lf 8560181056392919564330) (lf 14563942537)) (node (lf 68723570745373) (lf 954876376337989672) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057693) (lf 7785144340) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 8560172030501967134728) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 1080971125838446656) (lf 8117459206319666413624) (lf 1318945)) (node (lf 56630151012359) (lf 7084387489496965791790) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315693637) (lf 1004410481391730744) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7453313345080875483148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 990893079265738772) (lf 13355786375)) (node (lf 1433647) (lf 8043645186436697161744) (lf 990899677946413124) (lf 1433647)) (node (lf 120410819158163) (lf 9150666041026793046100) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242088) (lf 972892981051457618) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 7453331373773036159014) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 9150593952646429409308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 909804096918732812) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058409375531192) (lf 74774575480840) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698127515) (lf 954870334929666092) (lf 828760195756130354) (lf 14698127515)) (node (lf 139101174472877) (lf 1008926169741606952) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890928797) (lf 990883183862710310) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 972852293551194120) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 1135023667417153620) (lf 972878681830260792) (lf 15101075617)) (node (lf 5973254153) (lf 9150666020136072118318) (lf 5973254153) (lf 5973254153)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2885787659) (lf 3424613) (lf 972885277557686292) (lf 2885787659)) (node (lf 3154452497) (lf 9150666003643397701648) (lf 1044943972449714246) (lf 3154452497)) (node (lf 46734814781461) (lf 9298276037806919712880) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 122610042896472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570224147) (lf 107212853018652) (lf 8117477210822571278374) (lf 5570224147)) (node (lf 16711688377) (lf 1135001672419213352) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454570708) (lf 91265840758804) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072701) (lf 6936777487219280986120) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 7969885250431186681906) (lf 103914386186381)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 1004411579963850794) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248952513) (lf 990868890009632780) (lf 17248952513) (lf 17248952513))) (node (node (lf 100617059360903) (lf 702640709391581200) (lf 7748524327043827548220) (lf 100617059360903)) (node (lf 14698537163) (lf 8265006138411358617658) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 122608163913788) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309885) (lf 909804097791148044) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1044926379994693652) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1008885487810969616) (lf 8560280145480326545468) (lf 90068884478223274941366282)) (node (lf 12322920488879339913230) (lf 9298122889031309770816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314408036) (lf 122608700784708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997286160605188) (lf 3252619) (lf 115456506216468) (lf 9887652997286160605188)) (node (lf 11289920815357025861650) (lf 8855220867485170778140) (lf 990907374527807570) (lf 11289920815357025861650)) (node (lf 120960776315076) (lf 1004418174752014344) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712130743) (lf 127558315049064) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 100060054863912) (lf 7231970447087142141994) (lf 1237127)) (node (lf 9224227824150619963546) (lf 981886979388424232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 118760074313748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 7453331357280361742344) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564833) (lf 954870335869190202) (lf 846777892263657528) (lf 1564833)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1004421476105519154) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 6936777489418304241676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 945853783786012692) (lf 9463472261)) (node (lf 7315234859) (lf 7822203192758487072784) (lf 909834884653596740) (lf 7315234859)) (node (lf 1728595) (lf 9150593980134220103758) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 972888576562495562) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3359103) (lf 801732000922091558) (lf 5301739535)) (node (lf 31339772796967) (lf 9150449837458353291292) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1004393985764278284) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 747672307484491784) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118757994446984) (lf 131948912074792) (lf 8117477213021594533930) (lf 118757994446984)) (node (lf 106115557187741) (lf 1117005965339246632) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441811996) (lf 860280998456541222) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056415) (lf 8117459179931387346952) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 963883583041880142) (lf 7748542339243313807416) (lf 4362346513)) (node (lf 1035945575865442498) (lf 7822284274044454305838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908965) (lf 945860937456959544) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 8560117989505461846028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 882808885621522452) (lf 13355901063)) (node (lf 7449468967) (lf 9298023783451228373008) (lf 7969903275824812474438) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 8855446079352376918102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 1044957723190165586) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 878301992559493136) (lf 846767997195878438) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 9298275991627431346204) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 972882532268441612) (lf 8120901717) (lf 8120901717)) (node (lf 8255332443) (lf 7231871349203642138632) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 1080958476085461027) (lf 7969840214434912895026) (lf 14698111115)) (node (lf 16980091037) (lf 1080987063388209192) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 105014501408806) (lf 14832803997) (lf 14832803997)) (node (lf 8658034753) (lf 990866692597579784) (lf 8658034753) (lf 8658034753))) (node (node (lf 1417349) (lf 1117010368419266646) (lf 990893080876646456) (lf 1417349)) (node (lf 1477229060987322376) (lf 7822284278442500816950) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 9076870068535266164902) (lf 909830485197799484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227955) (lf 8117450174931155845132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10403029131) (lf 3178861) (lf 107759924707348) (lf 10403029131)) (node (lf 7583686673) (lf 819740897712603164) (lf 8117513259410799607882) (lf 7583686673)) (node (lf 51133264076821) (lf 1004379691844468744) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936103172250681428) (lf 122610042962008) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 945847188998209574) (lf 12013723795)) (node (lf 67623924949035) (lf 954858784151683112) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398212635) (lf 122607492284436) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019261) (lf 7969795155348894924808) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 846764701413228684) (lf 1008913530592428078) (lf 7969903264829696196658) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450662432) (lf 1044957720505810986) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075))) (node (node (lf 126456052433063) (lf 7084252365015470014480) (lf 891816087560699964) (lf 126456052433063)) (node (lf 1810635) (lf 9298113878533520130106) (lf 1810635) (lf 1810635)) (node (lf 136355080093924) (lf 909834883244310596) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408193) (lf 8117540246923703418892) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 828755793682972692) (lf 1597575)) (node (lf 129204361732267) (lf 6420241635954756255760) (lf 1044938475428446268) (lf 129204361732267)) (node (lf 13893165199) (lf 9150593972437638709312) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314358828) (lf 990900782491205702) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988683) (lf 3449251) (lf 118755041148948) (lf 11610988683)) (node (lf 12550824083) (lf 9297978754052024352796) (lf 990910673062690904) (lf 12550824083)) (node (lf 48934106587159) (lf 1044940126038065160) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 630578715964833800) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 105557613084712) (lf 846770195682263082) (lf 14429642899)) (node (lf 35738222026781) (lf 927847081589604392) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 120952655151124) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 8560136001704948105224) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 1080971125435793466) (lf 7969876246530466807864) (lf 1564827)) (node (lf 15369674949) (lf 9298140892434703007788) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 1044940128856637490) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 7969795157547918180364) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3490135) (lf 97863783038996) (lf 1613957)) (node (lf 7315365933) (lf 9297942718657935556624) (lf 945863681135755332) (lf 7315365933)) (node (lf 102158438020456222141603906) (lf 8855401042256591503444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3473791) (lf 7453313359374526644262) (lf 9731956875)) (node (lf 30239992635415) (lf 8265096193911231774748) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1004403881369075724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 882780298318872584) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118759605141640) (lf 136352529055784) (lf 990885384295252010) (lf 118759605141640)) (node (lf 16980091067) (lf 1008922871206674472) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977949) (lf 1004403883113906214) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 7969903241739952013320) (lf 2023615) (lf 2023615))) (node (node (lf 10805813393) (lf 1117005970372755534) (lf 909828287046959160) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 990893079467360312) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 7305757406889440149516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751537157) (lf 3490145) (lf 972880879511109652) (lf 2751537157)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 945864781184254022) (lf 1071961176664260774)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 115461539659858) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520417976457) (lf 927848735286345744) (lf 8560172046994641551398) (lf 88520417976457)) (node (lf 12953526455) (lf 864785690750451752) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 1044957718492545036) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599003) (lf 747672312719130632) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 1135001672419213347) (lf 846774594265645106) (lf 15944730714125)) (node (lf 532543) (lf 1135039055815114792) (lf 532543) (lf 532543)) (node (lf 778331) (lf 91267250511910) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 747674506507747340) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368103) (lf 1117012567442522202) (lf 7305793462074738245692) (lf 1368103)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 972882535489667132) (lf 8121032805) (lf 8121032805)) (node (lf 3359031) (lf 7969885229540465754124) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476885643) (lf 3309933) (lf 1044943972181000212) (lf 11476885643)) (node (lf 4362444817) (lf 954848888546983964) (lf 8560262138778398425162) (lf 4362444817)) (node (lf 64327672045637) (lf 1004393985495842824) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 120953527591004) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 990883185271996454) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1116988373152940072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 105015977410580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 801715508247674888) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282651873420) (lf 878304194132918326) (lf 972875383832248370) (lf 990895282651873420)) (node (lf 9445602264933595545760) (lf 7896071249239915102252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 105014769909802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 3825541159) (lf 8855139796094808195088) (lf 8117477222917199183932) (lf 3825541159)) (node (lf 14832722061) (lf 9298239979323086733370) (lf 14832722061) (lf 14832722061)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 8560280119092047478796) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 76973599457292) (lf 548869)) (node (lf 57727112241161) (lf 819734300642836496) (lf 8560235109484052758588) (lf 57727112241161)) (node (lf 120959836651660) (lf 7896161332227578953792) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846250187) (lf 1044942878508122180) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3482023) (lf 990902974870536212) (lf 15944059559947)) (node (lf 7583637521) (lf 1116978477548240924) (lf 1044946172009840714) (lf 7583637521)) (node (lf 119311307530437) (lf 860290892048072712) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896951) (lf 122610311397468) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243039678052057092) (lf 1135014318951071772) (lf 6936804527508742930474) (lf 1243039678052057092)) (node (lf 102816351084699) (lf 963870381587218472) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 108858027065364) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 7969822176946659196936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 981891933365026870) (lf 1044932977870307378) (lf 221207)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 747674511205515276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3440975) (lf 93465736462356) (lf 1089541)) (node (lf 1053944579064430763) (lf 7895981161854204739600) (lf 8560181070686570725444) (lf 1053944579064430763)) (node (lf 16175079631) (lf 8043735292514105196622) (lf 16175079631) (lf 16175079631)) (node (lf 7449960527) (lf 108858899685446) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 3219847) (lf 127551134302228) (lf 95118293049477)) (node (lf 133603213598867) (lf 9297996768450533867548) (lf 1044956067614490716) (lf 133603213598867)) (node (lf 103366625961301253300994070) (lf 105012488208392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077785) (lf 7305541231908302716936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563860617) (lf 116561319460904) (lf 8560172049193664806954) (lf 14563860617)) (node (lf 35738221912093) (lf 1080969471201902632) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605853) (lf 12818677780) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7748515291257270468616) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 963877535526600768) (lf 7453376419664914595896) (lf 1564815)) (node (lf 6912860231) (lf 9298239971626505338924) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 122607492825138) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 6936804511016068513804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 909828284765110292) (lf 9597689991)) (node (lf 103915460059277) (lf 7600923328666862616592) (lf 972885279436898372) (lf 103915460059277)) (node (lf 133605092925651) (lf 8855446078252865290324) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211053) (lf 111063493148746) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 116561319460899) (lf 828753598686363686) (lf 11745222791)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1004410478438940684) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315055288) (lf 990866690986377224) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 864785690750451747) (lf 7969822200036403380274) (lf 10537361555)) (node (lf 12953559197) (lf 1080981565829988392) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1004413778718703654) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 945830696323792904) (lf 2105473) (lf 2105473))) (node (node (lf 1843361) (lf 1008922877850550356) (lf 945857084602859576) (lf 1843361)) (node (lf 5973270537) (lf 8265123225404600696878) (lf 5973270537) (lf 5973270537)) (node (lf 15638257863) (lf 101162855161912) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 8560136003903971360780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3260771) (lf 891820483057057812) (lf 79174032212100)) (node (lf 3154485265) (lf 8855446040869469945872) (lf 8560280150977884684358) (lf 3154485265)) (node (lf 64327672045651) (lf 9150666047623862812768) (lf 64327672045651) (lf 64327672045651)) (node (lf 1126035163082014898) (lf 1044957723592818776) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1543675923) (lf 1080971122617221136) (lf 891803992932794406) (lf 1543675923)) (node (lf 1581241) (lf 1008900880973791272) (lf 1581241) (lf 1581241)) (node (lf 15101272277) (lf 76973599350796) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 8560054936911655288840) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 864786790262095907) (lf 8560172053591711318066) (lf 51131384569869)) (node (lf 1564859) (lf 8264925065921484406828) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 882810541734133802) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 909804095509004300) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811120685952419553314) (lf 1117024662070427760) (lf 882808888305942588) (lf 88859811120685952419553314)) (node (lf 12175328513094792527882) (lf 7600923351756606799930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032745) (lf 105015977803836) (lf 8121032745) (lf 8121032745)) (node (lf 3391803) (lf 7748542315054057996300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 882796790993436692) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 954842291477217296) (lf 8560262131081817030716) (lf 10920940896786378440712)) (node (lf 61028197556239) (lf 8265105220901695832128) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478765) (lf 122608700719172) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652990688889487364) (lf 3277173) (lf 972892974139195412) (lf 9887652990688889487364)) (node (lf 11216124835160998084624) (lf 8855211860285916020764) (lf 972892976018292818) (lf 11216124835160998084624)) (node (lf 120960776315090) (lf 891817738707189768) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712130803) (lf 127551134302271) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 95660598951971) (lf 7969822195638356869162) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 1135007169977434152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407790235) (lf 122609103093780) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468946140) (lf 828737106011947016) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 7969840217733447778360) (lf 1319067)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 945860937054306354) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 882803388063301652) (lf 1409392645)) (node (lf 1417261) (lf 9150359758868735950864) (lf 8117477227315245695044) (lf 1417261)) (node (lf 1974417) (lf 9298122896727891165262) (lf 1974417) (lf 1974417)) (node (lf 16175194347) (lf 945866985240674378) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 7453286337776762372134) (lf 6346382602072256233604)) (node (lf 1548473) (lf 8043645193033766928412) (lf 1548473) (lf 1548473)) (node (lf 135804250415315) (lf 76972189450252) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 8559919828922833928200) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14564139169) (lf 119859854393384) (lf 891806191956049962) (lf 14564139169)) (node (lf 11658900736126696652828) (lf 963883575726948392) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 68725718556701) (lf 12818743316) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 882780301003620360) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1116999922857476160) (lf 8560181064089500958776) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 8855274920576303972398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1004411580903374904) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 7748461250260765179916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 1044936275599491092) (lf 11208351879)) (node (lf 3154468903) (lf 8265006115321614434320) (lf 1044942872938086468) (lf 3154468903)) (node (lf 133605361377491) (lf 8265123247394833252438) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 990907379560972370) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 107212047712272) (lf 8117414160427787976742) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 1004413776973873164) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 6567788562548890320904) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 963877534184423468) (lf 7231970451485188653106) (lf 12550627475)) (node (lf 139101174472861) (lf 1080983764853276712) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980386013) (lf 1004423674323501094) (lf 16980386013) (lf 16980386013)) (node (lf 8658067521) (lf 972852294088065032) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 981902379597906006) (lf 972878682367131704) (lf 319523)) (node (lf 7046995977) (lf 9298239972726016966702) (lf 7046995977) (lf 7046995977)) (node (lf 16577781959) (lf 1004410481660166204) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 7453367388276404027404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 990899676335603732) (lf 5033271307)) (node (lf 7583686697) (lf 9298239956233342550032) (lf 1044943972986585158) (lf 7583686697)) (node (lf 64327135158293) (lf 105014501302310) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306045013) (lf 118755041148991) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422773267) (lf 878296495806578716) (lf 909818391442309158) (lf 3422773267)) (node (lf 1531963) (lf 819750793317302312) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 122606686879764) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 7231925392399170682888) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 954870335063883822) (lf 8560181060790966075442) (lf 121506572230797)) (node (lf 4362575929) (lf 7896026213243641315372) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517664) (lf 1004413778987139114) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17248821441) (lf 1044912086343385100) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875364007) (lf 6346382602065745772560) (lf 7969885255928744820796) (lf 127005875364007)) (node (lf 14698504331) (lf 8855301948771138011194) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664621465828) (lf 891820491177246788) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326269) (lf 909804098328018956) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 91266713174036) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 1080943082922639376) (lf 990895279363031100) (lf 90068884532266470469812234)) (node (lf 13893198023) (lf 8855419045659984740416) (lf 13893198023) (lf 13893198023)) (node (lf 13429734148749317144620) (lf 1004413780866187334) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940491) (lf 3375481) (lf 990910671452045332) (lf 9731940491)) (node (lf 12550856883) (lf 9297942725255005323292) (lf 1044950570056351826) (lf 12550856883)) (node (lf 1761367) (lf 1004421473286946824) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 12818743404) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 107214597963816) (lf 7969840210036866383914) (lf 1499287)) (node (lf 9224227823600260169882) (lf 1080966172666970152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 118753631862804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104999932092) (lf 7748479262460251439112) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1826977) (lf 963877535123947578) (lf 846777892800528440) (lf 1826977)) (node (lf 6778691653) (lf 8855401020266358947884) (lf 6778691653) (lf 6778691653)) (node (lf 1990887) (lf 990896933328093234) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7231925394598193938444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122437) (lf 3408215) (lf 972875381952888852) (lf 1122437)) (node (lf 59927477723179) (lf 8264925050528321617936) (lf 7969939303522319876164) (lf 59927477723179)) (node (lf 50033618231379) (lf 9298167932724164952142) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1004421477716131914) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3383707) (lf 6936804525309719674918) (lf 5301723147)) (node (lf 31339772796951) (lf 9298023790048298139676) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 801715503818244104) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141654) (lf 131954482479144) (lf 909820590465564714) (lf 118759605141654)) (node (lf 139101174472891) (lf 1135020364117164072) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890978005) (lf 860285396503117862) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056383) (lf 8560181037701221892104) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 981897981551394894) (lf 7969903268128231079992) (lf 6509830161)) (node (lf 963883583311200390) (lf 8265006131814288850990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 1004418177973239864) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 828739304498331660) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 891816085010481172) (lf 13356032135)) (node (lf 96218744414351) (lf 8265096187314162008080) (lf 7969939304621831503942) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 9298167937122211463254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 115461539594322) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 878304191582781456) (lf 7453367402570055188518) (lf 79724190736521)) (node (lf 66524816023607) (lf 783720896249823272) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1004421473555382284) (lf 8120967257) (lf 8120967257)) (node (lf 8255135803) (lf 7969741112153366380552) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1080958476085649452) (lf 8117414167024857743410) (lf 14698373275)) (node (lf 139100905906333) (lf 1117015860944044072) (lf 139100905906333) (lf 139100905906333)) (node (lf 16980353181) (lf 91266713640998) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 1044909887589253128) (lf 8657969249) (lf 8657969249))) (node (node (lf 1876141) (lf 1135024766928781398) (lf 1044936275868319800) (lf 1876141)) (node (lf 12101532535097922191368) (lf 7896071254737473241142) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1908841) (lf 1004413780195098684) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 8560172032700990390284) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476770955) (lf 3195245) (lf 909835981346619412) (lf 11476770955)) (node (lf 4362444841) (lf 837755296490520604) (lf 945866979670638666) (lf 4362444841)) (node (lf 64327403610181) (lf 74773166194696) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272316500) (lf 1044956072647655516) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 8560262118987189125158) (lf 14161207443)) (node (lf 94902964506261946789871642) (lf 963865983540641832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072694859) (lf 105015708942356) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 8117369107938839773192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990879889489084556) (lf 1080971124630487086) (lf 909824989048946738) (lf 990879889489084556)) (node (lf 141300197728441) (lf 8855274919476792344620) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101305049) (lf 105014769844266) (lf 15101305049) (lf 15101305049)) (node (lf 3195139) (lf 6567788564747913576460) (lf 3195139) (lf 3195139))) (node (node (lf 126455515504774) (lf 7822122127965194256400) (lf 891816088097570876) (lf 126455515504774)) (node (lf 1663117) (lf 9298140900131284402234) (lf 1663117) (lf 1663117)) (node (lf 136355549880550) (lf 1004413780731969604) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440961) (lf 8560262104693537964044) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 882798990016725012) (lf 1204363)) (node (lf 102815948431499) (lf 6715389541134645952528) (lf 103361878523964) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 990900776048754758) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 3473785) (lf 1044956066809085972) (lf 9731940485)) (node (lf 16308986035) (lf 7822257242551085383708) (lf 1044953868054364248) (lf 16308986035)) (node (lf 48934106488855) (lf 1044957718224109576) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 6567671468958578475016) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 107215269134376) (lf 846770196219133994) (lf 12282159239)) (node (lf 68723839311931) (lf 954868679756480552) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 122610311200788) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 846751503984590856) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 1116999922454822970) (lf 8117450199120411656248) (lf 1826971)) (node (lf 14295801989) (lf 8855446056262632734764) (lf 14295801989) (lf 14295801989)) (node (lf 1990851) (lf 1044957721042681906) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 8117369110137863028748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539287) (lf 97864319909908) (lf 1105927)) (node (lf 7315234829) (lf 7084369458605781860368) (lf 945863681672626244) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 9150548947436481200212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3506559) (lf 7969822193439333613606) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 860290892316508172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 891787497707831304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 138551552344104) (lf 1044928579286925354) (lf 1269787)) (node (lf 103916399599773) (lf 1080980466318344232) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832853205) (lf 860290894061338662) (lf 14832853205) (lf 14832853205)) (node (lf 1958111) (lf 8560199052099731406856) (lf 1958111) (lf 1958111))) (node (node (lf 12953329821) (lf 1135020368882270286) (lf 909828287583830072) (lf 12953329821)) (node (lf 5973270597) (lf 8265096203806836424750) (lf 5973270597) (lf 5973270597)) (node (lf 7047274535) (lf 1044936275599810616) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 7453331359479384997900) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 990895278289027092) (lf 2751602697)) (node (lf 1071961176664260750) (lf 8855401004873196158992) (lf 8117540278809540624454) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 9150593986731289870426) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 115456506323026) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 954870333050617872) (lf 882796793678037030) (lf 9731940489)) (node (lf 1515703) (lf 927836086473162792) (lf 1515703) (lf 1515703)) (node (lf 14564384981) (lf 105012756578316) (lf 14564384981) (lf 14564384981)) (node (lf 16980598971) (lf 6789167505832317108232) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1135001672419401772) (lf 7305793456577180106802) (lf 18143888187405)) (node (lf 516155) (lf 1135043453861691432) (lf 516155) (lf 516155)) (node (lf 778327) (lf 122606687518758) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 801717702841499660) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724216359) (lf 1135026965952036954) (lf 7453367414664683094076) (lf 30239724216359)) (node (lf 58829979639883) (lf 9298023804341949300790) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047258153) (lf 990896933999181884) (lf 7047258153) (lf 7047258153)) (node (lf 3424567) (lf 8117459182130410602508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 108858899480596) (lf 13624369291)) (node (lf 7583834157) (lf 963856087935942684) (lf 972888577434910794) (lf 7583834157)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 122610311331932) (lf 8121147507) (lf 8121147507))) (node (node (lf 945853788618670227) (lf 981891931620196380) (lf 1044926380263669798) (lf 945853788618670227)) (node (lf 103916399648939) (lf 1135002771930857512) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 122608163454996) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 6936804508817045258248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224588) (lf 878307492667850806) (lf 8560280139982768406578) (lf 990895282853224588)) (node (lf 1153027620231151776) (lf 8043645201829859950636) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 93466273767466) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 7748380185467472363532) (lf 3260675) (lf 3260675))) (node (node (lf 2751782921) (lf 9150287701274697891856) (lf 8560199080687033729084) (lf 2751782921)) (node (lf 1810629) (lf 9298276008120105762874) (lf 1810629) (lf 1810629)) (node (lf 7315742763) (lf 972885278027612228) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 990868891083964428) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 801731996492808212) (lf 90119)) (node (lf 3825541129) (lf 837748699420753936) (lf 945859283089244220) (lf 3825541129)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1044957722250641476) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 3506545) (lf 1044946171204288532) (lf 15944059559941)) (node (lf 7583834129) (lf 1134992876326158364) (lf 111058459918410) (lf 7583834129)) (node (lf 121510330785989) (lf 1004406080123928584) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798679) (lf 127550597431359) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 94560953106467) (lf 7231952432688632627242) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 1008906378532012072) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 122608834625556) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 8117396129536604045320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1008913531129298998) (lf 97864320385074) (lf 221199)) (node (lf 614467) (lf 8855364991469339918380) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 747674511742386188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3457359) (lf 93466273333268) (lf 872488965)) (node (lf 1053937981860438154) (lf 8043555114444149587984) (lf 891820485607211076) (lf 1053937981860438154)) (node (lf 16174932113) (lf 8265096221399022469198) (lf 16174932113) (lf 16174932113)) (node (lf 7449927759) (lf 122608834936902) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 3375485) (lf 7785512980) (lf 10537246853)) (node (lf 1089973376620322962) (lf 7600923335263932383260) (lf 120954064568412) (lf 1089973376620322962)) (node (lf 103367511432038939215151126) (lf 74774576095240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 7453115184498247565320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139159) (lf 117653515862051) (lf 882798992701292586) (lf 14564139159)) (node (lf 68723839311917) (lf 1116998268757737512) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 7248535572) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 7969876220142187741192) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 981891934036115520) (lf 7748524324844804292664) (lf 1826959)) (node (lf 5302181895) (lf 9298276000423524368428) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 860290895269298232) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7231952416195958210572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 945857082320945172) (lf 10134560903)) (node (lf 12684992653) (lf 7822284257551779889168) (lf 8560280149878373056580) (lf 12684992653)) (node (lf 118211795902611) (lf 9150593983432754987092) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211049) (lf 111058459811914) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706439) (lf 136352529055779) (lf 7231970444888118886438) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 9150566931048665137180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1004411577950584844) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531562716496056) (lf 1044909887320129544) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10537361547) (lf 864785690951942188) (lf 8560118010396182773810) (lf 10537361547)) (node (lf 16980123837) (lf 1117010363385823272) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1004418176765280294) (lf 15101305045) (lf 15101305045)) (node (lf 8658067577) (lf 8117540244724680163336) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329809) (lf 1080980471888609364) (lf 8117540271112959230008) (lf 12953329809)) (node (lf 7047012361) (lf 8855446057362144362542) (lf 7047012361) (lf 7047012361)) (node (lf 15638257831) (lf 122607895478328) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 846753703007846412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3309923) (lf 909834881834975252) (lf 1138699)) (node (lf 7583686701) (lf 9150593946049359642640) (lf 990900776921169990) (lf 7583686701)) (node (lf 51132995624981) (lf 9298240000213807661152) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 118760074477656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1116999919636250640) (lf 7748542329347709157414) (lf 3422724115)) (node (lf 16711688377) (lf 1080958476085461032) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 122604942688268) (lf 16711885013) (lf 16711885013)) (node (lf 16846119099) (lf 765686710691774472) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 864786790463569966) (lf 882803390747803698) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 945832893064839180) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 882808888842813500) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 7822284280641524072506) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807751488355205487820840) (lf 122608163848252) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 909818389160312852) (lf 1106053)) (node (lf 1400875) (lf 963849490866176016) (lf 972880880853516348) (lf 1400875)) (node (lf 12322848423038629232654) (lf 8855401031261475225664) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930661) (lf 107764958265412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997286160605194) (lf 3309941) (lf 990907372917112852) (lf 9887652997286160605194)) (node (lf 1466419) (lf 6862972507520915324956) (lf 8560280157574954451026) (lf 1466419)) (node (lf 118761551708356) (lf 1004411577682149384) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712130791) (lf 127556167565416) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 95662008287272) (lf 8560118005998136262698) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 864793387331960872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 115455096930324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468946108) (lf 7231970428395444469768) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1319063) (lf 878307492936286266) (lf 8117414170323392626744) (lf 1319063)) (node (lf 1663171) (lf 9150539918246993887276) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1004418177570586674) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8560054939110678544396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 891810587452260372) (lf 4630618117)) (node (lf 4094009387) (lf 9297933711458680799248) (lf 8560199085085080240196) (lf 4094009387)) (node (lf 16175079569) (lf 8265123242996786741326) (lf 16175079569) (lf 16175079569)) (node (lf 16175194343) (lf 945866978798223434) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3506557) (lf 8560090982201348735014) (lf 1171471)) (node (lf 12617973938) (lf 8265006121918684200988) (lf 12617973938) (lf 12617973938)) (node (lf 119311441748119) (lf 122604941901836) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 630578721870413832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139145) (lf 123158389325864) (lf 891806192492920874) (lf 14564139145)) (node (lf 12953559227) (lf 1008919572671741992) (lf 12953559227) (lf 12953559227)) (node (lf 12839492374438441861204) (lf 7785406484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 882780301540491272) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 1135014321366990912) (lf 891813888537444408) (lf 4362346525)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418583777348) (lf 909832140437930040) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3440927) (lf 7969822179145682452492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 101162317971476) (lf 13355835527)) (node (lf 3154468879) (lf 8855301925681393827856) (lf 1044942873474957380) (lf 3154468879)) (node (lf 120410953375891) (lf 9150566962934502342742) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952553) (lf 990907373118521426) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973581) (lf 774698305241579536) (lf 8560136018197622521894) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 9150666010240467468316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 945860934504169484) (lf 6510288981) (lf 6510288981)) (node (lf 8389615707) (lf 6789149491433807593480) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 981891932693938220) (lf 7305757427780161077298) (lf 14698111123)) (node (lf 12684992669) (lf 1117012562409111592) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1044940128051331110) (lf 15101304989) (lf 15101304989)) (node (lf 8658034801) (lf 8560280116893024223240) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1008923977362178134) (lf 8560280143281303289912) (lf 352291)) (node (lf 7047159817) (lf 7084387493895012302902) (lf 7047159817) (lf 7047159817)) (node (lf 16577781927) (lf 1004411581171810364) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 7748515293456293724172) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033517067) (lf 3228009) (lf 1044942872669356052) (lf 5033517067)) (node (lf 4362461201) (lf 774704900767809564) (lf 108859436662854) (lf 4362461201)) (node (lf 51133264076869) (lf 14966161471) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582389332) (lf 118760074543192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 878297595318222876) (lf 909818391979180070) (lf 5570256915)) (node (lf 33539064487979) (lf 837765192095219752) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 105014769303572) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 7305712368694143107080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730843) (lf 963877534318641198) (lf 891810590002561074) (lf 121508719730843)) (node (lf 4362543137) (lf 8855256905078282829868) (lf 4362543137) (lf 4362543137)) (node (lf 106390194929471084095537184) (lf 945860936517435434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9482761497348356702400) (lf 76973061865484) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 127005875298439) (lf 6420169578360718196752) (lf 8117459208518689669180) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 8117513225325939146764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 91267250044948) (lf 1138823)) (node (lf 102816082665643) (lf 1116971880478474256) (lf 990895279899902012) (lf 102816082665643)) (node (lf 16040714443) (lf 9298140903429819285568) (lf 16040714443) (lf 16040714443)) (node (lf 13429788193594314407980) (lf 1004418178912763974) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049483) (lf 3408249) (lf 1044953867785797652) (lf 95118293049483)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 8560280160873489334360) (lf 12282388627)) (node (lf 48934106587207) (lf 990866691188293640) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 7785513055) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 107214866432040) (lf 8117414162626811232298) (lf 1761431)) (node (lf 1548349) (lf 1116994970222805032) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 122610042732564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468700348) (lf 7969840191345168711688) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1269911) (lf 981891933633462330) (lf 7305793459875714990136) (lf 1269911)) (node (lf 5704818693) (lf 9150548925446248644652) (lf 5704818693) (lf 5704818693)) (node (lf 1892547) (lf 990889780932476978) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7453286323483111211020) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 990889780730806292) (lf 13221568645)) (node (lf 59926403964941) (lf 8855220860888101011472) (lf 8117513256112264724548) (lf 59926403964941)) (node (lf 63228026200147) (lf 8043744303011894837332) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943791) (lf 990902981514461258) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3408255) (lf 7231952430489609371686) (lf 5301723143)) (node (lf 65424767508531) (lf 9298086840443081441308) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 1004400582834143244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 828737101985120264) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118759605059720) (lf 136347495235619) (lf 909820591002435626) (lf 118759605059720)) (node (lf 12685107373) (lf 963886874261880872) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1004400584578973734) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 891787500258377736) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 1008919579315667022) (lf 8117477220718175928376) (lf 6510092321)) (node (lf 1035941177349128326) (lf 8855301942174068244526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 972882535221231672) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 828739305035202572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 909830483788398612) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 8855391997673941401616) (lf 8117513257211776352326) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 9150666042126304673878) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 115455969452114) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 864770297789153296) (lf 7748515307749944885286) (lf 9731956877)) (node (lf 66524279136297) (lf 819749693805658152) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498068) (lf 990868890211549196) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599027) (lf 8560036922513145774088) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1080971124496269356) (lf 8560136024794692288562) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 1135030259721961512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976811344028) (lf 122606687453222) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969217) (lf 1044909888126124040) (lf 8657969217) (lf 8657969217))) (node (node (lf 1876101) (lf 1008926176385433690) (lf 1044936276405190712) (lf 1876101)) (node (lf 1477237858288320520) (lf 8265006136212335362102) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 66528037642343) (lf 945860937725395004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309875) (lf 882782500026875916) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476787339) (lf 3244397) (lf 972886377069330452) (lf 11476787339)) (node (lf 3020234769) (lf 864776894657396764) (lf 945866980207509578) (lf 3020234769)) (node (lf 48933972254741) (lf 122604673466376) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 1044957723861254236) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 8560280133385698639910) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1008901980485435432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 101161445556244) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889558077) (lf 8560090965708674318344) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 990895282853224602) (lf 1116999921649516590) (lf 945853786067976242) (lf 990895282853224602)) (node (lf 869299194305118368) (lf 7600923344060025405484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17248821465) (lf 93465736896554) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 6936723446222775697420) (lf 3219847) (lf 3219847))) (node (node (lf 126456052375686) (lf 8043483056850111528976) (lf 7748542341442337062972) (lf 126456052375686)) (node (lf 14832722117) (lf 9298167921729048674362) (lf 14832722117) (lf 14832722117)) (node (lf 136355549880548) (lf 945863686705791044) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506497) (lf 972854492574449676) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3342667) (lf 909820588183601172) (lf 1597579)) (node (lf 129205167038635) (lf 6862963493724590800912) (lf 7453376426261984362564) (lf 129205167038635)) (node (lf 1843407) (lf 9150666030031676768320) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 1004423676470984774) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 3506553) (lf 120953527566356) (lf 95118293082253)) (node (lf 16308920467) (lf 8264979100320919928860) (lf 1044953868591235160) (lf 16308920467)) (node (lf 65426781003847) (lf 105012488142856) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 113262784528424) (lf 7305793452179133595690) (lf 14429642887)) (node (lf 33539064438813) (lf 963875879145439272) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 127556167467028) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 846751504521461768) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 8560172056890246201400) (lf 1237135)) (node (lf 1026937276495052932) (lf 9150593961442522431532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1089999768121016514) (lf 105015306715186) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293461) (lf 8560090967907697573900) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 846777889042399252) (lf 2617319431)) (node (lf 59927477723149) (lf 9150404794865009737744) (lf 8117540277710028996676) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 9298122900026426048596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 111063493083210) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3539327) (lf 8117396146029278461990) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1004406080392364044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 909801896485748744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959660571) (lf 878297596391964716) (lf 1044928579823796266) (lf 3959660571)) (node (lf 139100906021037) (lf 1117009263874179112) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766869) (lf 882810541465698342) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 909801899304763400) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 963886874261880899) (lf 8117513249515194957880) (lf 15100813469)) (node (lf 7047012421) (lf 8855392014166615818286) (lf 7047012421) (lf 7047012421)) (node (lf 6912794663) (lf 105015709368376) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 7748479264659274694668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 1044938474622779412) (lf 9740061023700435124228)) (node (lf 1071961176664227982) (lf 9150548910053085855760) (lf 8560262136579375169606) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 9298167939321234718810) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 122609640308818) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 963877532305375248) (lf 882796794214907942) (lf 10805715081)) (node (lf 16711622839) (lf 954857684640038952) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 76973062479884) (lf 15101272279) (lf 15101272279)) (node (lf 16846315739) (lf 6936741458422261956616) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1135014320024813612) (lf 7453367409167124955186) (lf 33537050976269)) (node (lf 516151) (lf 7084333445201925619756) (lf 516151) (lf 516151)) (node (lf 778319) (lf 860285396771553322) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 828739301008375820) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239724199943) (lf 1080987068958376032) (lf 7969876248729490063420) (lf 30239724199943)) (node (lf 50033081278475) (lf 9150539923744552026166) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098345) (lf 990895278490615868) (lf 8121098345) (lf 8121098345)) (node (lf 3506487) (lf 8560181039900245147660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624500363) (lf 3285391) (lf 108859436351508) (lf 13624500363)) (node (lf 7583670289) (lf 981870486713860124) (lf 972888577971781706) (lf 7583670289)) (node (lf 64327672045589) (lf 1004400582565707784) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 120954064437311) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 1008913529384468508) (lf 1044926380800540710) (lf 1243008891726479364)) (node (lf 103916399648923) (lf 837769590141796392) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 107764957872148) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 7231952413996934955016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270363) (lf 927848737836482614) (lf 990889781804892210) (lf 270363)) (node (lf 1153027620231119008) (lf 8265006130714777223212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 122606955954218) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 7969741114352389636108) (lf 3285391) (lf 3285391))) (node (node (lf 7046766631) (lf 9297861653864642740240) (lf 909830486070214716) (lf 7046766631)) (node (lf 1613965) (lf 8855365002464456196160) (lf 1613965) (lf 1613965)) (node (lf 7449960523) (lf 1004421477313478724) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 990868891620835340) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c08a82caa7b715643ac856ea7b309dc13c8a4e88bf4f6422f847908ea41a29ecd3d908da11a483553d9a11a120491a44558722115286bd3d92022120486b53d988da11a480653d786d202fc97053d5806a4e249e9c58b03b14f462e39329001e07da9e7c1af06364f3609f8166a79712042369238a793054c05d81a8a78f1d442ae93c1086a210442188b51156214c41a93430302129a9e2c1b110be059c3d4c7fb0f514f0e9e18a0104fa28529e1c27b050e2b9a9e0c1430daa10d427c53bf838204c22b9c5590ae50e7e01b839ea77b15942b084eaa777171c2f9462d8c5e18b42cf53b986ce045416353b78ab21d449a186ad276b215c44cc89b11314ece2ac81b10a5215ba9d8c09f02f54eb69d68c06a75f3c6c756815f1d8d4eb6607843518294eae9d593ad02c6059474d53ad9d8a057c75545ef8b8e17ba9d5ceb91d42058478c53478b6a4d1a9d4d073248a118491e53a7a142492c2359292a74b1c9c397870c88ab198c22a53a387220e2c24753a1828e025c0b9539fa1a6405c0af8f86a73b1d74387539b8aca4adc9c48699097943ce80b90f308d6437a9cccd311cbe11ac7095397a0c6482423591e688ab03ec22a53958b2e006c0fb431186ca0c429c9c18d032e04c29c8c5fd00d6162410988690f931fbc3e4538f832a068c098538da70a4e229c5c2a7004608840a88312a71301240fb53878ac6159422853858b9e172c3a15383842e0c3a148c1d105214e06230846b1e4d4dfe0dc8130a6fb1b74188537b8bfa073c11a9144a6f31d841bd5377872211529bac1c102714dce08a82cca6e30e342e283b6a6df171c0f9536d86c6070c1a3837a86270d94189536b86ca1b7418953698c1201fc114425f86d2097a9b3c363037a0dda7c5d3651f1608cc7e35365847608bc7c852b384724aca9b1c5fd0c0248c29b0c25b26bf18ec31b859ea6bb4d7492083c724414d761e683c124bd4d6e533808915950dfe3b6837e9db33b640ff8f54a6b31d243825357822e12ea9aac02f269d4d4e0c6819702654d460e7806f04294d3e2d58398900b2144402534d90a21e7a9a5c38302c24bb49889349900e1e863f787a0a68f00ec0ec4f439e863d4c2348f28a68b164c2ca86e8a56f174495b534389a215ba9a0c3630eda072c1bd533f8eda072c1be533d8ec20df299dc74d06e54ce62ac87550ae14cde0e3837ca59f16a496753358f9e1e62999d31d0eb61d0a998c38d0ace15941dd532f8d721af43a1532d80de084a3e7c8a30f9d04ee1368283146104de09b818f02754cae07d8458857b0d7c15e53298b660762151c02325760a8c16553278b664c96121932380720762990c8550f4b22ac3d2531f822e04e298ec6d90dae167a98dc36306fd4c660a084faa62f1fdc42dc85d10b54c5636a814305f14c4e1b286e50c5a1d0a2a5c5610a9615ea0bec0bf038e03820bdc17b031a05f28a2c589228a1862988c48101ce041a985c07b0b2e164c11592ff829a008a97ac0dd00c9106e97a841b1e0a16d497f46cb8dba1d0a363c6cb0e4e1b1a97fc3cd2335205e37d86188837106c2da8816a5f716442c583b6a5ef16248a2c8731146218243bc6fb08fe19da3bdc5fb0c29106e8e691cb083619242da919b2396168411692f710021dec43b857f0c2a1bf42fe8773a31a0904886441ba5fe16d48cd91cd08363ebc98592f72396164401a802301c647342d0858d0ffa20043b9877b0f9e21dc97d82ab228a074432b829305da08a4886930f8bfa08dc30a52fba39647348c692fb261b1bf42bf530b8c92472a984c1b902694bee8c6823b2395106e97f8591006a008c2da919b0b1636dc6dc83bf235203741db83b9015a106c95e814525f54c1e1df919aa60b2004981c89310ed4c060b880db01594bfe02591a9077e16d48cd52fd8dfa19da40bc81723354bee0dc81a88eff1dfc4468676a5e31a7409082ca902f205c97891b4902f4bd497c87fd0ee6205c1c1858b00ce007c00b83bf23520edc20383e50bf6472a97cd1cd25ef0e0c9769048a5eb16cc8e452f3902e228c3fe52f18b16007c00b85b323920efc8d48415076d4bbe3248614a5db16b4018848107314bae23680e9020d4ba634e812109754b9e0d8818b0ade1eac45a88528f3b21fc3ce52e5902e228c3c552e382c2024a970c63304bd4b7e03a80aca5bb17b496dc6b70d761d0a30dc5c705870b0c30bc05103ed15fe30d857f0c2d4b662fd8618a5af418c1569050a5ab1b9418752cd86d2097238bc5670c7a107238ac7150e4a1c5a002c00500024b32962c11505ba04c2406d2b903511ef62d9924e8f0f1e1c3de47bb8f76214440647c1a58a1f02969c8a3102d20263b98808a5a3228c3e052cf8dfa1862436c117035120be3bf882e8eef1ddc43647d58efe1f52966c5fb07c91f4640c889310591ede3db88a50fa14b2e3c187c6a5931864963c817258b228c43952c3914a1eda40ec5b30b6a493212cc36904b11e0e3c1881c8f6b228c3da52c187160e7a3e2c7d311261f1295fc8590f2f22143cb52bd8236047c01152bb823a046401152b982260444011437d86c60df295bc05503ed0cce19981bd06f94ad63f188b5114d4ace11e823122353cc61df83cd07923cc2957d2af13562364958c27312d14abe957897504de2392957c271050e2342956c04d00a206a2955c1b706e5) (ReplayFast.packedGroup 6 0x52460a28147004551961919464a67b071c99e48239086208aa47c7270e5e1c4aa46c79510f9522e34a8742a91318ac20854878cba1d0aa42c1bd29071dac1be5481a8021012a3fc72904bd51f63fb885b0ae551ae0a4946aa8f71e0c3d85479805e02429b5c217287a06649b55477827e0c6c0b4547590220f5aa39c1ad28e218a61918628a8e314ac3a58570a8df1d849f6546d842e1c943948313033250f2a35c21728d350f43988312a8cf04fca32c6d105f521b62b2886ca8c722343f954618baa4fdaa2fc81310b1517610882faa8b720dc254531f89be4c7a057c0af030e508a053c0a702e951663bb8874a8af096412f8637045151560cf8130a8a707142bd54518436182aa27d2bb0599513605c8412a8971b9c28b54498992511e1d194458d16043c25446298da204fc1ae852b0e9606c42ac885310aa1f8c3d2888d05f60be40b381690e0e1c14996806b0bfa195c073861510e64b443e7886104260a44344862910c9510e0e080e0a883045416542a58dc205341528314a87f02fca1ec217259950ee0aa8514a8731ea44585437828613eaa1ac191033e04caa19c04903e94f1e9e38570a863171c0fa542f82821494a16c6cf09f54ffe0d893fea85706e40ba541fa83e1042a14c3eb284f05543738514a84b1cdc25e542385f6083c9665421817e4b32a0fc3db08094ffe9ff941da64205a2a0dc0bf2815506698b8570a82f04fc0b454158c420e8c209541387460f5aa08d36500c9503e0a086cf086a13e2a06c0bf042e502e31992cca81318f49665407838a5016272857aa80702fc03253f58b664eea9ecc82f10054f2636784f8a78f1c1c9e0c88d10a90dfe1b1837ea76f20143d853a98f921eca9c8c86510a54e0e3c28852a6e706f498d5365808a011c0d447818f021ec29b0c1c326354d3e0c588688133026401148858d9e22129a5c74b0a5615ba9a1c63304b54cee3f4885ea65b1c142d48706a633073c9c842a386ce0a8a973c55925cd4c4634093c6a60313449db52f586ce4dca971c36926c14aae22f93a8917f08e49b248bd8ea24d0a45dc02d25c521de2d48876902f16a440b48b986ca4fd245bc27527b122d62b193c89157156c9e048a986d24e0a09dc285027522961ad933a91470e0c9a7489b80624d2a449c601265922162ad931890bb00cc980485180624c42423c03325e908560e782148427073c10943e9870e0fa22b8c5590ae10afe1af82be83d307340f441e5839a07920f3c1cd03cd0f961c383e485ef0d7417b429383a20a4a3fdc35b25550dce1ad837287330e0c1cc443f871210fa1d6c385075910ee1c4843a887b0e2421e44fb8ab613ea208c55f082113de2ad84f68f5f1fec3d747f98ff61fe23f4c7fb0fd11f863fd87e0831721740c547a790ba1e9a414c85d1051205642e88468fdf217440a400d8fde00323f6c7ef0fd91e563f787948fb31fbc3ec478190a21e023c9c8510f2520c64288830910722144414827910a209a409c885102516be44d85ae906f226c41b481191362042446c8ab1151210e45588428fcb22ac3f24865916a21923c2c8b50f09210645a8840906722d44194821916a20823f1c8b50fc51f6e45a87da90ff21fc446484d90fe213241fc87f107d212e449884a9033224c40c47cd91261f323c7c8930f1d1f2e45287ca90c3228c430477191461dc2415c8a310551c8e45d8722916722fc391486b916e1c8a434c8bd0e45219e45c872290cb22cc39145af90d616ba2c4c8650b11218e431858890c321842c447b390d216223d8c8670b11062e3d8818a8f5f1ecc0c547ab8f5e062a3c2c7ab031500363c2800c8f031e04006477d8efa00323bcc77900191dd63ba800c8ee31dc40065401882a0fba17ac35d05e90be61ae82f885f70d7417d44f98ab613e2251c55d0945129e2ae84a6894b157425244a98aba12a2207c55f081d104e2af841287c70e1c1f143e7870e0f9a1f0c38707c111061c484408adf15642b7456b8ab215aa2b6c5590ad94f6e0db93da873f0e2c1cf537986c64de21bfc1cb06fd4d5e2b29356a6fb0d949be536d85ca4db29ffc1b526714d463009350a657198c99552ed87064bb22a5c1bf0a954bee02592faa62b0d7498a52e186d24b8296ac36525a91ef62da87bc84b70da412d441d8ace1072287c5630a1d0fbe1c783ee85930d9c16442cd86ce0b32167c367059d11461c88450862b0d9418a430f86ca0c3a186c365061911661c8845888a70e4422943b9871a0ee225fc565097d12f62b284bc8977159425d42c786ce0b1a165c36705950cce1b2833287770e341dd43b7871a0eda1d9c38d07650ed61c683b488af0e4422b44b78aca12da25cc56509710de61b1837886f70d8c1bd437786c60dda2bdc5610af5145e2b185168a27158c28945118ac6144228ac5630a294f9e1c693e6a7bb0b8c9ee538787224e1a974c56525d14bc61b392f0a7fb039c1489335020d4fee02681f484bb07c40fb85cb04b91eb63d6818a8f3f21443cf81048f7f226c3df539b822e4e6c09953f98fbe20ee42e883a8fbb226c3ee53f78c6619429fac21706194fce0a48172a7e3201444750f3a1ae43ca9f7c1bd06f94fb60e1837ca7d74d3444753e98b9e171c36153e780aa17441dd53e58dba1b5c15353e3818a030c01153e1802a16440ec53df8b2e006c0fa53dd86ce)) (q (ReplayFast.packedGroup 6 0x7cc00c8d4eaa8f01ac046554386ca0da4a9dc60900fe08aa6acc5fd10c1354e30083e49a9f16541534cb18b4a195c6584d3f8e6a066c24284890a2534f61b383690ba201540fc4d39895634d602583b89a6701bc30083e699d301b40484cb18d4a11e433a4c6d86ca0d9c179c0fb0cc60a9a15bd3030c31056e15b82f30072056c99442b799d231b46a782b71a721cb439d8d590d8616943538d5902b60bcc1ac8d33056e34e439a872d268e34fc6a980310902093c69a82ab1a7a1c3c11a86fd174d31b615b954697e306840c9813086b30d941b4953a85e732c4179823d1aa50bce65882f319d200b46ac82ab1a6a0adc69c8bf118da0d646a785a5049e116c2408d3f18f300ec37ac5b525810d661798bf118da32c4674802d1ab20aac69a82b71a7216cc1ac86f5049d31b615b8d3902b60d9c1b18b8316d20b5c56d4bf199620bcc674802d055634d40738d590cae1a845f8954f06b335640ad85ad06b12fc615b872d0e761b0c2d98d5919d21bd622d84811a7e00ec96042f382b632c469e82f3056e34e40c9819b06c633a40b9815f06da2a22179c23f1aa50ade0ad82ad055234f46ac8d3519d20adc65882f306b34d1c69f42f382be0e0c24088510f3a200c9aa8d52856f00e46ac82ad1a7a056c39a873f0e5a4ca46a786511aa61c3c32486fd04762e920adc73506ca1cb41b4836303aa056c99282471a66354c69e82b71a720aa46ac870f1a6a1bf41778b19175e09a45f842b782b6091c69e836d1aa61cd4396836906c6356438786fd17762ca4135820714a6037463c415b83a607541168cb119d200b4aa48d392a9634f41a882ab048234d46ac8d531a6616a40ad9543049f195c073879f02bb0b54aa7415b8b52039c658802d18da0d941ac836706d20d8caa6815b02ba550caa88b0f16022bc459482f3056a0adc128824f0dea4d3aaa8c65701ce55443cfc2910f3e1f5aaa8c2d72a9f04149f58674aa87116caa1554d805a54fc3c8879d01fd552e69c8ce91962064c0cd836906c60c5c0af836d02e629dc548826b04da27cc2168ab0aa9333a465887350326066c1b48363055a34f40b98d5902be552c53b8a9104da2ac49ce95491aa5552e6ac8d3d0e6a1cb41b48d530e1e1bf454a8269150d552637e8ab4aa8f34e46ac872d0e760d8c6a786c304121a9c59355458b464bbaaa1c481258234faaa0c817291a0242a9fc06b012154f62d892c0aa7701d41115539895617141dc55378cae19d29fcd3f9095154d62d8839eaa670ba409a553186ce0da4a97c04903e154b61ae86d110c953360c881992999521e33094868e0f1b4438354af80464f8ca57552b838a045c2bd8727097954a634084cd0d59522605c9488aa4f045c09955258e4e1cdc3284839814206ec0bc4827816620e4419882710a6104c38d9510aa47070c1bb552182aa1b9c28953c18e964f0205ec0bb017a008a0dfc765037d05160a381452a3f018c0308022aa3b04fc36882f8aa3715343af833f0e25546634d82ceaa2f1d2c28e8570837f06fc2bd55158eca151c2bd55138eb254460da8572aa1f1a2c08782bea8cf0cac1089466aa1b0cac1918b7482fb071c05f817d259a1ca4a77550b8a5605a20bec2e502f954262958b4082fb05f403a81c706ee0d0c19782292a0f163499254fd85ce1d9c98d54fba576008c14b82caa83b06c40a0851f283a15baa76d4ed23aa1aa495454ed8d4a1aac8ec417d82fa53c405f872904be071ca7694fb29fa0b941bb5505a4ba48fc1df9296aa07058c0b28f68aa0347b48ef83bf241953f61b181c70e5603d41c880490e4a1c9c1a2832f06860dd4a7e8063004652e445a853d022e0454a7f9376a9fb03d402494fd0352045c08a845929ff16549c454fb82fa53c405f872904be012439587250e4e071ca76836305ca018c1bb8345065e0d0ca7d804929fa06a408a93d4a9fb01ec11481570b2603dca2081f6a9f74da428b807b029e08a42cd8022a9f3177c5ae4c4f89aa1324627851d18b14c1e8e49307235153de09084bea78f1b3c9e354f58d021abaa79c14502e503d607c80f5035153c60e394ef85ca4c6aa76d2cd04b21ca431d931b05b64e22a75c347267953a61a282e526cd539e1728130a9cb052419c8172a9c70d940a481a8a9c3052418954cf89ca4b02053c553014e533c01154bb821e52eaa6fc6d5286d17de2aa87128beb17d42c585f6a9bb03140f5825ea9b720bc22054d9888612eaa5fc63d297d535e0cf82cea9ab181c11454d38d9e1c1aa68c82710b1533e0a28174a99b02ac0b954cb824212f2a64c1170979531e142827f15d14f062b793c10e09531622c8490a78f1d2c9e354c3a7c6097aa60c391071e1442a5fc0c904bd52f60a481768133154c0cb8113022250ac0538098a9771a2c15e54b987da054c28a545ba8b62092a5bc14f035152d626e84bca96750e40b454b1807e16f43c054af84324b32a56c35d0fc61e1417c810b051e0b2aa55c3f30a2d52a69a687c6a94f110c97454698ba201541dc4331866251a2a04c0c9281152963ca8806a9470f9c40c8778a9434f042b7549f902a0504367818b093613e2a4ec7a502d1526e08a8134a877089c1118609287551b64218854a8d351b410b837d031a0644a3454998e6250f2a4bc117097d52560248022a92716cc2f9477d8faa1df2a32c13f28c9) (q (ReplayFast.packedGroup 6 0x348a61bc5630ace2e5e03f860907dd2e4e7458b9717262cb601680e9071211ac5969354972f3a4c0b08e77005a03a423683f72aea381a5b6c0e9093f00c4aba40b78942127c2058409269d02d605a80b70ee12d8e44c86b2957f15942b195ce937f0414494d3eb0ced1de64df83fd1c0e2afc66d877908b63a2c1f98e3d12520e0c9aa88070f2a00bc2b085672bae2e5a55fc401137f15842b285631cee26fc6268b631582149455f8c5496c715942b18561137e31344e787791a4639dc22d819d02b250ac1ff83f51d16381c71e80310b560e6427788071ca61e84995810101ce36724dfcd231cee06744df942b02b21de422d85610ace028421883ff07ea19047458e071c7a00c42d583990bf61ff4403880125a61e8498181010c26002428e83e6937f39dc4df8abf8e661cac38649bf957e15942b18b628ef31de44df8b6d1ced2e4e1f88e0696db348c23f8e92937f0ff47038779124f249c69147798ef22db44df8e0707fa2db62b2856118721ccc3958e7717261c345b649bf937e0fcc71e49bf8aca26fc3958195125230ec2008e8b19b64d5401788070f2a2e5c143931b18092e5e11e95a6972715942b1851d0a4e30da5b6c5650ac630fc28d8c5096c7314428f8ac2957f15942b1851d0a562afa3bcc9290ef12cb69a4810092531cf43958650924f120474947898f1e1e223bcc1a7034615842b2819516c61de462982e5181e249c52e80a301c204bc73284d52a66315a493c56505022d123bcc2e5045a1cf40d38565032a158c2b38b9316da0a0c1388b2d141e24ac493892915ea028c07092cd04be086410d8cdb27ce547c1f78d231c46038c71e802d074e01b4046878f0ef12db62b28b9316da069c0d181951492028c070812f1cca1354a998c1097270a141438b1e96db15842b282e5181a0a0c5a14b638ac215945b18b9318a609e45a14b638aca2d8c5ca8e8b04760ab46f14b638aca576439e81a7032a159c5b1827904fa099c5b682eb141e2d1c57a825f27ce13547118e65025e327407083c107fe381a5b6c565163d2d8e2b28b6316f60a0c5704b638eaa0b4439e81a70aca0b841758ae116da2e5c136868309aa2d8c359825f113e22540ed885b0fb60afc0c08572abb30a1413f8ae0abaf033421855d58346065409955d3849a079aae8c87f10e1573e1c8932aab9b331c9f38cb2ab97012c1da4ab98a3a2ae2ae4c6e702aa0c4aae3c5fb2adf16acab755c583860bac98d55c38ab2149c33588bd276a1abaae0c33b26f91b263b186c88d971d74365533581ce195c0829335052556fe1768228ab7b010c0f355bb8d7e17caadcc587088156de08395b58f3a1e42ad9c0e902c213bca9f844110561e2aad8c81f0f420402ad7c15f25d556b636d850eab571bfc55e55a981a2569e036808cab4b04b409381a8ab47052c28b43e580da17ec1f255a1a5fa057c447934d25d5567e16081f6ab3b1e1c3d9559b83d21dd69618774ab331cbc393870ea9ef1a74a7b52c980da17ec96483e48f9b08740a8830c8f73079c14587cd0f71565e9ec8398ab2b1d4c1b988a10d5d5616ac28d64ab270074115559181e21964220558f849a224aac6c24d151d562e004829297eb17f430c48a18ff22282552cbf517ee147c552558990fe21e2ac3c2930fb21ecaac2c24d02b5560e083879d10060e62ac0c5ad0062358c40383989ac7039c6b1557f849a2bb2ab9c4ef08811e7e07380310f3d36ce2e28d389adf201c6b1c7a1020933be3b88798999f4c0c9674cabaada21ec30c415daafe55cc63682ab055256040ae8da919ea36cc6b78da682bb5604155957f2ae631b40ae8cc11b9255f4abd8d6482bb05746558cfb2afa55ec677415d8e5a1cd43878ccf02ba35bc65e415d82b60d8cabe815d1ac61bf40fd836d165105760748655090200c40ad836906c607ec126958302ba2bc2ac1c36706d22bb26b7d2fd2ada223a667cccf1bae55f4abd8d6eab030aa41558ce31bd2370cabe957b1af555fe66e82a91b7e0aac6f2957d2af635d2abec24306b155ee1b6815b03f60da41b1824d15e155e63da81e6aaef00c424080e92aeb04143ce880325d955ceab985ad0b523822ab9ce0f0b563a52ab8c5fd0c2955be1cc93050c292f3e1918bceaadb201497652fd88da195497e556b849a0a22ab4c6a70ce9559e2358398aacb17f440b556380da13bc1f3556182c254faaadc45b27a7039c0824d3d81a20232638cc710056009c6604c71991200bc6384c8d991a21ea64dd48d25b132363c9954682b732341b2836902b60d9c0f9859303e2005c1158c9b1aca0ffcab04c9b9a7a056c9e9836506d20d9c0f9859303e2005c115955b193638141ff82489a7b056ca9881a1032634f264dcc9b2ac3056c9e9836906ce0d940f9859303e2005c1159531032606841248d3d855a04c264dc15b27a6353ca98955b0e7e1cb4123865119360ffc6444c9b99360ffc6c24c9b86ca0ffc7048dc9041619241778b14991b056ca98815b2ab634f4ab08c8d19355586aad815b1a7a0f341e08e20aabf392caaec0e90209556e1b3815b06d24dbaaacc6fb25b1555e2cc822aaaab01ac0368d652a8637c29e9c36706d207c4007836706d24f4c0f94c8d877e0f34646555395aa09bc56d554d8eee179aaa5c6570dfe19da5efc2d317bd552627e84509a9f0d941b3836903e2) (ReplayFast.packedGroup 6 0x388e63c8d6b892e31ec1e685650ace388a6acc659052210fca87868b27f11d0607480e70e823a2c33185849a87175432847418aca158c07180e908b23a2a24bcd73092d17e62b285630caa195c745932b0b09125e6a180491b3a125c2c5803503b21d0469d85d518c2125c2c582a90b0a039c32b803503b257940978e071962222444587cf26060a4c2fc82ef1ad51d062ea8c611a8636742d282d10d4e1d041578abf1d160e2432a846d0cea222444593031ab11d063a081a703461ce41558241059609726acc57d1b9e17e46b58d591c4d17e61168c371c2a389c2fd92ce892f175424b8d43009257742c28abf2b9a3a2c69d8c61006a4e24a19824b1b3a1a9c32a8297053257842d2846d0cea37bc444838b0b6a4d1c96880230b3e08b403382190bf2084c6b555e18caa03a42d3803108d6553aaefc46d0ce9577624b8d430092068c39c828f2bbe56fe16581f69c7b1f3c0e88861052617e4adf4d3785ba4e222c2c5650ace34da2bec5bb0b7a17542c295e11c0e04bc63d8c61005216ec2de8d9d0b6e578470395e71c7a57746a185852bd63a2c236857cabd715942b1848508a657a600c8d2385ba07da2bec5bd0b761614af38e3d0b6e578470395dd2bca36742be95eb2bd2122469155eb82c61bfc49355e9abce31e471e55e78b7616f4af08e070b0a0f340978c7aabcb0ab46e755e18b7616f426085850b6e068c0ca81332bbf0b74aef55cd9ae6350c024959e9a6f36249f38d369d1715942b38d4727ce385a2c2d38f2bc22afc2dd8d731c2e3a2caf295cd01d216f469d8105269a223c6ce857d0b0a55a2af2c5bb0b7a11b46ce55cd804a16f42dd8d731a8601242ea8c61005a00c4ae68e3d268e578e0518064abc3068c39c82cb0b7616f42db938f2bbf35cc9c48d4298f715942b38c8f27ce31eaaeec5650ace0eca69dc5650ace36b49f38d3aab9b15942b395ccab1f073c117958eabb701d411355d99a1a30dc67855d19a22573c67955918cea57442f34c6198c21004ac855d787860efc6ff55919cee32ba6acc1cf0b463562ab2ce991d0a1c046f54c619a3a34a469886fb0e661cac3868e77195e5594ac88c610a3e575c0508d29000a1cf439586510c922e94536827716b5575e69480050e7a1cac328864915a1318669480050e7a1cac2b186510c923182ac8cd29000a1cf439585610ca2192463355659a3a34a473b8caf000a1cf439981a70e5606541238243014633f438992cd0ca20df4380864918422f341378a6ca5d705940484e77800a39dc97583f11a0519be37d866eaabb0bbc55254db85de1bfc55252eba5d60efc68353d387325294048534f8dd6155a998c5bd007e08140f34e938d06219273bce771d260ff468183bf00093a4e7498e76a5df033432084309d2700146838d7318ee0ff41e68d029cef001468e8d0d1cee340c7498d0725d735cc1e68c769d270efc6814e8b8aca159c2de85bb19da4f9c6834e779a62001473b8d17079e0f0c63b8d731a0d39de2d28de31a2219542328e8b1a0e16ec73b4e8b8aca159c1d985b71cef002c2fd8d289bc715942b184851bc5399600992c09ca70044114400b89de0e1cab1881b0f0620bc3d8800b088138f62b285670b7a16ec711cd4127ce37ba279c595076513c627984f1269d381e2b285671a924f9c70c4d9d8aca159c6ae93e71c55348e2b285670b7a16ec66dcd4d27ce387a64ec5a30bf6558c969887325dd310e2779590965b1ab444c8866924f195449492ea856f0adc4454779a76a1aca1fbc8370f550ea697988a2800b348c0028e07075239dc3bc8e5308c63a2c01880e907ed1de61d48e771d16001470385650ac60e449958d9d1a4600c423e80e707ef35bc45143a987ee201c3d080051c0e348c01883a908b61de464e848e8ef30014703803107ee201c3d083a908b615942b1839126564f4c6ce449780964cc21fbc3a908b63a2c0028e07114600c469143a9800a381c49385610ac60ea42ab8159000a381c2008cdb005e3a2c2b288a3100e1e846918b2d0202394c071845287530014703840119b600bc1fb8e3d1d1616ac2fd86eb1d260ea44518801260608f430c43a98902348a002c3fd075200147298e931d160fdc71e87330e56158c73b870d08ca13bc37d8c4287533a4c0028e530caa0fdc71e845b0752122424b8e771a46206c27780e929b5125e0028e5307ee38f474585fb091239dcab183ff19b50ea60028e530ef2068c0ca84971cc900167458e930b520e2c1fb8e3d0bf60e1c3bc81a30aca06542b1932b1b3a348c0e8865701ce557422d8487090a39dc09988771ae622244478e2325a621849a683a9000a0412aaec5650ac6378e22993870026163c9604497892e388c0998d738aca159cae5477f8efe200a64ec4832aba394a62bc0910f221e740844c3f890a0e7a1fbc3f71a452e4e11b956487f3166422c43f79d160fe466d802d186e35cc03582370bfa2e4c70383f71cee0584048879510fa205c7494b9387f2336c01685650ac60e3c5c98e532656367407385670706315c1f7801d187e114a62bc38307f2336c01685650ac60e3c5c98e53265636740738599270e30fe22d8d6f26a90fe62b28563071e2e4c729932b1b3a039c74583fb07f239dc703847d0b5600c46b7839897272e4c1fa8cda987715842b18abd1886147c6244b939726)))) (q (q (ReplayFast.packedGroup 6 0x9f413f911706fa071c50c832b13d50c96398872908021c4c2ea858d0072432c11d822f064a09e413b81ff0416434c88090f91db21bfc88d50d38552567cb1394ff1dcd0c96117823b2c36434c03a92df044e05f488b832504fa2a0a88bcb29065629da869d1412272409437f8163150d432e15480390e621ca4200871307fe1634b1686490466432c13b81ff0416445c86990cd1da21bec88dc0dd14d9445e154959f2c4e53fc76f50cb8c92100404187310e52586c5ad8a83219653fc96f831101ba10ac0aa962f16a62d343a583cf2839432e88b86fb223942c688d91592162432a9cfc5df15d142c639887290b6a1c3c9e181ff216219245d2950d0dfa4e7cb1dca8d2af305249e3c2a9062142c67c2910121ba4054976815f100e0aa43d0885121614f0e39887290e1e16d45738aeb0c924f1cb1d82a9278629bcb1c832306fa588456c53c3a7de2b6c9e1831d01be4fcc56c53c795ce19242da858d0b164f1c1f9961d01a2009c1e68a0121ba48c421185bd007e01b431f808d049655e43c5561d879a3f5a9e3c3cd24a21bfc92450cba2b2446c39887290b6a1c3c9e381ff1eee434486390d30c9200bc5d286fb219a402c1f984812b8e432a9e3cae70c92479490e906109024f1a8acd1592236163439887290b6a567c387961d041658ec32496372a1958ee7578f591e5a3b24017848125da057c40387a10f2a58d60838009012158763948ae715d6587453793ef15b609c49e18ad5017e58c60dd80e0ac3b0c8cb1b8ad8a2b3446c39887290e1e162c2da91590c922b9c5d2820b2b3e3c7c7878ea12c5e3ae401783f30902571c789559f8e621cf4394961ca2b31cc439e872923ca4874830848125da1ff43e793c704163c74024938d2b3e0ac48ac962b81ce351a9e3caeb15be58ac2a385530a7a2b945378ae303624f1ab15d0611f8e05ec90a816114dd446e398872908020ffc1fa87132c62446cb1a85d50e621ca401c82a9061e0c4403a818d029202b41be80dd2c7207fc1058ed91db61924b15563995d629bc1948adaa2370aa488d864915ce2e940ff90cd0df6434a88dc58d0b4247fc86891e5243a41848ac8387039a16f4976865701ce1ff443087cf0c020a4c88d82ed29fd58c6398872908021c4c1ff858d2c6258d4b1bc2a92c4d58d6a8685e32c362bac56c832314dd58c639887290e2658b43248ae7174a082cb18563385022e02b18c7310e7a1ca4b0e962f9e3e1bec78c562da3ca485490e9061055211ec01892ed22b2358e6b18806aa1b2e945ba950d063a4fbc5c0562b8dfa2e92b14c25703ea005c11356278e620c3c188825700f6089ab12c37d27de543414281c72c4727b450f8323145d58860c68310ac3f1cc4394870eaa1b2a34a868ba48583163c2c582c12b3e0064153561d85ba4e32b0dc0a127864fbc5928a0904fe2b6a493c46d124d54562719514a63308dc98c42a38b3a0a8aab4c5a52ad1399628d8e648cdf16a433755678062559aae1c7472b8556862d495a0a78f14749e3550b8362542ab0cc2dd293502660c78098a623132c988538daa624e32aeec1b12bb935162338d448d970d9436555af805a56bab0bc02f073158562d592d8ac27139ca9954e78386539aa35c33d28d558462a8870ca81f148ca0748bd8ab222f2b03c2372c0d583e3b5931aabcb00d4af2552b89be54aaa8ec3232a39546e36e951aac1b06c4a38531f838a4c7a9aac38326a9224e0e788928ff71d643fd560b806a4ca29b6c76126d935463a08d50ac131924573560780d617f410954cb8d3a532ab02c5c10b861d0aae1c4d12b85580e34182bcac03085cae455ff8ae2534420955fd837204caafdc7370e62199431655f98b2e16442f655f780a60ed2afac197031e05d2af9c5530a8a115aaf8c5c9076d57be02781a8abdb02cc20755eb88f6120484e55e78b7a079aaf2c34f26514ab69c292ad03ed57862b380c10351577628f856e9ab3132c6ac55cd909620b2ae2c34b267918d631a859eab7302ccab9c6210825072e0e5876d0af553fe03a8228a96f070445a951f0ac652daa3bc7672b89508e1888197058d4fe60de837aa65704f40cc94229d1711e423b8e129ccb130c455946d0ad9388e0d881669c0f06d4a8b4d9d836205a26bfc1af28ed02d605980b50f1602326acc75129e935267248c371afd351e32b82909a8b03a4ab94d3b905610fa691c0e901ce363a3a0c5d518c2125c3a08d3a996713bcadc95628e8335646a387411a4635242be8d9d091235746a685a50caa0ffc65983f11a8a355c005c5fb001536766918d490e5615842b287390baa13ac6b5c2e90d8535666918d49092e378c69dc3bf1a81348e1e18496958314945604c7b877e0f1c64547418e8231ec22d85650ac634ec6ac84812732348c6ae4d5988b615942b18d411bf6348e2299387003216546914d3b88b6068c2b287390ac635646a08d3b1bf5356622d81a30aca1ce42b184812732357469dc39126564e1c9c782cb29fd31ee3a0846b08da384a3a0c5b508b60e7c22d84970aca158c3a083c7192611b465447419cca114a2fcc1730e1e155a2c2c45b18f1125e24b85a51b39125e7118d6b27f2381c2428e8b071636742fc845b0baa31843a0849718f600a40828799269a1f3c415888f087e19d43538d3b05521614148810f1ab14fe624b83cf18f5) (ReplayFast.packedGroup 6 0x1cdc15682ab15ce1b0c5d18753273e475c6de919f209a451c2408b8d0b420dcc3fd81af173a2a34272854a8b4300c42408b8d01ce195c3a9835b0b421cc4394861d0fe20e64b0887fd174a1f3c3768e930521075e1fd81d70e524d820ebc3fb103a0c941608883019a16cc39b87290d8616d40eb82ab0fae531c44d94412ada0b5cabcc2d515b5226e8eb919f209a451c7d980310902226c9aa91cf100e1e541f995a72371531ea1187370b220704a2080dd255b1cfc398873d0e5204c49c992ad298d55b65b4828315ad54362a381caa9e706dc37b54e183621bdaa63c19f257201d412c4171832205c496f8258a92b0e8c254547da98e28b2a11d42304e20a0c56a542395b609b45af53b7836e13548ac481d8b660b043948737064a0ab436191d5103a2e8c573939f85b24d845c0481d8b660ab4954881d0b424754394939f223a0aac851918300621204aa8824f15b54e7e394936111050c9619283fb0e5216cc39b86c327862e8a5b1cb63266f067c0705331878e0f349135317a7b64c5c3fd51598eb251f43fd4e8789c610c2192c5b30e521cdc1fd86c3064a3a1c88ec1c726353a1e2ef87d797060a0c57443258b660c923bcc57508610c9639b87290d860c92351c6d527210fee15682c0864b4e7c14285e114590b0619282c107f61a8c119823b047a1ca41bc858d0e621cdc2d9870f0d8646447e2911929fe01d41138257219e07ec7438b252c5e0b54584829528451a8e19282c107f61a8a37bc4d50ddf1de42b946a38e520de439887370b661c3c36186a317022e945d186ef06da1bf48eb46ef8b66464416c8ae68d471ca437b87290b661a8c1bc86fd23ae0db437746a386f21bdc2d985b50fae1a8a88dc28513d92d8e2c6858b0e7e58b407095e1017e18fa049c6830d65023e3418b628003024c000808ea22f4edc976510580964dc276cc27b04ee2c92743c27d04fe184413c8a19266e2ca237bcaeb0dee0a0c99b8b8491071f5c510828314011f5e142828715b50fee39887290e1e0fea391d3b50ae50fee2d985b50b1a0fec11e823b04663f1490d91e320be4464a7f82a905da455c32b80e70fad0fee2d985b50b1a1cc439487230dde0fec9988283174a5434194963a87f7486c8f1905f006212044418ba515ce571c5c686fb050209a48fe921316ce18f41fd8fc526aa201c29e879507de019c0464883850e0a0c3518aea8f7b43fc0fe8f568e471ca49f646f795d60a1451746ef8b6616d42c785a117022e1456d828514421a8c38086fd254a1ef4852840107e600c480192852b4e057c3ca8a89100e06ec2a9854529e6559c22b92948d47486c8f1905f0df600c49769213100e10041f987951f8a569c8fe42c1864a3b6416085b323aa0db439483790e621c3c3518239045e400489e90cb21fa07ecb0d91168d4747541b687370e521b0c9548e871d1218745c08b8517061bdc37786a311061c8a868c0bf04b10b0639887290e1e0c9476c82c1045e08e42c685b32af2400489e8279223653fa160c32505823b627d2c8591107220c32542c18e621ca438785b325520b045d2950d05520c440c6814906fa2a341948b80858316cc8519331103a16343988729050609b414282c10552460c7d2837d2c4258927d2c481170a2de45af8a210dfe02fc951825922b240040af855315111f5e149956d0fad0b0699885b30e52432c868913d058258945b982ef23053b662d99218864b3b6419294950e621ca438785d50e6e1ca43618233047619241bc8fa504122c945ac82d50d4e2c2488e811521960b327d2c233047608f432491951f4a441486590b503fe2d6c37d8401231d525632487290baa1cdc3618ba30c924f0e2f28ae69db34f0c1929639045e1cc4394870f06f23b6487c8209292a432c8884ed98e521cc438783790b221cfc39e827d04fe099c13c959f1db22824578814929c206ec05f82210352075c95c563fa3420f3478556398baa1cdc39486c306f248748c986a7041258be5ac827d164d4f0e19285d50e6e1ca436187310e1e0de4b17963927865254b1ed39f15cd52560ff820921854f0e2ea87370e521b0cb1787310e1e1644865831302a205349e1820904163c2c01a9494ac735434b1b85e105062e0ab1bcadb15d60c7456c562fa43a464c353820915d133be6778106ac5b06340cc80e0ac5306ec0b955798e5258a4abc911b8552446aabcc7310e5255e476c5629ab3e2d6c1908b14ab3f09f476c93ef16520c8458753318e621ca4575933115b24f1c9e1caeb26622b640c6814906fa58e2998c31d06462b6c9f78a6ea5f7012c1db5159a5da53fc32b80e70ffa0bb43e78292a2371cc43948311031a05241be90f904ea30841958ab0a1f32d6c1938b24a1a7195c0738292a1a31634b1b50b18c7a57c245fc4192be118361e68f52864b42c419285b50c1a08ec11c88bf1fae40147b790cb25da3e143fe81ff0f6a446c99895e71d5e010c8698fe08c1b16d430681ff0416434411e8f8b21963dda868d0d12b3e3c72306c7310e521c3c2d0911b21f2192411e893316b624c457c8f8b1f923ee47b0860d04ae4bb47bb87fd0ffe16f43bb85e70cce218287ccfc723ca487483092b325da432c3fe90d10f6a43e288dc58d0b16092c13282670c7e108c50a50f9a662579c78e804323e6434e20c92faa19716342c596289db3)) (q (ReplayFast.packedGroup 6 0x18cc06a863b0be2051c1d98b7b11361f6c1038f3522b300d40ec47db8d0213543aa86f70d66060c44f82bf905250520a3d68102420a0c5bf84d50eaa178c8ac86330582070405f873f0e7a045c43696a32ada0b5c34180930dee22540c081b10fb62a2415f94e3028e076ca2b56a3822e18ccb4082c10e6e0a8615094f70cc65a8616e944082435a0431980d50c7617c431e87290e6e2b6c5728add036e04843eb8ae10992586c42b8837289255b4b3ac2e30d851f5e394873709c21b02090cae52d022b6c0db87570c7a2b748ac863301aa18ec2f882c10c3a1f5c9e184d52c36215c42988371132208442095532ada045415081212d420c94b3a8ae082432b940db86330c7a2b7c09084eb2d45554e16a8092a2b35a0431b863b01aa554c2cf82831291113629b850e824318dc09082a129ee1134331831725e20b448ac42a18c6e18ec31e873702e20edc86882cf002e0a84114562785325102226c737024253dc2198663089a0b3c57196270a362b6436a814309f15a8e5748ae1064a4f0c266925ead4353dc1c8844526bd4f0e2ef93c2ad3f4af425e4719899615cc42b87dd1132543c0ff80928d6b11149ab46b18d6a1c64358555392164d7aa3ed47d17452d7e2148b7e94371ca439b8d6a81ab5a0406a86332aa62d7c2168a1aad3b0b5c049569ba96a2deab4cc14b02e9554e06a842d2d0203543199552ad2f0c7436896958cd61c12b49c1b113e552d608b94b4ad23045c26e94d8acdf1a0ca70c75129c136766ce856ca8b712f4b3784b6a87302e4131c10f28b5059e36781410e0a50e40b34261ad2209841315691976a09d457b54a1a9421c1a131c2631645516e1d1868b28b55a3eb47827504c22ee2b47cafb04c62c9ab46c43329ed5a2e2f283d896cb09bc5b256898ea215cab43cb5f2aa6286e50d827504c228c250dca2104d2286aaa9cb5f1402280c1318a0896bf554c13b828104d62d7aaa9d55304f609945785685852a281ab41c29525e15a06394936185ca4d82b3fc10f094d4f169e28570ab7f51f413c95beacfb4c842b74d9da6423672b3dcb5904ee29aab3cc74b0a4e15bab3bc18d0a25516ea2d8412aceb104c3408189292959ce2de85e6ace314ac1949316acbf1d3c2ef84cd0c96597ca09566f8236115ab36d06b20ee0efc84b55c1852a5702b01c28f2c05505e0d8831f282d50663ac94190ff5586e3aa8572a8471d542b54fa58bbe3e922a4c4e50a9215ea9aec18908253cc69ae8f3096cf586cb1d9423170209a45b34fa589aa3e92b35c30503513e963aa8fa50ae559a607b81a8accf1c0437e91d2accb16fc1d6566382aa053422b566182420b327f0c3c11fc1597e3f78886acbb490c1df9260a25b44f489383bf225942c680090b11fad50162a39404acb71d44b2b526b9eaa49341e0926aacb344f477383cd224d595e0da84d50ae64afe95f80d2ab7b16fcade565585ce4472b29c7db057d507e42d88290ad615cc28c8183283d58ce0d7832911491fce42187f2ac5f154ca15561bac76508c573550d817e510aa76cf1d078e47caa63c1412966534a9f7d2ad1e963cdc1de8f2ca55b4ab491383c524854ab61e083cb24c1446e35f85f4a1970a3ca5d50b1877e3f825b1c34527dd220e272950c901b1a842fa454b8a9609e488d454b93d609fc53743fb9db2586c5738a2b04d62d9a160c8b711062b9cb198a2a83af0edc062825882e3591c02a90b081ab2d8c1fd81d705821ca406a93610b6622dcb1d80bf0c7a016439f873d0e521cdc36182ab2c5e05c4406854b0592070443681a90216432c888827505ae2f62888cb2505aa2c22865c27d04f2177c58d8b01163e1a0ca63480d8e6e1ca4398873d28824e320b8c7370e521b0cb1788b72c7602fc39f873d2222432c2a5817103522034092841a901b594ca7686a5047a3eca0b8c1c1116d035616081d707f62d8c2c587290e6e05c445b80db01aa58ec01985910e7e1cf495690d10a9601d440652ad916e1cdc39480330b221cc439e938d00920254a7d4b6387f6075c956872926c22d8aadfca1704fe2d62888d5bf1f6a08c488856539f6e08f48ec4b63916e07045b1563fac7e08f474f8fb3079a3e9aadfc23d04663e22956c3fb03ae0b0495687370b161ca40b8d31b223a06f476c818f007202b40b882ab002e56fab28d6511e1207fc7675651841607f486052ad83ae0fec160963b116e164439b803905560704a2092acac5f58bc13a8279183d58feb1f91d482d701cc0b5564f808e12fab20c5df15f53b66b20827f04ce09e450148b79db222dc13e827f141159363a886f6ac97150c386563bac7609f4133827915e159260aa8314ac7758ec592826315f1591e02a81f4ac8b0dcc45086b2ac871a0cae14f319e923cc4793454b8332152c12c4f399e723d5c1df8f2eac83590450a8261146d5906132827715f10ee602984b3077158ee13a8261176d3b6676c88b7142958e683795eb214905ae0b580acac37586c136828514355896a529354ac43093498c561b940209cc56a559f836e4562a63c4cd1d2551d626f94c8a73f51d44124e938746504c2548dbd9066203a44dc32505062ddc1d18b7a864b0c9456e481da8be15ca2d0c6b3102622722a5c30100f6515a192c3a315c1075e16081d70e520ab49b041d783ae0c9440e82c1170216cc2da83170e52) (q (ReplayFast.packedGroup 6 0x59863a796da8daf1b5cb674549838a1522a26c62b2899589e34b96268d6b1a5435a56478d3a5982a4fc5d12c8d13c62ad84f0816f157c05b40b58ab6527a034c0690169561e0e89586ac9f012cb2745cb8062571a0b8c5cb02e15dce3a8856eaee307ec10490f4aedf085c0ab576d93a2276421a89c6aed70bbc99a57698eb22c9a22ed2ab08be11dc22e9092ae670124b995767832e144abb2c84b10015d8e03e850902ad5d862368fceaebf4a5423590a4aebb0544b7e575b84d20a0c5df4be185aa2c0a589c141027e2c4a5ebcbd705a60b645f05759817e038285ed1c903fe42f2b96c5cb03e52f1eb96826905062f1a9d4c6012752224ababd6eb02415226578948916355ca6b948b22ae575cac59257558b8216cc2f8510b8bf617f488557538b0e19c2ba8cadb15d20b5456b46398b6618e2b6ad33726e95b4eb6a96d2ae9f0704ba6d33702655d2e8c88efd079a46225ebcc1b05ae2f5aba4cb23160e0b545aa5745836e5d12ba3cb23035e2a02ba2c1b114ed5d0e56d959f15c95d0675283bf1d5949b61e683c124d9312e2f285e31895354e0378d5288c311842399292ae7f146c53f5379838e0d1c9bc478180861e02b9ed2b9277d5cee5798b1d04e22cf2b9cd04120a211a4823573785b20b5c5b457359276245416a891cae67172c0fa4f259e4a120423591c49e4b468c23691989de3195432b8ef09d833c9475d8ec108d23b2a792cf25090211ac7a24f259e5e11b4792573190fe5cbe32a8676ae5b30641368bb4ae572c5418d8a82ae532d4c1388af6ae4f5c9cb9489ab04da25a2b94c28304d225d2b93c935122209c448e5725a92e13aa888d11116b15b16b6284cd09aa2d0ab91c5a30b564902b90c2570c054396020803f21c95c7e99b93beadef198cb7b571d83825ab2b8dcf1d2e3348641e691e4ad5b5ab4098571781ea114a847d08f08d241b2b8ac1410a3e388ab89c3c11fbd2fde34084a2953f2fdc18e8329153d2fde5fb831b15995c4607d848eae1f085c0a4833d06254cee36781410a4a13e25fed60d26765192551cbfd063a0ca45514bfd95a60c6c5fe570d93e2294ab85c3c11fa15c260cb819f01024ae229fc53f0e195c1e33584d10a4e4f02b82c4bf13495c0e02181e893e327c44f98323148130763a98c1c97932f2453349f1863a0ca44f8570189be04d2b7fd2a10aea4a9a5dec27317795bf619b8312955b147455656fb836e15cab7cc7310e52091c38752bfa57e15c2377c7510d02132c37756f781f6115ab7ac5390e195bce78683c123455bc643286ed0d591f9e14a87e706215bbe19496ed8d060b54b2256eb86a2587ab32c0432cc959360da964ca9e71d4ca7956e9865259125e4cbc904de306ab73c6fb070a5b962fd91449f1b14f422c848e9eff3dfc1268f8cadc73c5c0688fc0adc305944ff4bc584e62f1260ec7471839528629594a0adbf0cdc14a87cc903b20741eb56dd8ea60dca5f5caaf17d60c8c60e56db8ea21d4c60c56458ea65912b6cc46b2b8d5b5e8e5864923914ab607387709e974ab47a556d5adaa0f241e78f0eadab478c1e58f1aada748348ef83cd1e2d17262e483b2a66f063c99b56d198422ac41918bec982f2ad428f8c16ad9f0d449ce569f91365a7ab60c5bd21c1301660284cd2d815b36124831104555b2e92592a5077e49a2a78d2650782491a038c07300e206a2090d4f102421ca4b65863326c222da027c04f076d5b2ea78872926c25a1a9aec68107464d7425456c98bca2c92301c603044d53c606a94f100c60762a78c0d5085a1ca40e0932329e25b1e07080bf16cd5b165aa84c9168d5b0e03d81a8ad8313146044c059822134c60256bf8382045c0985417935e26844d289a311ea263c3a3866b0abe1a04b5147e7832e0b2a3edc7db091d1e9e29594672d7e1f9c11e87a7282d5afe1959467256a1c1ab5ec347267d1a8e2ac86a32bb959f628f814125cd59ee295967d2a153e3e1198f8ea5bf005c0629456a56700e496f4f8ba5663e2a13cc279135609d449a427984f209f448e55bfab7e59eab5dc2e90d8953461d194d10ae55ae62e085f0a80b0714a0254d1a9a25132b5bc2dd25e92296172837e82432294b4081212d6b10b4b4356adad5a04dab59c5d52aa5589e16e9626914b0484394936116cd22860d78329114a22844a856b1868a4cfa252c3a309495abe1c8838d29ee253208ec2cb059204740fa56ad822e13aab55c11502615aa60a483392d4f0a5418856a58aa605ea9dad3b50d615a8ea9686d1064655b64538704a78f1574a0786cf108621aa6b5c5df0d652e568248575209518e62e085ec8c6b18e431a4b8789ce1b1235ac4dd0d692e0614e831092a31d1c33586ae8ccb155c20244458e621cdc22286648f6f177caa944b7855a4f1a149c7b70525047e25d84b7023e0eda44dc391071a12da3edc3910cc6167a3ebc9590b3d0a864a8859e824318cc0909681058203545c082a108562e72150c6330c7a2e1c31d85f10e52187439b8759036e0a845ca84c9074615cc42b8853106e2084a24841316de0624a4a86812cea2e8a150c1b70eb218cc4ab935f15ce18ec2f88737022e1f5c5d193c305b21bdc34182a116dd048631996810242051e21582c0824318cc06a863b0be25a04394873702420a0c0a38d6b1705051e31e968102420a0c5bb8b7f0bc6) (ReplayFast.packedGroup 6 0x382627f84509c0b3c94b9c4df1adee53da6f6c5ab0b4e16b49544dc9a4c648826d4c5930b1a17b26c2d4cb293e591a6b2c367023259a46a6c693059533fea488172998318b432847758eea079a0efc1df0ee13226644815d1b0a330467f95851aca3474704873506ca1cb41b482471b920bbc707870f0dfa2eba644ccff1a3a056c0418249191207ec1568da8991333fc6b28e092b0a581c3e192c302b656f46f68d4d1be233fc6b28e092b0a581c96888731a3a17f411695451c0a32246ccc4152209322667f8d651c125614b0387c70f2655540418d1d045a32246388d3c9a9b33fc6b28e092b0a581c96888730f8e1e0c3c980830bfa347411683e52a8a101c7029105191231c4ad44cff9a9a55f46608d1d1c121cd4396819303360da41208dc919fe05cc0af8e0f0e1e1bf454a4d4d82b60d9c1b18d4d04d609a413681dd17b210b451e4d4daafa3304aaa8d1d045a3534139826f048237246cc887b0f2633fc701c02d02be02426ccce092afa34741168365048237240c9819b06c615fc37581732e653536704957d198234741208dc91b3235346c24df78f2a21f49674d9986ca0d9c1798df71c1e568467f4d4d9a9a34741208dc906d20d94a9d8df11c1255f466095550bf60e1c68e822d02b607340c9819b06ce0d8c67f8173005a039c0af95a70f161e543b8887d03be18541388a969a9b38242d48e0e9a3b0da41b196b516cd336631594388def13543a885e505ae077404986f7112a0604b294c99839e01ac3b846f58dea380c64c8d1d19b23664aba8e8499b708b4b054cd9b04a3a1264cc6f51c0600c468e46f587fe0fc466c8e3b1cfa0e1c03685fb1932001437a802d1a391bd674298271c3e16a472886f51a9a16fc3c08d991a391bd62d4803b0dea116c2da85c7277607642f886a1045a190433a95890c29326673e83f11c7617ec1ff8cd900da0e1c2da803b0baa15f42d18c611b3200b466d8c991ae6387c37a845b1d0a39443c08d4d2fca0764066822d011a56d40824781839a1e0266dc3ff19b21754630802d1b3239f42d1857d07e238ec2fd806d070e336c1e38497039a00343d98e511d09609e2b28567300960962408d1c99b715942b3803f0082336a6ccc0e901ce3662728c6570caa36666cc8abf1ca1498e931846924a9110632a8440b047608c81e84692065608e240846b22ed60860a780fcb03f071409a581d8ed61942c0dd49f01925f7ac0cc52b03624f02c0bc521115520d64218834b02b0da431d8742b00b17141d9415382a660121a4c3492905604e08b95fca96752cc3825811838e0ddaa31c70528c65b72c07c2d5114160362ef86acb01705543738310b013171469a580790e655c2c02c14f0045600e1748136a8970554a2546e38a86143a36fc6df0dc6167ac00c4df18815ffe2e186950b3d5ff623d8e62aff720c444743e98abe156c037860107d15fc61f097f12b995fe62558450afef1d8c34886c0afe7157c2ad97f2ab9b156c2ac97f68877156c2ae8655087514be2ad855d0caa119429795cd087514be2ad85590df6119429753d98ab61574234865527b2228abfbc6fb0a5d4f669ec843a87c3157c2ad85fb07c15fce03683e28fa31f44bf957f582c214c2bf9c55b0aba03a421e57f1a5a62122bf7c76106f15fb6280845708a61a54a6457eb80c24dd2bf4c5fb07cd5f9e27097b4a753073c9d45419836e5062bf2c03500920192bf1c3670d261d0abefc0552fbd447e2f585e90b3d3b8688f9125078e3b82bf0cfd11fb60efc7fa57df8ba20edabeec69909795f6e1c8844727c5535618194d4af9f18cc97097cf04b55f662c9858d0be53bce7798eef077a3bb2bebc017018607dc97057d587462ada32dc65f0cb61d0abe9c6950e86197c25f57d1a0e24924233923aaf9f030c11457cda6e21714027805525c15f2e2e381f6a56b4ad417d57c98e8e1b44a3292b50e095f1e36785210e0536e619497149b6f36e46db81a8af8b1a3c346859e83930b940e457c3822a07141718134a8eb1a74a3a949f2f830b74b2341c983921db498d57bf85d217d2bdec69109b61b02972d5a725ca0f92bddc76722395ee63aa9510af6f15fca468000af6b1a4425e48518b5a214432b8928ad635ecc57c8a1504de2c920a3d6b10a9e10a4bd3817b068a051ab79c3b30b9217343a151b1ade646c2bd9d7b3050e09c450157b395e209cc50457b1a8d2097c31e85c8af5f1d94274857aaf5b008c9f1804904bd5eaebcf93cb2c715ea65938a17050e2d62bd3c34f02f55e9694292a509de4a52bd1c38f07161012bd0c83b10524d72bcfd75f249d5e7626289c8af371a042669494af33165402756b1885202ac05096b105815e5e290866b274d5e5616e81f2af27012c0325791967e177c59e578f85ce0de2a37c34b28dd5e3639887250ca15e2e2a88714af130d542aa9787815605eabc2c3510e295e0e17492f4821317ac2f4931c820704240018102af0317142f8577f94e22a0c1388a7694eb0c7453a577d86864cfa5f2caa717ca0c8c601573394ee2ca41918b0e96735cfc5a0851d16712fae18e8ad0953f2a7c5f5425784ae5ccabbdc7550e963082bbccb4b2eef2d5c2928a80ae7f14a4b9f5729978e5ca2bbac1fb0412433abaecafb04e22c9a97ec5a925f9568601695a0a623146c98856db843a5d7260ec7511839))))) (q (q (q (ReplayFast.packedGroup 6 0xe348f091ef07823c62c31c8d9129209944b45861a90a23e2c2fc38d071e1874310841d136152160bd94851346617c055894b84f6252aa42d48501422374055827f938e09fc4a55859871a0e3c05880b330b1617e05088dc8e2f032438b585d837205da6a6c2951a99616e4c094f7138161664d8871712d9416682b905d09de4162c2bc58b0b2a17a4660556d8d9e503c3a3866b108255b2c2ac65f08a1614e1a182db1cf94cae18e86d12655614626a967093db2a2414089ecad3306e4b4c584fb09e2d542698b3ab09f13542678b3eb09b0c74b83584588425f7ac20d5f302e960ee48c8b0f165218a453b4183b076060abbcc11709c254cab9fd73f2ef160ee02580352f2602fcc1d95f1a97e57c412f583b86d2012c01a9793017e5ec40e0886d071a5f7c95b94090dee0b7403d94faaf571d0c283955eaf2f108cbef575d80964e7aadac3fb2ae753bcb43555f8cb6115aa77c1c30ed653ba0c1c04b03064e7e01a8064a5ff2bdc1378b229a6b0cf49f94b39859a1bde2e6869d1a690ede9cf944c86eb1a0c37b41838846036402583b7085a6134c20805907420dd42158b3925fe557cb30984b09aa17940c183d7101e2084ab98bb7289a2ffaab9c26d2ae62ec2aafcc1f04da2ee297fc58b00c61db259cc58b00c65ca43b6d6c303b10dd602583b70b9a162cae581172be210b4c26806303826114c208d7300b20e841c6955f06c621b4a5b94910eda0dd4260812f095613741cf95b50e8a1d842ab8b3916aa2d2c5ab979716752ce659c856b10a62084c278e052f564e9c3538afb289a2cca1bac1c106c653ac97f837505ca548a1bac11706ea04d23b6c36303821db499f84df0af64bfc3848742aabf2bc4bae8b1b2abe5134412881107ae1354c2152ff822e018c0e0874310da52dc9a2983b25fd6136215836b308201641d0842d2e5206dc3ac984d2eba13542b9881d10a6177c4108af9289a108c598584f96565134579575daeba2d62c26c759036e0a0c1348bcb309713542f2881cb09313749ab584786a20922c22d8410bea109c882584185d2037cc20584388565ca2c20d8410846572ac20c4e1307f045c09a583d8b9a1a4469a43038c0e0c0c115583b90da1d0c0a89344b073141c248583795e2513458d4a5d941e2c7c1438a5cb06760cc5b35835ace227aab9cd73906f960ce16095bf824256aa52ecc0f168a0a0452e547dab7e51f2c18cb27162e0c745ae56d194da0a04610566b8e4e4c6a60cc283148d2fee1408c1897d7294450b827514590b16162966a95435b445f58aa106522fea5f5c31b17d560beab887c111255ea62a3848a980f5ea4603828505062942603ca6b0502307a52bca57167a0a04603582d850a0a1c58e582b855a0922238d07308e241b2003c233049a17f4af38007042560a61559146a61b08ec9865807a5a2601ac12d82508ea120484b5825a14a11dc94f56c385ca5b0abadd75b176609b460356c9ad9209ac1348a46ad932ecc1408a32946f04ecb648a36ae73064412f56c984d609a45274a37946e0a045db56c38686548a9b3c34526cd3e367c68492ad6b028c991568994120b5450256698486576ab29c2391c05562e177958b042958069a48102ab5702fc12f558d822e1a4427084ba8807050420140b786c202dca26557d836a5a22ab5c75d27ed557e2ef96c8a98f045430b535183865aaa145c7c30f960a2a737c1ff0c9208f42de85a303c609343e192c30eee1f2c0f285e705aa55aa733c4152fbd39862f597c48bdb16542c785ec9c9707dc9b7804d25991dd612687749c63485c24091e09bb71a4cbc14d91852a4f726b5c681099a35aa6b8c2350c321f049a84d13827e0c8c0b44cd38a4a531a2fbc761069a17da201c1b10a3e4ce4a3684f883c3078450c828716510786141828514a5077e68984031bb6078473081df1b2231b472587350e5a064c0cd816308ce05dc7378711091a56aa201c1df055636420efd55f1bb6056c0e6873506ca1cb40c9819b06ce0da468980e703c239840bb8163080635c4a9d957d1c62399c3898cd3070e01b411f8701005a4bac54d8a9503be1e2a201c15b06ca0da4ac641e183c232242018d132abe376c0c9819b19a605cc0af955f2c015636177958cac0339bc6ed815b0e6a1cb41b383691cce1c3c37e8a871536077454a52eb80da4baaaafc1a103260ab409a4d6f88f6585a0f0ce6703c239ba0f1c24d2c0d07860f084811a2507862d5838306ca0da40f08d712a7638c4abe8cd3005e4d5403687fd100e1e8468985fb02b6078c6c88c6d2abd078e3e781cd0cae039c430877103c6351a0f0cd132c024d546b781e11b215806689839302ba56046c84d6f81ce00c46b741e18bfa16ac1c9838302b60734636815d1a26392c017806b26aa03a432a87fd0ee24b4443081e12c0d56d60e1812f2635522e2b2948aaa1716542c785f286970d2ca414689a90e0a9a342c7e30a561b4409f9465064654b4383932d2a161a143449318ab5304fc17a4349837a0d22aa7c65501d2553a0a7c14f0896144217fc2ff054d561619b9600aaeb064c0d08132aaab19a43078702a4c7065c1884f258dba1d7c1a0871289f715c4a3684fa9d0b1d9cbc74e7d8ed60de25c0c6e1170139461a597ee9c77071ca7e4e1f8ed64472707c0bf21a24b340d4863b0c2d01de11180772d85) (ReplayFast.packedGroup 6 0x22cc09f80b9071e0e443d7810b26722694087897d016a269c29b850f0e5e4f7c16740b580d225a41b08685135a3cf43a390d70e62388c4d49199116602dc09f80b90f5e4ac499c89a510d2205417681590dd60e3429284f9016a505c250854709ca4972958ce23083e26a28ccc55f233102de71189a9016e26940c0c117314902de05b818125621a144d687470e6201a44b4836121ae3cf41c8838f131e512c4d3855b10ce20dcbcd40b7a562435c1c8838f131e512c4d3852502821a144d687471e7a01a44b483610e62156c434881509f250b441488b31c4626a405c87af267202dc4d2533982166292958ce231352466620f89a0a1af0e3c1c886d13105388e3988685135a1d1c79e806912d20d841c783910ab206c429598930ade214c42d88692a5a620a398c06912d2188c31589ab08422682342c0b9013e26a43a586850e62269cc499889134a01a44b483612cfa043c4be869327be5e0a05cc06912d202c405c88d908462682398c6850a7a53040c681972c251a1604f89a90a5606c43a5806900360e2c2cb838f0722268c342944b131e04fc19186d130ee2694261856f2782214c42a87e30f4a5474711828f08da12049ee82e9233207e44be82b321ad1a164d1809f13520e444d3988f058714ac0d8874b0986503ca36856e813f10a44d5809f051310ac46c409fa56201a61618289013e05f44d7943f131e1b4447a813f0e6262c44d587490c7a2684310855f1186092c1c098ad045a10ac05189a9036214ac99c93c517fa214c42a820f0fc654b43d2888d0492547433d8d130d0a0ab4073802d12fa01a4a56543f85860a2404f817d135e62c44d5874907220e3ca2589a711ea1494398943f12921844a6988af10b610acb0689a8a87f0a2410b833701460922398c289013e0b0c0be89af11ea02fc18b83230656263c4a4943f042e0964398830f052a4e52161c09f051262d4371933d066a007c2cd95c50452508439e80bf28ae1d8488e81c706d200842cb8157058606a2c5ac289085662d229cc5392b5962de2a88490b16b62d44a48289085a09e2c5ac09f11ea26a40d88289017e0e2c1c6838f072262cc4c780a3080a1464c4685430aa2214c4d389a3108222ac4d2975729ee4e5412f58b3aeae50fa04fc289315e0a240be98ad013e5e8c28c987f134e26bcc5889ab0e9218f44d08621017e51ac4c786d106ba157c1c583910856154c4d489a3099e15aca0f885310d2210479e88ab312162c62168288b15b0a2421698acb15f0e2c1c780a10aaa1012c56c28902fa09e44a458ab8aea24bac54d6c311d90a2614496c327c159ae0e182e1022a59ac16558a7871a0e442ac855d0abe26dc4d984df252162961c6839109be12e2c51c917289624b2c50c98729ee273ac4fc8d329ee237ac4ec18d06f5626e3a884d50ad562660e1960ea7db1dac9f65897868e5fbac4ac38b071a0e44932922508c64962c45d88b13c21d544f2588b8e9e1d444ef588989b63d52bc7c76706865e3ac32c3431cf95f4647894f711f556b61c783912b595a2e314960caa2f545c296852b1389545e47c852711fd4e0e7ff80d11ea54afe10b824885130a243199884a523045c25c4f558d22226a79ec38d07221a0c340897d29ee269248ed7e30d2225f44d284c3021e4e0c2b64289b10a190446c863d134202cc125838b071e10a44d481b5123a10140419291129202ac47a8289135e1d2c2958f3c8513624c1c783910dd60a2428f9888851306d4059856d10b21e5c069805d1eaa0a242bf87cb10e94a46c42842913520e3c1c5891d11b218f44d09893080a020c00f8015072208b4056986b134e4afc4d7968b1346146ca8b97d1213e11ac948568b87160e442485517836a02cc2b688590f2e034c11d805906a6619295fd86b134e020c31e89a1036a02cc3a5851d1e7b3cf495f4f5587160e3493383c124913a96c3589a6923b146431e89a111b2621421489a9036a02cc1c683911d4a15542a28553135e269c4d1874b2a2e1b3c42b88111eaa4afc0419895135a5c1c18b82391292092410b898f1cca2694a7b897d123a0b5cb214f5591b23cf602e891c9d4b146446c84011d4a0344c428429135223640da88f5311a215c408851908023a94043988b1352624cc42822d0c82006c2c8838b0b2e00541c6838f072224740329895135a17cc2f2968b0ca23cc479e8f550e4e571c22d9724b12b624c31e89a107221d8c9fb85d52826623ac49c39109aa1324c48c9ad311f56344d2588d8a3258342b689af099e15444d14ea58c7a268446c9885085226a40da80b300360e2c00a838d123a019402e8ea501a63a8c3cb83bd10b215b2c45c94911b209dc48e5515838a5452c42d88512396226ad689a68a7714ecc355887838a5ebac42c9ab050a2362383c3230e0d1b8e1c783910db61b8ac3fc54530d518f631e987eb107263c367944b134d62061d194490992209ac3fc38d071e032420e587db0fa0a0413488d0b0fb23341378910b0f70e2c1c696cb07160e44c379879a46e11b4836586f871a0e44c3c83bf30dd61e6947846b213961de1c8958cb0eb0e8c21089b6b0e70e4426784d3098a2784ac689ceb0e361cc9f0528987160e449449871247d61ce05597a2b0e311ac84a586fa4ae11ac83c586d8e5e5c92c35c14b298161a69238f2930cf0f1c91158658716)) (q (ReplayFast.packedGroup 6 0xca44d64f4b86b60d8403489729e830e8ca264ea593ae512c4cc4e238c42188c4db863d12e5153e26284cd0a3227244e5854f0a6e4f747528e23130210ac214841f02821b3c1af810f11ba271c4d881ad0e92062e059862103153cf621489d108563c9e46f89af850e09cc4d74ef38aa615444824ed58aaa23fa69ac59d0b22166c2cb88ff13320a840dc8d349d87151c2a78ea5898a23e2711c4c513853676b618086935f01a44b748438c7a25b224ed8731381126e3ad870e89330e341c8849b093a47aa0c5c55b03161eb44348843093126b67428086935701a40438e8512ed26a6260898e934f188c4dc49a580d225824d1c995289627324d0c6cf0e9a1c124c7c38d07224a424bec4c9138925a613d88e292b306743a1486b87160e44435928908ce11f491a486b87160e3c1c8906b0916420c846909509de118c435494987be236611693e088bb01a44b643df8716117492288d908ba0e2c8ef8391246a0f7c92195a120d523661c5845d248a4f841ef82ad05560d0c4a4919b051241ac8b08087113700b4127445d87be0e3c017889b08ba47e415682ab24fa49fc8da82892746420c8b985a92aa2249222ec89b071e49fc44d83df005e11742d683990b5a226c22e8391071e49c4401887f2e5e1bf493e489b913616ac46c489b91b20f7c036802f0c7e006c2c88597002a0194066808d0f2a201c43e96170ef619042f8889a91b30e3493083bf11b24a721efc01b0c7e0f7c9f080152bc525262d685a924852476b98887891eb0b4c4b043df87be23647fa44f585a20b64c32808687bf0e2c1c685d52fc223d41ef8289274624941c681ff077e43821efd3e1048e1644992838f272a4f7c125806905ba13d41ef891d221a0db488a43df87be472a48ec5a70c9260ba47ac5d50b220e041c5838d071e0e44910922b246a3f442dd932524864484b91864911ea4f7c12593a90caa491247ac38b224243640ff824d126a4d0c48848d98c7e006c2c88597002a0194461c42d0be1226e1c5838d072237241df928b08d24a7a435c38f0722270cad694c130d6143c4e5818d0e4a15eca8b47e5a8ee021a175c2eb010d1e7e98196148c7f0e2c31f8f270b22165c3cf820b040e07f4920919b21b24e5416f85f28f3f0e2c1c6863f244216442cb8f310be217cc2108f550e611a163a5967a8c7f0e341c583910fca0f0492a86850c7e41dc8b58dc90cb21e7a41cc31706da021c3b383788fcb1f940188ec28fcb0e3c79d83911e820e341c58f310b22165c2f893e10c8208b47a595c727023b0a398c92b0746247a342c63f05620e341c58f310b22165c9ca86850da70ba42f94685871a1a141e0916b23520acc870468587160e347798f0505663b5231fc2a9026d0b2614a82c9058e1cbc93145af8eca514a27ad1b506da47e2250c6230c4226ec31e897688bb0e2c1c78391245611a493843df86da483a1d3c72f0e4a1b121d2c4ef1a650d062df970285130e2c1c8845f248a08de84d846b251904364c694f713a902e611b8628816b0d7c1b08960813f15b4429882110ae20dc034838d07221b8c04f897113b618ac9ae89cd29ee26141ba892c813f15a40a0809f0862021c2c885970be6607204fc0870ec201a4ae2842d013e25d449f89770c423e9411e823b1b39027e2b68853104251341d180b5013e178c2ef893a816b0e341c889e513a253dc4c483751269027e133911d2d5e2564168966f1281021e03485910b360e041c58597071a0e44461896906c202d44d78087013e26a42ac9893051223d40d88341045a02e439884230dc6043421680a31342269c4d5863f0a3e1d54b0d95ff29a24b9ca0f8853074a269408588210aca12e425f84110cf61cbc39d869107ba21a496e89ad0da613d47d285df247216ac8a24341929201a44b48087085a099c4d54289816a26bcc578086821b02d44d786e3134e021c09e8141028623d44c78555068220e2043c069255e01a44b488d9016202d44d7836111860e041c683910c821d74398845d13460a2428c85550a86153447a89a7135206b40a0855b094210844d0988d10ae214c42c885b10421e143cb84130822042c1d283a707460f7c1ee89a50aca53dc25f897d0cf61cbc39b891d021a26b43a888690da613d43428089010e003443e87b30afe176c33683950b5d1a161c5839101a60f047e744a188020a2622e89a3016a26bc398806912d223640588361071a0e44ad697a30852269c04189a90842156c0da851b13420a24c4988f50ada05046ce8853062e20843c2948f0826042c1d1970488bb02d44d788d90aa256b4bd18429134e020c4d481b531260a2447a81410a3e367418b8714851301a434240b78982117205ac289016e26a405a88f50a3214747524289816e26a43a584a111b206d42b888530fca268c43580b7135223640da806912d21d2c2ac90d706c20e443988865084219ec79e89a1051226b4a68988e90d76214250c0b713521d2c2ac90d700d225a41b0838b0722128421689ab0c4602e421189a1312615aca0f885310d2208479e941531211f9605a88f50aa602d447a80692f461284342c0ab30c5128605a80a111e9126624c84f885131304261889b134902de05a814711e902d671189a9016a06b414440b5816e1a144d6874721ae1cc4034896906c23cf471189a9233221ac3f2951d051e) (q (ReplayFast.packedGroup 6 0x34c02e893a894b12944c7842d11ce0a0449d44a59ad6278413a89c913b6146c21089bb02ce27a42ab86cf085a239c4c58e0713a6215c4298435106e210427c81850949262e1c6839129ee262c3678d6b13c209d44e4851b11ce381c42988411e6613e409e8143133a0ce40dc840102e53cce6b589e11c0e214c1af86cf0e9610844dd8d6b13c2156413a89c902ce0e2c1c6838f07220a24799846d08d648cc914840910ca436633d97249e6709d44e48167051210844dd8d6b13c215641c5838d071e0e4479997250cf62194204906708d2422a799c38b071a41fc23490649ad710a46b54ef3850e239a6b5c275139257e477989e91ad6276c29d89030a5a14dcc3d4ef38a72276c6b5c41f1ad626ea6cecf291e660efc7a74d6b84ea27240b3838d072206044e983a3086a49542ba92570a46051c4814d3baeae56aa5b1c5e505ae59321a5c1c3069515263af8548931f4db40434275931e09d24c1c8531042215c41b8982931f0e2c1c898b693075e6c1d18189081d257e3a895dc902753ac043410d871a0e44340810c8a830e3c1c888652a5a1b3c752427587160e4413a84e52f5113d61338900865709cc4f34275865627a44c789d50d02204c3a8893d02ce179413a89050362150416c8069010e25e40e184f5084626f4460c62b29a115060d886ee84eb24f42a094e904e915064c789d50d0206e427a815912be0d3c77993b089eb24f42f2801b002a23a4032964d258a0b5c4c6432b9026263c00d80150e960cac0dc854109ea24ac49d892d0d021b3c28e898300ca233446092c512162454c40891f1b3a18f4c3e498382ce260c4d5c8530ad5260e4958167104220cc211891f26ba1884216893491831d2c2ac8167003600541c6838f00ca23349629511122a214c1af988110ca247c30e827b083a021c0cf94e689eb15044c784f513a6276c28e81670b3a16442cd85971182021c9ed885710220a0c4f28983262e0c9c18e828104d21f5c4ce88e7281a25da4c1c1b902ce006c00a82d105a6262cb55805900ca109c4dd8209282523061b58b63068a1dac46044f58b22165c2f285f309ea0b4416c82d700d2021c9ef8b630e4e1dac97a898904da258227ac159131e116ca74808709ea0b740db94f30dde23ae341898289eb06dc1c891c1209a03a408194f30dde1e6433e8d3a8657204c19588eb1206263c47d84f50bca06dc16c86ee89eb23ac034808711de070c172826d2c1e2402195c8130e96263c0b381b10a5615bc42b889909ea0c5c195832900d2021c9ef81c305ca0dec393876b25ea26ac6ce890a935701a446089ab12de25d44b082d71ad526ae0b385e504da5a744c448c1935609b44f244f59026263c2ce85910b36165c46c84f513a61f5c49d88c1137618f44bb82691b3923060b3852b0e9606c42b788531042215c40883a3289a25dc03496710412081ca0944f591b2263c40981670a561d2c0d8856f10aa2234429882110ae20dc40884f51256242c6ce836b2ce25cd41688115118223349df805921ae247c9ae94130e3e1a9c38250d78c7a109cb9348c182ce59c416888c1121614ac3a581b10ade006c1c08015019a0a1c032987d0c5224d40988633122e0644a1e44f582ce14ac3a581b10ade215444687a510a621044c7845b113a435c27a86cf02822214b8a941d29a64cb49e4806d005a03a4082879b0f1e4c0c04682850ef5435e1c8838f28964f84846c59d004201a404393df03860b941a1837b055e1c9c97a82a689eb215c44c8167139a253c34085e50d660b6427a806913b209b44b8489d85b259c2409c49d131e273c4f1855d13c23f443a38f4b02ce16442cb892f0be6179484689df1c460a1447190d700b2108c4db94132cbe203c409889d2de1435e0e08747258a261c08782d71ad6227c41d979b084626da846c92f0bca0e3484690d711c60174c3a8f34a1af059c0e08427258a26dc4c3939519b24f5c4b9508d925e179400d8015071a04bc0328427136e0e8c8d682d91c3e021a4c7c4dd131d41de7e88f4b02ce388c2ef8b2c8a831504c354ff5810e1dac9b94fd1871a0e44340868331413f3e19c94bc9eab15742ad89cc9e7b0a541574d5986464f324bfc38d072225fca7b89b2935b0e341c8989e93531d440b3838d07221abc6ac810d8d0604324bec5df131116be1c6839112c253dc4b7454f871a0e4434086832fa112760b3894888c302acbd341bf939a53dc4c2418b877e1ab20b3c9a909824e8c0df84c1031611842d789c5098a059a245c7650af511862a78f3d02cd06fe0b384c30ad225f20b3c18b09820e2c1c88167091627020b3c1bf11f6062c260838f0722133c4e781cb038a15ec04397af0e8a1c943af81af13a6143c4ea89cd065214b4335846102cd06fe26089ad0a9e062c0df849d098a13040c581bf12fb153c4be49ad8a9e3cf44d68147139d3cf6266979c9d8706e40b98757832e04d20c5c4c12746062c26087571d86263c4d64ec38986132c4e449ad938213444e94757831615a42608f55099212720c5c18b0a9f13049d14499a8de021a0c5cfcf0a9e3b0c7e88f3d0a32153429b89cb13861b3c0a084cd13923a144d6842b0852107c043849911ba271c4d8835b035e1d5c0c5454f9e7a1534155854e9d873b0c79e4fd1898a3cf6260898f1e793f3ec3989c484eb09d404349ad862e) (ReplayFast.packedGroup 6 0x148c29489dd13c65304287841f0852065c39786cd137a279c25f855f0c421d3c4ea97a110d1032e0ac835d017209d41c6838f07221b443a380cb0a32545c292852d085610a44e1810b11ba271ca60850f083e065c0cc872f13626164c2f84bf0abe21a415f89c08197032c13a80e5036206bc0d689c5010e072446e40e58696629c06582751362042c19180b90e8e1b4409f835d069a25b403484390c3a1884312862709321fa407280af0f5d126613a80cb138e01a4462832301721d1c36881670702217c458856f0e0a4cb438389c50cce218c217930311ba09ec30a40e5864604fc3d487e902d23564a32806b005a039411882132952041221cc3230e8e1b4409f835d11665a8c3d487f90fd219a40b48d592c66226ca8e434d86461b4409f835d02ce0e2c1c7862b116621a43d487e910b605a4a33856f01060f7c4e2857508090d2e065827504fb18f4211842112da237413989c6819702e433580cb0e8e0c8c368866b0e0a22c43fc827d05a20b94b19808684fb0e2c191866b07224e5c0b382890e8e1b4438288a70fc66064702827d05b262aa13ec069010e0d0c2ba859d0b22166c2cb897328ce0a82065c38b07224e9a047c6e304ea023c2158429019623744e3827f050e1262065c08f019609f42a684290302148cafc986f017209d41c58391246e491c2ef976c84fb09f404780b904ea153421495f90696051c47c890111f6177c1d1989486970604047427d811e09f420f8291828e23da13ec0cb011e02e413a838b04fa26c4291854d085226e4afc85df30de491a13ec41f011d099621a89b2821702e413a838d0722231a065c0b90196276413a89c3011e153420f95f9136a177cc4a83a303022732065c429011f02e40b3808f0eba032c4eb875102160f7c4a7842d11c206d42b98857113209941a5808684cb02e44eb875104ea059c1c683912e4a13ac39b94f70ca25acc4c2410b821610b4470410b84f601a413289708197023c17682750042006c00f842102162714216827d00d2021c0658363052212740ab84eb038621b213ec10b085a238c3ae80b904ea059c1c5838d071e0e440d9827d080a3b5413d831b07be13acb9294f70e6e261c6a196ec84fb10b4200987111c61d740b3801f002a02b413d83df06a209f4389410b884209d4085834d02ce02e413a88f90a3e26c404f831b262e0d5616c8924813f06c413a8167071a0e4404f87372e4a12721a6c555315e521446e834d06aa252c043410b82160bee2aa83530e290a462aa827502ce0e341c885f70e5e5c94435410b8a3602e4988875108421b542ad875d06ba059c1c683910216153c47b88fb29ee23c4148806911de18ac25242918ea24f6c42b885311322194aa9861d1a85042e28d81430daa02e40b3838b071e257c42988550fc621043d2943709f210e421b810b049601a418d93cf1afe4c5498b82fb08d601b416a93630462084c3e282908217146c0b380b926224db4043831b262e0b5421685af04de26b2047c0b904ea0e341c8808f138e277c4ec93110a362744a7b8989131e059c16a931706320c6c4ab97891201023e047898f050624b2047d88b06ba02e413a8167071a0e442ad86d5011e3f444e28e2310d220ec08589b70c8e261ca7b89cf086a0e8c5fb46478ab6622c71180b91fa2219444a816708621edc40944a1886a59fa085c42311c618f41398972811f622c05c827502ce042c25084230d46188431189b112d64c4428d806912fe0b549ed88570c8e023a351d88b017209d41c6839110861a8c463c6810d06616a351c6d50ab60d740b388650d46214c47c96fb0aaa52141a680869087622c36a855b06ba059c28d856b10a6219433d87d784ea059c1c683912e4a2522252c8651355128636a855b06ba02e413a88dd2622146c4d6868309422194429989a8943188431188db0c7a2342085c1430daa156c1ae80b904ea059c0da97b910a6042c3408e650941042e08580b8894321943108623108626c2085c55b135e059cbdc885f10a606d41c6839109421f5c432867b097e042c3d780b1016612923ebc6210c4612964bf863d0b5d12860b397b910ae22643db898e866b18843158974837f0e341c886810d0606fa13ec275071a0e44c3640b984fa25dc6b589e10ab224ec42980b931162794250898b066a219433d827502ce0e341c88267094909f605c89e500d209f46b589e10ab224ec42980b931162794250898b066a219433d827502ce0e341c884a4866b02e44f2833500d23bcc19a8069118e276c36a899d0d9e27a405c89e50b3a16442cd859704fa62cc3eb4335817227944bb833504e2021a19ac977118e276c36a899d0d9e27a405c89e5066a09cc99e88e693170d6c1b0806912ed24ee6b589e104ea272446389db0a3602e4c45890382ce15aa463c8c730fe240a463c275139235ac4f086e313d20e441c7944b133a1b441ae80b913ca1284c45855902ce0e340d893b30646214ca5088650c2219ec252d72507bd02e66b589e104ea2724463816707020e3c1c88641094a512c371899d13d21d2c49d8545120606c49d98323027e214ca50967b0fc602e4a32493b9ad6278425286e313d209d44e4852707220e3c0b3838d0a1e61b494444a5894a35ac4f082751392276c28d84211376059c1c5838f080a10b404188e7016606d42b688590f2e)))) (q (q (ReplayFast.packedGroup 6 0x26dc3a3944b0ab2149c0fc89b510ae214c42a885b0d9e20dc44c8841111a5f1c3828317030e25fc340827d886a062e25381852791061e3a3816706be1a0c356886912a2190c16882d5137239f4043410b81de008405c8167071e0e44214841f137257e44de89910bbe19aca25929f136a15d4bd240ef84ea03bc13e89b081df03bc13a84290856271c46e828704e61172077c27513960e3c010899307160a2447c8339063203bc91991dd0dfa48c2077c31902ce02e413a89cb07220e3c01089932896270c4e2851d03f2214c4108841285a061c20786cf09ee03bc2ad874702160afc43286270c4a215c44c88c50702062c33486670f6220c44c1843e831702e413a89cb0e8e042c0b3818a863309d44e2828911f2059c05c89cb07220e3c01089932896270c28e81f90ab61d1c42986cf02160afc432862b12da01a419c8621138e189c3128855111a23141c0838d08121034190831920fe02e43a38275118a0e04334866710c21ff41cc96170056595c21688dc86430e2c1c6922923b61bf491343198d9e1d1c018831913421c0c19395c6863319a43339116851309d41c8838f0042264ca2589c30ab602e44e5874702ce271428e81f910a61b3c08582bf10ca21543d2884102b222142ab8288857f0d6c1b0845c851309d41c8838f0042264ca2589c307ba147446280b907020e2c1c68627081218ac911926912da19a4333806910c236e4108c7fd25d907e63a8856a8393059c1c792830aea49fa0dec6dd067e4e720bfc68305aa1aba065c38d07222654a7b897a811f008419d83511285008604781470041023e01080cb011e021c21588cb050e10a448040e587823c7a047c0cb06d601a447782e526820d0c476842909e9008601080cb0172023c47f827511f20d2c043866b2a2e1d1c36880e52d8623b419097070e0a05fc95a40e5819602e404788ff04ea23e41a5806911de021c10898a88043023c13a81bd30d600844e289d70a420a22010c1bd30d6023c06580b904ea059c010986113861474072898106320d140434021b0d602e404787470da2167417681670042007c2cd866b0a4e0d2c0728069054e08ac8c0913b05de0afa0dec5190172023c3a386d106ba09d40b3854501ca06f408589c5130215640fc41bd8a3215140e480b9011e0e341c88289037a19eca4b41bd8a3206f42ac87470da20d740b384a4837b0d2c04380690cd614643a386d102ce0e341c783910c3a06f419a841d033e15ac25f885710aa1c9c44c888d12a21c14168831727f10cd619a89a712d506f61a58087037a1464368834d062e520a1a6c66b0e8e059c15fc705057e22ba1a5c6d1036e613218cc31d05aa4c5a144c08f017219ac368838b071a3f444eb855b02860a2427c942d0632277c21089b706961024914846b20fd0d2e3a386d106ba059c43388651132229c4a8969705a23fd218cc66b0e8e41da144cfd10cd61d1c368835d02ce211442088151132229c43489512d2e1c1471182d1010e0c5c73e89de8393039404780b902ce0a240e489cf1fa2275c4c384a1106a605a0e4c08f01720394144866b0da20e2c1c881c906425c1c0db8087068a4e5a144cf550172023c3a386d106ba09d40b3810b138a26040fcc1f913620afc3fb88690c5625b4034831d0511039605c808f0e8e1b441ae827502ce0e341c894f71eaa039408589c503f226c415f87f710d218ac4b68069063a0d543fd42bf90b615aa0fcc1670c7a108c210896d11ba271cbdc8623272103961c6839129ee3d5405c808f0e8e1b441ae838f0cd603944e78fd113ae605c21a881524ee496c43484091c4626dc21089de81cb023c05c866b071a0e44a7b82b10e8e1b4407289cd0286072419097070e0a06dc45380690fc651742d741c984ea059c27583de81cb3d5404782ed01724c44072831d064242344a740e5a6221a0433587470da25c1c38281b5036e229c47080692a5a108c4b8862b1369023e065808f017209d41c683911396241407294f713aa051c4f1931130fe2772072c08f019624141a582bf011e2634065890501ca02e4086827513960d742ac8751069a27740a1851b0392214c4208865286e13e418c89bd0c7a07e218cc4370bfe146c0e48857113223241c0838b071a18ac313840912f201a418c82d5135219b42349145244d0afe04780cb120a61fc15f434d811e032cc3f8904857f023c0658905057e0d2e0a389e2857f023c4ee855b131a032c48280e50172043413a89cb06ba1d4428d81c910a6217c43281f90ff201a4144c2d50ff507e615f897883931d4448140e5871e0e4436686d52b462772065c275011e006c1c585970722032c4e580e500d225e40e4898d03f243cc0ee893c8393032c0478275139607240b3838d072253dc275828881cb02e404780cb0392278c0d881670ea20d7413a89cb01ca15bc429885f0ff20d2c366838f07221b544ee8517032e06341c6831b0ff60b54168898d026a53dc275434b8ea21564086835d10ca0afc4bc806906361fec16c893c857f18ac31189bd0842279a0e4c0b9011e032c1a581c90e9e0afa1a5c38f07221b3436a844d13b9072604780cb0392107c4de41c9811e032c0e482bf8852279a0e4c08f0196072421588e88393157c05c808f019604341ae862110d220a40598181282a2752072c10d02ce0e341c783910a32) (q (ReplayFast.packedGroup 6 0x7c2cd801505c64f746ed8115030e06fc31f83df00ca08b49ef81c1283602fc11483051b6d06fe00d8015037e10b403241bf8042139c27482e3022a02e49bf802101960e2c1c88d4d1c0a032c0b389c511f2264c18d959e830f0084171838d0196059c2c8838b0b2e061c2f89306830f032c010838b0722139c70289c6830313a4be140ef8d16128205ac02102ce006c00a842f0169032e01087e50302059c00a80cb0036019431f80ef0c7a629c1b8836f05a2008441c838f07220a0448f958d09d2139c0598731125624bc4928827310215cc48a88530d26208420987210e3e12a42518185086a52b4c5141818042059c00a80cb0036019431f80ef0c7a0dc41b78391119a236cac684e90412081c46f88e307462072077d87d01970dc41b7836b0042059c1c890d701965c9cac6842f01de24ac48f892f11822442077c0cb27be00846ed826911e9032e01080cb09d21272065c2d101960084077942102171cdc39486c281df0b441b580cb21ae00841c8958d0382127407784e7017e0da41b8836f1072059c107810b030224ac48f892f124a245c2b98e6510ae214c49688370fc6158ca24891527ba045414781a9027a0bd20c0c01f0b3608a41688021107216441c5838f07220824141932504823f1490291e323fa486401796d920bd042e10b93e081df008413c876327ae4e5434986c2819716442cb88c281731f9401040b580ca13a431f40ad8eb61b0a04fc3cd2255023e3a5856e8043023c07780b500421b740568275071a0e4424e97250e4e0cec3874021884602d437180ad004202e413a8167132626644798997132214a44af885710a620dc44c8821013e032c216899a81970084056899901721d440b386210f6e4d7406540ef811e62bc05a408f815a09d40b3808f09d62522047c38d0722045c25f872f0e4e125405a898f016a1c3c18b808f017202b40b389692b3e09ec16a89ac815b060405680ef016a14e405c82750722107c2a6842913620a444da89b92bf2148c2ef928e81df02b405a853904ea107c4d88265136902b605a8539004209d4056842b0a9a10a4bb695f901de264c46e951b04fd03be05c85df312a0e8c79340ad816a008405c8275003e005407783a313820c644ca951b08561534214894d11be3c94afc89d111f602b42ef852301123fea077c391071a059c92a857524ae02d429c80b904ea10a40a395f924b2177c4e389d90a46240205ac02101720e341c7839101de042c05a8187133e278ca2589dd037e275421a842913ce57e42ef83a324b106fe0c380b50302278a0c3c0ef004207e40c3852d039206fc0fc818701de14b40a388fc837f02e40b380ef0cd607e429081bf2dfd07e60df80ef017219ac3a380b50216157c010838d071e0e444cc8f4b1fa2512c4eb97c724de229c2a08409250d06fe05a80ef00420e3c1c881870a423a940c380ef0a421bc429680b90cd61d1c085855f0042059c21495f9039206fc4ec86210bbe3a3459641c9871e0e44a25853b11e5061e0fc816701de02e43358289057e072408582a108121d1c2af818106421b3c3828187114e219434088ea8643042c01083a306330e3c1c889a2830f0a240b380ef017219ac15f81c902160a8420487470abe1c14453886505ba061a15fce6d0aea39fa0c3c181030d0a860b3838b071a0e446e4857524d10a2607780b90cd61d1c05a810b0abe00840b3838f072226647a58fd12896275c3678705115a229c44c854112a218ac4b9806905b224ba0fcc49d03f202d418b80210b3a16442cd85970512021c194832711fe0a840558d34851302d41c880b91fa23d2c3a3810b0abe03bc13a8167071a0dac0e1806912e618ac2a0889512a20b441bd87272e4907e624e80ef017219ac2ba838b071a10a4afc96ca816b0e341c880b529ee15a413a84eb0939061e01080b90cf61a044ca8295288102d60b380b901de061c29381f910ae226401080b512f61a0c4a882d7122d02d60b380b901de061c29381f910ae226405a868312a20b4416a8087021b0cbca9140b587220e3ca258167017203bc0c3852703f22154446810d0ea226143678705062e02d40348329064e23c44a080ab257d02d613a80b90ea2061c07781670a4e07e4367849d10b615a4085855f071a0e4405a89610c5643644344187821a02e40b380ef07220e3c010899f2896277428d81f910ae22644d48569071a061c4c694f70511061e16b893c821b02e4077866b072215a41c68187085a23a414494f7021a2632144c10b01de09d40b3838b071a0e444ea84eb07463722086c10d16c624f20c3c167017203bc1c8838f0042267ca2589dd0a3607e4429882110ae226441b810d0ea215a40858407071a279c21886210bbe4d7435989d50fae0b44a7b8727223a26343db8086821703bc05c810b0cd60afc4de410b8216061c31e828912e6108c21088e304e6277a144c18705120afe31e89790846108419588e8851302e43a881870c7a03bc0b3838f0722149c0fc885711320a242118421057e512c0df980d13b10afe010899b12c609cc46a428982ce02e4077852703f22154446885711321d440c3810b0d9e1c1418b849d01de108405c827502ce0e341c783912e4a13ac33d87270e6e53dc3568951083a25f416882d503220dec0434187821603bc01080b902ce0e3c1c889bd1322) (ReplayFast.packedGroup 6 0xd4c46c88d5187523662b0856302ce236428d8521159923662b1856102ce2b242938ac491ab0d4c2b0856311aa2ae455d48d58ac2158c29585251881232eae78db486a7232c1a9822d03461cac2b08565032a1ce427582e90262582c36148d38aca158c07180e908a6397a465c8cd055a232a468c4cd187123360ca81a302690d4e465856111a223344698521069e0d4c5d048d3919a232c2b08563069e2e62466c8d11196158c1a7835311992346465856311a20d3c5c448d191962344469834f1721234e1a988ca91a3232c2b0851d069e2e2a466c5270a362e6a465c519033a6172464c6fb0dfe379a38dc7330e561c422d0ccf918c21afc68b43d189961c8438d83a30bca16841e848c7802e0192462c6550cae37ec55f8d86918313449d944a985ba0b32149c68b297622cc2548659052656f2281c503307122e6392872f170d22ce345967e866b0c7498b42f585b60bd43f382cb0e4a0cd2458c26f05022bda456c6570b521bf42fe867711124b443e7958a8eff16b423d86fb0efe228a44dc769280922161f292c70ef521ae36d964a90cf06e43ab942a8f7714943dd484597ea4b1c6994843888612e241cc7f710523d0241ac3bd1fbd014e02995ee9063055437383372d4d06ee0dd80a10aa6209e3238174902701fc30482268fe70324bd847e983724e4c0b947e5836a5c1a3edc2d52db91f5e19d9598862b0c540d4825527f51f1619c8f3c8f7705049e487f32c651ede025827689f705040d884fa851708c414596068f5f171c2e287a980ae008a3d3c5eb04ea1b7c0ab478597ba2ad4b378c2288bb06f422e81568f0320c443d477d95222a5c5538cd915551cc60858650811f1b3c28e886510a6023a0c7c53509b215ec0c794d88e07171c2f846f78b7e010c12683ad0f7656f200ac01530ad1bc600a94c28dc7005473046df802a1b7a357c0152ffd1a8e00a8cc082a700540a94685802a33fa336c0152f59191e00a9490821300540844643802a5f1231fc015289d18f600a911e8c6b0054b9e462d802a5c22311c0150c6917fe00a94b68bef0054afd45af802a547a0a2c0150289167e00a94ae817b005405e459d802a53ea053c015014d166e00a935e8133005404c4597802a18b22c8c015271515be00a92e28aab0054999454f802a4c722a0c015257514fe00a92b88a77005495e4023802a008a29cc0150b3d13de2ef952889eb197c27f8458894f1bec2bf44a591761bec3c8879510fe21f433b8587102d128e3be8d468943066c4ac438d83620e321c5c58f071512760d8868489331a0c5b1433f867e4daa22ec6db0a7d113609d97b28873132466c44378eb25bea21ac65f1c110bfe07b82fe881b16b46b742e185c24d42204c1132fd50f7e3ac977a83f301d40fc43dd802a4f8a1c8c4672b650e3e0d893c4871b1d2ca50438b8b2a1f6a1c0c4cd26b90dee26488c086e31d2c3d343558e9a5a5a151c69705450d362d58612866b063c1bd432b822e5f9a15ac6d1036e0d7c2ac813f2c1a14ac42994190fc61e1415a82f8864f1344b3c43218a4622aa18cc2d10ff50bd63978727065e627418842eb8746208441984130e425252049c75101250afe50b8a0f0996284a150c5c727110a462559468851300c42d6955084ff0c4418686072bb509e6a3486f725e908de39b87290d8102de22f92ab016e08da13bc03700c909d600a86e10dca447a132cef11df619647a241dd8b7e1e020b3c5230a5a14a462f40cb836206bc0d68a4c817328dcb584087967629ec58e9671168101a652b982d18322832010ced121920f04863401f803e3c3c1e391e2803f0f041df8f1a802b059c01088d907be13a400f80b9002a0a0c497401f91b2005400f8069127e09b4485406991b2007c00a80690506242a00fc021003e5e3c043401f803e005414382831199007e00a80cb0506007c04340cb8042032c71d80868197032c0ee863d123d077600a8271084625aa065c167002a1d54b7d885710220dac065805903ba028ca8641dd802a1904b9340cb880e059c46c83df019600841c683912b1a139c17489250e62410c8d3846b07a5061e1e39196816b1d8c9fb401ba87a066445c4015802a061c13a80b503ba239400d859703ee00842c885f1003e5c9c05f825f0e6e1ca413c86c2803f00843b3801e83bb077446980b904ca61f446d80210ec6059c1c8958d11be1a2c08794611d25077601087630036165c0fb81670722109c9eb801f010e09a44b0896b085e25cc0db87590ae6215c41b958d289225ba00fd6550041005605a8187002a09ac14089a4802b02d400a802105020baa00ac275002a006c066806502ce18fc05a81870b2e07dc06580210b22007c1c5838d071e32047678eff19063c0478181dd077e3c242f8864d23624b6c78585ad04ee0a04c178069010e3b741818e7c816b006c0c3859703ee24d448a827f119a00841c8958d016a51dc495892f010e6204132891e84ff4f5c4888427123e18ac010816707225634a1c892a84eb006c0c3859703ee00840b3839100b218fcac684e904ea24d448a892b125e09fc21393d7123e3364488427f919a6204210891e84eb061c13a827985d2008213ac01b0b2e07dc0fe80cb07160e3485c83c1216d099631e842730f907e612294d483933c041df8f08837f0f041e691ac830f008406581670036))) (q (ReplayFast.packedGroup 6 0x222444787cf269a58ac08182b302c21d04662824727a9040638d81a702021c441ff8ce68e230d4c2be800508b6169435395690cf2195432b86fb0e211c6e28c819d0afa0654041817518c200b40b081a70e72002c39586c3000a1ccc0d183f10e1a04d46f1873d0d4e1c6c569473d805a05841a9845b1c923a6472f85fb01d256c4ab1471b8afa00141a9845b0b4a1a9c37d954f1cb1069e6b9857d18c2002c28c87330e5606540ce8dc71b5a0ffc65d817502c21c346e086fb11d504062be8c610016223c9a6873d034e04041ff8cba8203002c1a9845b0aca158c0b0802d02021c6c07488cb1b011cf6447934d0afa31841a9845b0aca158c1ff8ce702c200b4080871b01d23694ae78e5e834f223c9a688890f9e0d4c2be8c6108b6040c0b0816307fe15f4630800500161cf40d381a30e7232fc15582cb196e58ac159874127aa012412092cd03e120b62be882d00623182416c57d18c200142d3835308b60e6440387a10726002c28c8491157e4e3c6b9871b077e362238dd55b06a515f600581a3032a04c42be83530e3612144168e5f1cb21bec28c857d06a61c6c242882d2c16118468898271c2e1ccc395870d07fe23ac0b08cd0905b20b446488f111dd23ce27393ba91e31cac39985190e1a609c2b285630ace13bc6188c51074638ac68386551a8a5fec43b48ef8e361cac39985190e1a20b4c13960b08c20ffc1f88ccd1a1a38540b088ea919320b469498271c4e1cac39985190e1a582c23088eb02c2058c67082471bcd20b647786fb0caa34a44788e4309de351441688191a6623246bc82412c1523c61f8871a91df0d4c22d8d3111de03a4b058ce7045a058401681070f321e6c476878f2a7e3522477c3ff0e3523b6969882b19651c6e1a98519092223bc38d88ed00622afc1a9845b11e236946b188a31d3123c60188abf06a6116c2b285632b0223c407184590ca61dfc6d048f186a6116c24f48ed8346002c39c8abf05960a841a9845b19f234c46798ced0b5a0acc478840d11da32ba478c6570aca158c3fe88030f9e21fc6a3867501c61a84a8584588e3723bc1a9851909221c6c47883c118ed23c655f88f101ce0f0463f48f186a6116c24f83c1195123be00583530a32124455f845b1a06384c6c380e70cae23bc082934d111e21dc70648ef9a06237c0168cc511db582c474c247055d237e46f8031005631da46fcd030052322a38dd8271bde0d4c22d85191c5612446838abf2b0236222bec00b119905de0bb8c95078237fa0bbc3c5077a322a005c00b0aca159c0bb93e70a3215f49a3822d08c20ab438d88c907fe0fc447488eb11be05840b18cbe91bf237c68b48eb8aca159cbea8ac291d323247158d071c4e373c6638e150b5200b464d92ea9193146446495648afb002c1a9851909250fe61fc83ee892f164ca19400b825e05dc0ed88e9000a125c1a988eb090a0f1c2be835308b632a464985a50caa0ffc63983f11946002c64848eb82ee076c474800518f6125a474c17706a614642b285630d7e171c9dd950b0b621244af4845891cf321c1e08dce91cb575c2b285671bfe37bc1e795cb1915238e28e8a7e88835fa4004844091c337d461b8d6891bf0d4c2b08565033a158c46f8c5118aa147c56183ff2c5d237e2b0856709920e8c61a48dd91ba15842b28c59099231a246ec4d50ac215942668c5491b7195c3bf48d982c6040a388c5650ac63684ae78e588b9719dc2c392ce86fb27fc4fb851d13f105de15682a902ed0aee2ef85e3150905de0bb82bb18c200141a9845b025e0df40b181030f321e749a692d31056200c44785cb0e221e1470985a52a951e162d3803107311c4663f83cd1b0d172e1a9845b090a0fc41ff8d230b96363c65b8cb31b15172e1a9845b0b96310c72492fd1c85172e72f8e590cae21da1bec35308b637ac6c18c8701ce00a424f81051b9a1e6424283f107fe4b4c4158dd91baa32cc65f41778e661cac28c8711032a067415d81771aa20734002857d18c20df41a981a30e72124c24686c1268e2afc1168311026635cc1f883ff0b9637ac6c18dcf1baa379c2d286572dcd172e0e6835308b615842b28563153e058c62781031b26386471a8cd50f32039c1c28043005a01b43b842bb85d20aea278c25f01710aee1548733033a0ab41888519032a05dc38d85b30baa0df416885610ac6172c1c99347304e17d42f9822d0c8216dc15d83db186e13c43c286fb11b62a9467e8cf305de33c23c2c733033a0c442b085631bce3684a6d8d7889e31ccc0ce83110a3215842b18da51bd65594aae8d48857714640ca819d02ee0d4c22d88d9057637ac74c956502c615fc205c10307a31e8443e42bb8e72068c1678733033a0c442b085650ac6159c46d8de718de36847138d571c861bfc54f81630f0a06dc54d8a87156e2b245618ad30ea61a0c15d83d1081613c246dc35308b616a437d84a710f621e49a6887f020619dc0b186571b0523666988cfd19e6341c6948d0d0dfe074432b83850b525b922e5c5b306a614642b285630ace12442fa97d90be6542c32085b708b2004c071801d26520fbc1168405264e172c6988cfd1a0633cc6788d290dfe0e0c2d6865726f5172e1a9845b0b96127c6e68d871c1a22b46b445cb9c263a642e58e4886fb1cac0ca82ad06f9235616c8bde86a71cac39985190e1a) (q (ReplayFast.packedGroup 6 0x3234aa247c78b4619247f3930f0b463f9c312922b049a43a412585fd039e083c4399347030650cc12492530b6e49fc155838510c2195c8b94625849a43a403585fd046600bc312927b2a8a21ec3c9808d079a0334bf28f3a8c4b0934874824b0afa3cec1e0949f24a50bc67f3864924f61904119820f2c0e1f1c3c98625245600bc1789547019a034479d97e52eaa096a312c23307ed176e0138d3c87ef1f1c3c983fd24f2420c016956085e3581c3e192c30f8e1e4c035864924f608cc017808d019a0a140688f3b0afa00d487497932b7a494a15ecf17078247b2131c11901f903b6340875304c60fdca2382d5021e189c312883d10661f843fc8895057a5b74a7a86b30cae03b417885db2b0d23be0c8945491d70d9c08a81a891cf5724b7b48e58ea206d402e984a91c3070405f81a88d5f1abcb4f48dd85ba4dfa17ac295065e0bd245fc5b10be512d625a84ff0a02084c02988be91a71d7c2a6857a87ef157c1af84cd021e0fdca23419d8a5a0672466c1c5022e5c02462c4dd294d0146028804d035120b622d839e901b1a4427086c488c72034231909308f641a2231c46308ca41ca406d08f21410b1606f80d9022a0b8c9ee81a90bfe1cac162814500f6055a18ac6d106466062002c0050629014e00280528eeb0014bd54743800a557a162c00505891d0600292da8e7b0014ad24077800a01da344c0050d111ce60028e0e8e670014c0a472b800a3592388c0052e2d1bd600297d280e30014038465b800a196a365c0052de519d600294108b430014bf14567800a58122b2c0050d95158e00294868ac30014a7140f5800a03d22aac00526c9128e0029384893f00149c64453800a4cba1cbc0050aa90d4e0029312842700143a141a9800a06a20cec7472d29065609f86d1296505de134826b1491040632186c4801719044064005800a040466d819c800b0654080872b0e7200149de812f0d8500160bb80050ace159408095cb077e31840ca800b0dea116c2418e2b16da385a0d1c481093d067600586f503460e5c0ce83f31c8506760d18397033a05dc2d58453005e4d543fe880710024b443ca930306a635242fe806b0426551c139957086a705dc0d1819d032a15941cb845326aa200c43f88070f4200bc2d5800b0dea158425185870bfa19d433b86a10dfa13ac24195d902ee04141a980e90e65128e0bb81a3033a06540808567072e114c9aa88012606201c3ca802f0b56002c37a8615259e19043bc83f3019a3754aa3960b048235b2229c00b0dea0fcc6664397833a114c2fd8397195e339c0bb958125da32dc40082ab26064b3c65f439782ee58941cb4453833a05dc6708d291d320e5ca5292ec872f05dc036802f0ac2159c04680cd08621904ae38d291d325604b298da10556379a0d1c195020204bc0ce85670aca572c388817708b60e5c9de81a31c56120468341a388b605dc1c983830202068c2b287390ac6159c2518dc72732339c69888d3157e4e1c2298da50596166400e81d105420fbc6ae8e490b7e010c0fd82b300da566a251c45b02ee0e0c08081a30aca1ce42b18567090211a42d08caf1a221d0455f938708a60744165859901c6007415083ef19da343402182b300da128a0cac5670aca0404ae5871102ee0e4c70c95d7000a39cc39e877503291cf666d8100832b06540bb83930ace159408095cb0e223864aeb8005033a3354017800b0dea17d43208e6b2b8e0fcc71a473385563762388c177077a1c4400283c902ed1c460bb810100161bd42b391050e22067466383f31c2a389c036873326a91c460bb83930e211cce0bb85ab005e04042b38561100e20043ca93032c1608b404692ef0ef515f6024943087570ca4a0c419583460654a9941778afa1ccc6ff819d198a340c0168101119a03344168d731bde1cf470988c500161bd41f98df51c1a16a42fd823d02ee0aac04692e51b0e1e2c3ca81d101ce1ecc1d58770919b0674662882d020235cc6f7873d1c26231400586f50ac2159c21897e507e619046a08df51c1a07342df85a90bf62184439877b045a08fcb058dcd1cee0aac0168d8701ce0772399c8cd05d2233470987330e560ab4706870f1b9a1bf446e48cd8982233246fc5950b1e17c2465c4c9187923262df8860905b01b403588e08eeb120468b47418aca158cae847119d1634c474584751a0517e616c8aa2820306540d181010261069e1c381cd00de1dd2080c19d02025754156817780161bd40bb8489090620b470941018202067600584010de9040608082ad02ef002c37a87330e5615840ca819d0ac617e2080c101000a05dc1e68c7282ef040463080052baa002c37a8483055a0f346438ca9192656bc9a481a68203068c0ca81010e2204ca080c00b0dea10041568195033a05cc0bb82a900161bd4399872b0ac2158caea98270e1e155c24185f50c82116c46f8101105a16b43a0482d9b9a340c6628e0d2b4237ea3a0c8e707322004981930d1a520d4e691849e82ef1afc2be982702ee0d4c70c473d87060e146f7471b891231e2388c00b0dea12242b085650d7e13aa2bec00b07fa1bd21a9c353000a609c64783cb1bdd0d4e1e488e4834f169cab341019952384c1e08e2a8017002c0d18195026215f4630882d000a002c1a9845b0a32068c39c81011b5612447098abf0596361c32b82af2ad2) (ReplayFast.packedGroup 6 0x21cc30a85a921f6078c89d41bd8092006415492f50d120cdc1838248811b002c2d89535220a0bc400c804707fa0fc444a88f10862193c32686410092011497088f7034e07a42f985b700d60e1c11683ff1ffa3ffc7c085fb0b5207343bd88f910e63fbc43084850cae02347f98f9d2d8a0aa40fd8fb0801722541fe88f10862193c17886410092011497088f7034e16c4a9a91050032011c1f8864d03d217cc2b385c32fb201ac230803707fe005c22d800b037a07d419b8249060e0c2c1578253825219d20facf85045612a41248f910d120ab41268fa103ea3ed20dec22d26c20e2480a81bd045612a412490250d120ab4126903b209e07d615981fb15d907a619584e7117106f68538337037a41840b286ff156a27fc1408a86801701ac178889507fa23c421886410c9e012402292e111ee069ca9a822d0c9a0fc401b83ff008e0064882845b0b6207a404688b90be616dc2e1856703ea0e24bec950b0bf60e1c02480470032005c22d848d08b213b4a1386db0a1608ac25486890cea04a4129800b03f60ae2005cf731eea3e1c0e7800a85735b147fc8f7f0df62bf2129cfb71f1216a437d884483eb542ca9a83fd11e20ffc0248019006e07d47b48f5b2d8a07ec7af81290cea19bc24641f5afb2542c11683f107fa012400c80172a6a01b42fd848d08b213b4a1383e70456207c96987c910e6129c80b81e3204d07a603582f1112a0ff447884310c82193c024804525c223dc0d3953508c208b49b0803707fe006400b803d220a116c2d885d50726016426084dd090a04ac273812f0cea17cc22e85b70b86159c97a86cd03ea0bfc0f49047212640440fd85a90df6230c59482d5161907a62fd88f32ac634bc80b8d2b20fe414440f92d303f61e1c43983d903d256f42bf880f0572094c37c886485ff3dc44798f6683eb0bc402485b10be6170c97a85b72a1654d4242803d08b60e241c8810302c60bfc37d84a711e621cc7be8fad0f6a07ec0f481f514322d24c408b3485ff0bc40248fb71f0e3f240fd82ff03ea3e8c29582b316190e462fd87990f3620ac98184a70c2a3fc42c08d44871301b40b0802d18ad01ae178889507fa23c421886410c9e012402292e111ee069ca9a846107e200dc1ff8019002e0e241c8806b090a04ac0979277210249d48738fe50cea46cc37d816108ba07ec543406b87220e24178889507fa23c421886410c9e012402292e111ee069ca9a84610c9a0fc41ff80470032005c882845b0b62023445c85f32a16170c0358337284e159422c9271210249d47f291f7189e05843808acc80d717cc2e185b72fb208ac25482490d120ab447d806b24f923eeb6288fb21da3dec87790ad2176403c01685a92aa123ee0e681fb237a46ec8d2910b22860e14005439187120bc444a83fd11e210c4320864f0092011497088f7034e19341f883ff008e006400b91052a6a16c493990eb090a196c046927908b2509c1c896130bd2063436f851487235f64b62822b03f6092415691b6871323dca9a83fd07e20ffc178803d08b60e241c8908525023fa4074802d020a1e6464c9133048247ecad0928287232254a9a83fd11ee08b447884310c820fc41ff845b11f60e447f588f31fd923ee44a953507fa23dc11688f1086219041f8845b2112422c479c5a90df624742534391871210cc178889507fa23c421886410c9e012402292e111ee069ca9a83f1006e005c01e845b0b620584016810301d21e6464c8391226a123409584e70cea5f644798659861608aa1c8c1612a6a116c44a81030f364c0c178803d005a03a41c4879919320ff447884310c8223dc11683f1094e15fc3809137048248020d3c22d2a6a0fc41fe83ff008e006400b803d08b616c41b3819306ca1cd4b0988f30be6542c12485b7054e0ab409a8485034e332471b8e451c7e34243f08e2c834f069c6cf8d751cf2349472a8cdd0cb200b41c841a7870e056c0e685fb034e396c7268d8d0017195c00541a782b6073447c8dc319c6368c6968d7b03f603c401681a691f317ec1c385a90caa4bdc3bd48f7912a0ff447884310c9e4d841788049008a23d697096869173584c174818d091a22e428a865b08b123ce2f997d90ace0d9411548f18852621c2fa48c38df6129cac48678917f0d9413a8212912b0184178483d81d220ce0b0802d11da1e6408347e18df616a40b0802d124d19be2858458801716a437d886310c24c0c4448613001619ba220c5a90bf60e1c277865510c6162440c882f08811f1e05e802308b202541f6c15307da0202178c2772a6a00dc17885c70b2a07043e385f52f7e376cb0988b92c1614fc04a81112db60a9c157824107e218b23e3c42d04ed189615482ad2d990fde0a883d5829a008a178c2770b62230a063c5b105e200dc1f88423083a031c03242f18c625ae20fad5350b6217541c980591686130447982f10be617d42e1812f25ea2c1c0fa8421165d0bc6273953483eb0e8ca238dbd07a90236bee97b5117d01ae123824122623f9c035960725a221cc046922b0b560bc4987408d84663f9c03583f72c0d01ae7f3806b0466092c12690e90f8e15f479d802701a202347f3824b049a43a43e3857d1e76009c2e38625245601ac0e7820f0f164d1c0fa949f049200f492982ab070a45cc95690828f8f3f9c2fe823324f61f1c79d802701a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26443369442932308b4027898b29fe02742c681d8931f08b411e934712b1263611682c1017e013c0e0898b06ae0284b18814511d64f54117498b838202fc1b48301044206a404e8063266d190e31983690ec6190c10949899f963f541e38ea2930f11f4231498588c612049d349838dc214e248ac00f12291a66a4586990a71260641a8fcb07863f5241ac3c9106925fe4fa8a4714aa59c452c497d837258bcb5642338cb6124204fc09f046625624bdcfe31fb20f047584979a97e10c24bbd0a320e20f3476449759eb20f3495449739d620f3480149719faa56047cf496f88d612047f8496d81ea4dda385c70b042525ae2a8840492d33ebc3528fb292c71394218494b9296253e4a7847d08fe468a4a7d19d0902474a4a5d2d72082252623d904a92873e9c1189106926b443c1188fb2925f120423f923e925711dc23c8473249523f647e906f1d8e0f0483d48fd91fa0f341df8ebc91fb3aec1e3906491f741e483683c11d89180e47792cc89671a6c34b853884430da411083010a7e06a2213c1530a290de62c694fe84731004248404f845a013c11c85b32c164ca499180111f16180c11382230c0e5f641b2823b8e82114c09b4239809e08b49a388fb0e7e23f47c5892b2d0e109c217837904c200d406f80d903b2163406a82270ca2005c03d876309662254b47823b047213547fb492b8242607247ec8fb009e08b49a3932300e60354c0e896b2d0d23ee027822d07f658ec172981086f3013c116934706f224d403988fc86f3013c116934712d2253c039d6690b1a4c8a027c22d268e013c2d9960b26524c8c0078f8b00e618cc06d94bf26e20de447d8943125d0de6116804f0b664c8c7c580730c66036c994800f297e4dc4b059347047608e47eb8fe11d5d036e2d993bb27a2171c4b687630d2616844b182af117e181c36f86610dd101ce116804f0b664c8c7c585f10b8e252445b892b06f1013e11680db045e01cc9a388fd045a036c11794bf00e64d1c991858b01aa097c027890281b708b433680db00e64d1c4a5466d86d200d4bf293d503b202fc0f694c711c2163406a92cd00f608a40a6866c81b701cc116934701b624d44818055256e51a434e88fd129b00e403a82db0b39036e039822d268e25341604073845a01cc06d822f806a076406a86f104be0064a0140db80e652fc11d822d268e253c4ac93230b160354027825e80e70da4116807327ee1c9c06d80352fca4f54024941b03da531c16e88e100f6167206dc073047608b49a3984512b101ce03980db02fa5f9206dc073047608b49a3894f12b24c8c95b97df0b1a0bd4a7f940880e708e411d822f06d208b49a382c112de00d49ea818303b207b4a6388e1216244b42c680d500e6036ca7f496f847608b49a3894f12b24c8c4b592b728d21634a7f82dd2d0525b69dd82df27a1253e11d8239129d25ae4b580dd126925ae117823b227a449c1e680dd1dcd25a6117823b2cb1250e1e0894292c7153c24d4943a3e608f47dd48fba3ca08f47dc48f79dfa46241e0918a896712cc47b823d243247941e4920e91ef3f147dc83c91f8112ce7c588fb047a379490c91e5096623da47dccbd11f612ce1da92fb09664c2c0d4493f82c2580249dc93f1276486c354920c92771a9c355921082e706e40b9473f8e5a1cfc3284935927624d4b8c83cd128525864b091e30786476a4b0c3bd079247c24afc3bf24de1a9c8d749299252041a4acd26b12af4cc479683bf1e6d027e7708957013e3b8a4abc3bf07823b9247dc8fb1f892546a67813491fb24bcb8c823d11fa3f124a7ceaf2c3a40024a5c42112952536bcb890292975f7c481c01f1206476a1bcc37706f20644a3f492ba652004415482e7024236a412f9739045206644954949817e097c06a859b03b2004401a94572c5a2e024a1c2332231250658a8af915062d4c1b88b5a927f46548c886a5231924f6b16962892773c741198ede926b444c11991e4925f3c7411e8ea0815b126c39780ac84ff01d413f8222925b0e141c391e892571c9418849278eba24960908650923f1d74b0f8650917322e47e2491da9da486248bd1d923a211fc8274915803219b2488d7d90451242e02597df2be124160058183018d240e8f883cd1e2124060dc886c91ff5f7c8ed48fb91f63eea06dc0bf01b64e24336814d11d523f61e68fb891f70efc7dc48f7877e47ca461cfb91d420f347e248b98d4e3f2244ac12b024a06a2407c29b00451f260a086cf29651e9e29f93088f335eec70f85f48f0f1b7c28746f9805a4d343c996348cdf164c115460586866042300c1cd11f1159651a82691499143639a85148a1746fc0b08fac895300b403685fb2a8110f6969882b2fd2002421e445daeae0d5a1c8c6ff02ca2a1a185c5f528ee02e2181c26f15e90bfe0af82f1805a56dc00042b9a5ea376c2e185f284a7006400b85e90f4d07d628681e98c0a0fba0dec50b0941069e6ed85f30b865ada046c7010afd01ae2fe8d70801700dc17883ff112a0ff447884310c9e193447b86410092011497081a70b6254d48828019008e0fc40f485f30b86159c0de800b2fb201ac1c38017007a02340368253066e0d4418181f5268a44e48bf909f09da073c30080e7005a528a129c249055e08ac185825283eb17ec036822d066e0d44181934509da0f9c40f92d30f92) (ReplayFast.packedGroup 6 0xe1c9d44b1981f25fb2581c3232f91260e5bc8adf0502288a495d305261d11be237898288e32c0c4958470961b06e49d087a6960748fc922847f20d5235646a8bd305ae30224c1c47513052bfeb648b1d141a09bc5794af994ae1df2463c011118d2bd658f83a316352b26326864f09412b0e60e874b1845265e4cb85f288cf119c4c3923c957f3c64105921295731d1ca314ab7a4d20f047a94aad967e2f8458e449b86a2126a553c0f703512a960ad81fd19012a560178a8fab4e52343bd46e38ec61b8c3624a7f83f6056a21ccb3716562c0c21c8af291a3234462341dd8cae077253ac7630d85296655982d7152d26de8c8820b1df91df65f289b70efa0c8c3a581b117560dec5f44a5794b2295a4f4d0b503fe46424f3c9e913cd29ce5878aff05aa2c5a52cc26906520c6c5d74a5784d22a3c18e8a9493ef06bcb7696450d022c124f4d73306520c6c58c49e7950e29d453b429b85360c324f2c29d061d0a2e126828a888b11142cb49e3830638824eec9dd1e3114ee29d84ba85fb165c17e49e180f608aa4efd3a7130a61e2465c4cf09aa232a27ac4f50925277690983c723dd037e06f80d903511a6634c821293b7042422940158ec600521c6c32307191c4e3ae871293b318ccb9647318ec60ba439849d791ee1bf48d849d582a221b24e9c6dd273927463a9874d174d273e646930e939b03d422b49cb9e360f0c78849c9829a16ba4e3d73717060b4c5b843f786ca0fda4e2d49f1671270e4e18ada9357191c4d54943aa4211544a144a382b6128a4e1cae515d659c453743f787ee22524e0c1530a2114360cd850c907b119c41e49bdaa1229ea4ddd7452e8d26e622a80b686130c2407b82a6936f300c5ee8c1308722eea4dacb1116762c7419a8b4093670a54b5046f58a52149c543411b8dea5f7429c40d582360352131c29704c526c627085c8935f2a1453982d514ed26b628d8ac893570fdc1ab49a980fa054c1f749a7a6e20ecc00784db2581269629f813483bb0e140ee49a38c0e084a4d0c7630d821cec3b186c12fee2682112c2250446163400881d893431cbc365499f961a2ca416a8b5c933b1374a93499b85560ab416544f589ea123a4bec5c30d3d22debeb8224896712cc165407789665102027c13f071d00160028077009e08b415685b32c164ca4477801112fa3b6445b9477065e17bca2b497dac160ab45f89329002223bc25c94ef2d0e18cca0592e129aa1d049fa461ba9ae4b82305c48518f112e6b058136885f1514b4c430189ba08cc34f42fd8c1614e20fcc07b0451035622384b8800b01dc116960b03820014027897d01c1001621782e5038210bc1168077009e10b4b1d80d506d204846d49833284253fc2e3861b03f20c0417e800481ab03541b4942103f2114a4cbd3bb2a3110be03b879900ee013c1168997085a0da406e899b0b8e531c9ba85f501aa10bca10499b817e097c06ac0d52d7126662d99322932f10b4b1d46b38e9e1aca4c9c7510e8e319a4c7cef922de0f048b34635813a025431a49839256428232dc65b091d24d6754970b1fb510be0fc80752e421d021b8c7370e521b121a9d07d07823b22130c365042608f61a9898284631cec0d084bc838f1cbc4c9409fa3423c2c1e091ae80ef013c116809f00ee071c01982312d0e05ac1b181c30ce908c60e380dd00ed071e04f822d2b6a01dc0318183013e013c11682ad268e07642c6823d2c7651dc197937906fe0d14112898f046224d41b88209038d08f6116807700c6076406a858d268e013c1568183013e1cfc328981d132e0364217876304c2089cb47807b09aa225411e4997931e01dc0c1809f1c3e19443b1968f046324d43538230847b5f8411e965d253926562958aac86e331945678bf918d60dc45e549938c1612ca4c8c2f30921250e37396488463250c4c883bf200608c489f4991a25208c47ec49439fc608c48974935928624d41df8fa9046244221a3c75d0ca101de116809f068e01dc090981d2d0d2626978946892e3196c9bb4941825a05d21a3c42d00ed099e3b18730834b064c0d280e0838f099c57d4077813e3b644b8804f068a26242158971038e4cdc04f822d268e26244b88363009e0d1c19794fd055a01dc4c7963f041225041339640931f263c7c79000931f08c411e913c9313027c76c8095009e00e4156863480a301440f84971813e58ea385c683301d1c26384870a82df4d0ca0d97e4813f027c0b7822d12e20484bf2825a92e30484a10409f82de08b404f812104b5027e0b79409045a5f7c9a3809e922b0a540024255809a07da0b7c16f045a04841708255273d0b8600b891482df05bc170816f045a0484027897d065e539c12f811303ee162c2c98e5303b119b64c49741079a5c4a1bcc053076909560be816f809e08b433693f70e4e1d740b7898f04aa01244b88379037223ac01a8646931f08b4117497182de08b49ea416f8cda4fdc3ae8727009e08b40b7811511ba0de61ab82fd2d4105be33693f706f21d74319804f045a4d1c0b7897104be25f615688ee82df0c049b4835702de10124b8c22d0cda4fdc3b187690eba0de49a392b7131e262441a8f3104aa0da4027873d11fa25f44c4835705fa25ec240958112e226361e68e9c86f308b4027866d085a4acc991833906f119b611682c1131a02fc116975704be)) (q (ReplayFast.packedGroup 6 0x5d224d1d65112fb279cba546cba63e1da421286ca91ef55f44298821306e29e4137967115f9203e67180d119491ea606892e48dab3c7c1e291f489f71b5427d47238ea21c8c3a886ac8a0f326c50b40578bf2015c115c09719c1015e02b85b3057106fe48d86413075015e4778bf10bf2542c09b98990c9a193c02b822b0f52141c98f81c50aea25b423181bf1559141e2fc835117e2193c19b88ef272604dca4985c30b8a159c9a281d3048e090428347a9866e0d445f8950b2fb213744be82130dd2140c12382398a7a1012115cbf1026e193ca4985c30b8a159c115880f055d08ae5f8864f0bf204dca49856711de4b84bec864d09ba0abc3d48bd30d120074115823904911ea618386e70492573c11c405791de2fc49c985f9026e193c02b8351066e23dca4985c30b8a159c9a281d3048e0904214850789d65c94283844f0f5123de2fc8057066e0d444778bf12726542cbec81370c9a193c26e897d04261ba4a4985c50a06074c12382410f5218b42258c3a80af2fc432780572926170c2e28567055e04dc407c80f08525c92407c2f30dce5bda02bc2af17e219343278cc5026e13744be821311de4b842fc97d900ae09241838c8c80af04dc26e8ced313223bc32085f911ee026c1fa80a92f16268c29f89e700ae203a679cf0f01a23ee2678c005138d1c3e018802b1d71153e2a7870e99db1084c024099837210a404c84ea99c30d3c3f440a5814a2f3e10381fb1da11ebea228b1e8bf3626421688ef08cd07263e6830d03321eba052caa30bf20b5c52c8bcf17b9025e05280970a7e4dfa0dfcce111a9026604c8130830f061c0df81c899cf115470244ad895a1dd2670ce051d8208048794cdd840e07ec1048ed699b7116c9bb8e0499ab599c8ec86ff23a1334650c8a09063a281a646d5930d111a3e1838c8c85fb1a3c17e4ca99952081c0fd8eb31d9a0a2476d4c85990a329437e8c9e8467136c11994c4999b601c0f1434d869a228a664ca131412286419a8a06992b2824acf8a1297df282450998351431268e22d822d17de325412189a2929f28244f58329143125264a79041129241424d1c67319910d661ac89a329fd3326885956e8c0316f43004187a33e061c77f4cc78bfa55ba0bac19102e926d670289b4998b158c157434da60a0d32660d61106ad32fe2928c5c997b2c4c24e48e38a56238a16ac26f05aa2bb265dca092832284a53cca79289a29c265bc54f2d9d0c0e1818b1e9967087cb7e4caf940a2bb41378b00995307ec1038ed2857b0af48ef4ca395e202c4b2d4c9b964e09bc57d4c998c661bc264acf0b03fa430a5f7ceff03fa42da3d4c0810c5a1ea2479c46511e52a8e5518bee992746e435291bc938f271cba84c918bc62e8a647c3fd039508961978224991b181c37442cdafbe0b32346c3cf1e410bf6397868d05f9322eb448a16990f502ca1845cd8c522382166d647076657dc2e682cc98f7171c7254c238b621c0a33cc11d26dd19ce01580311d6d0c1618281568b0319e42c0867292d325a47db4c0b8a4a29825f9cf070df63c2a4d6c9e71542321c2f08bee82cf059c29389ac97df31ec5f7832318450f56b6f83d5061911be237847097cf058c7b64a9d97e62a74605832317cd321e4f38aa10bc22a8a5f9ca9d06520c6c5f94c8386a25e2a640c45508c51646079859098ff2a9c7e981631ec531ee5518ab2954f05940af906c93bf0abc18487408a2f054c28b48f5885a56fc5b341c78e6e071a079c0f3154d174e31785d288cf23d4160446393be118c23f846698df1cec39686c2974f2e9c6374c7398e64c1a63bc48f092603d429e845898cf09748684b9bac72319c5cd44a588fe129208dd425023531ce639919f077a46b2138cb0f04e22bba639c3c30792465a5d3c5e5174e307a637cba71649319eb1c95eb08fa4a92630c2ab04912e867f9815f21292a4e5498ba105065dfa62cd377016d315e240958098a30c14623d557054d310e5fe8b0e9713086c5c44c3da8124da438b4c3b85566082056c351015930e6349859c8d371a6ca194c378e020594bdb458d8b2616342f84be1850a2f8261ad75b2e7508be1178b6698631be460cc88f2a6d304e39787250d812fe65fc953a98132e5c2024a9395262ac2601c15f0df12fe6c058b9697ef151c249478788921e1a5f4c6e12cc60c325f0c28314992f3607d82f3043a008a54eca9d157a0c745544acf979a29ba15dc2bb159e17945414bdfaee242f25e9c2f3055d2f365728aeb071a2b62536ca6d04da0a1451d4a6d94da09ac5e64bcb950a2d545ae8bfd162d29ae535826d050a28e2535cbcb04d629aa5d7c59b04bd167ea6e859e974f178c2ef8b2695275dfc1348a9297435dfc1368a909737493c23f924684bb54c4024952f017e09725c4c1ed0a7126e622d89b8970f224c9658d3296e3549431f48bf8ec622fa27dc51f09f52a962649412925f11e4497417f8ea605fa144c481051113de3a784f690a31204428438b8b320e2a53fc0052a890a36002828c93cb29fc55246e18dc227925b6c2432565264e3a7899291c306c49a54073848601ca063c0c7001523761b488e09183045446e46618ea22302184c6610611128e0ed84a296c71d44c254b3f88da553a39cc3690e711ee600287b8967316acc174b378a4655b23b6c0350ed92cb63a795549657) (q (ReplayFast.packedGroup 6 0x336459749d5817a0b9409781c107fe272621696c68f9b27243e696612ed127263e697452b3e2e9c5828b268f9b2d545408b2316a6177c4fb44a58b5212920eec5a90bf6039c0ee40bd838202f4a1a83ff01c102f61fe80bc8a1b06a40798c3888932e9c2f285e328323192223c5b1139102f60318123038210b424682e905ca0b74bdf82ad0892110c223842b017a16bc286934719fe320c3e681df1a062b1c62a84d5153e3782286cc6d13aa0bca224d34719061234215806300c210b467e81df1a062b0428684490896550c3e34d0386ca37744d68e7499fb12340e08cfd19ff4d1c0518063038202f42d781a900f6092267ec0d901e9313e6368c4e98ab2b1c2f28c5499f323d40fcd52f2712097446e859303f1315648989230575313eae781c1089622d42d749c9af02031a0a8c1511391272e4e583cf078a47c2560cac7189e133462a8ac118992c162b986ef10ae2c1444c8092924714942958b4a8c8f191c4914c178e9615ca4cac995182d2a2e5458fc499e307f47874b91a3c6493c8b29125115a493229dc01d088e14ea5b2cb6514510b3e1b3821309ea04641674b799426149c50c425ba816095412d4a8b9d4208147bb4a2d943e28a45108a2f069628b244ecb7915162e2c44e8b9099db2b6c56b8a6f15d61c2c5744c2b87060e1490f4a998ab215742af8c2a8deb1bd454c8b5699cf09ac5dc4ce398a2502a670ca05141a284c5048a19142e322c66ec683036e570a65fc269147532ce7a380d11fe5318e7e48389242d31460c8819f0269001e0ff800688df130423742258482089261cc07b18a1261e16f8c38930b261428c8986915b08d4456496f8ad225ba372c6e5196507d603e81f486031c9c1804293821e0a4a076c4cd01d924561b38914858b0b146ed4be78b4a5642047c55b011d269e2e289a68f931a4cb3a44658a4a1f22220c465088127a6bba89e896832f5cba44985872626124c3c393130d2b2e5a7851f16a92b1e5a08acb15a614745634647a756082c5e88be71f8905e6323817896832d04295851f18c51a5e2ca8697023932a61ee873b8b364b3231fd4dd03d61cdc31f45ef8e4e1cea2f6c5ef0bda15ba649c66b180d32360da969298d73f747fd83c71d55290e64991b493e3474c8e386a5239d1b8616c82d714790f56b8689f114860c6c4ff4277809209da026d2b70e2e01320f7c6e107aa07bc29c41e183c25b445ad496192c254022bbc5770edd31a68f79213077e478232ec65d2c9d30ee64481df07920ef47104379abc20de25f8d73f09752fa63368bdd82be2a4a4d7c3bf1ddd03968f380e523e9075ea0481d6818b5ec406280c907690a962b782a51759075e4d797df0b16075a5e9d43504bd2f460b0816520bd1bd637a84ba975b0f7412c4b2b849a2caa5a0ccbf18d12c460ff820b1db52afe0d8857292472afc9d5820b12452ab65ae8b550a562a1254ec451016d0cfeb75833e94f32f445ee831b153527964f38a81150e509c47149c395260c6c4e1972b04d22eb24e1c28304e126f655089e703c20a144f849afa8125f7c2b7979904b1264e1ee92cc92fb02f4a2142cfae220b3a026d49f03e25cb4026841c861b154cbc341c9861a065c0e4496f93261d2c3aa8c6a924f03cc34445418a820b3a491d09d1243057c7fd4913a9f22d6a25dc9bd1675128e08b84bb0e4e128a47bd5c92dee2fa234cce3120b907ce6a781f289471cbc39b869883e707cc02883090945239e07c976291a3057c15d473b8e5e1cdc39d86989197232c46848d591ce0bca187c29513661cbc1874097812e1fa2461d79f27964244234906e8de70cbc74241679e7249b491483c7249d007e00f82670c9a007c09b85e90bf217ac65b822b02ce1adc27484e7045a22fc37984e909ce13845f887410dbe615453c46f3885a190453d8923141a248459d8b4128e62c42365c26f14e1059e00f81370d6e13a427384e10bf262642f585e90d96279432688bf0e821b7cc2a8397045623dc2ab8bcf153e2a740b382071e851b2e36585f9045623bc2fc86f325c20c5c5f89899003e04dc27484e7085a0d4457f8e051296155c27f864d0e811bce00f989911de10b409b84e709c21bcc9708afe8de7339c15746cb803e04dc3b186510c6226c40c342b58ec6249204cc26f15f9007e09b801f17e206e49c988ef10da0262052c96f2ec23f6202bca59135d007e00f80a506a2007c02b891e837f235455640a580ae249c00fc057313202942168641138608b4a9281370852108497a84c10d963374645899f2e9226bc0da88e10a56214c42a87e310421e9446180cf003e0c5c19b8a73037e547415a81d1122618a200fc8210ab21d2c6458249041e2ff453982170a0e0b545808b1b306e2bc41af86830c560e8400f88650de62562461c66d1a260e8453983370492230c10b8329306d23de1558ca88d97015c4e18137098210842149899085a59440c383a10d964d0c10b824112f91b2e5f7850711ee1b2a54cc52d1501270e21480573132270ca928a98938704dc2609651000a270a54cd2f519e1296652c82d905a62a6253cc55708c5268e529852b13e51b2e97f8bee86271d7418940a5814a1d742fc805706275bac32840a597e24e4c2fc989900ae04dc2608083085a2db4123978d2a4a0c4c97a89a3014a267c4d789e714e604fc481849d0d96) (ReplayFast.packedGroup 6 0x10ac0dd8125025e01dc275822f2a62108c0a8422f800a06ec03181d90b1e4d1c06c8125025e01dc47a822f06c64de40be85ff03f2155c231825683f301dc0e085ff1399054606f80d900ee5f7c0a885ff03f20a266f892f083770a2431a82e9085606ec03b971c83770b4414484c100ee10b42fa82ad268e0b741728005085a10ac20085770e2a2e6c0dd889d171d0a26284971e84af2b7c12b8b8a84bb1f04b03425796c22dac1ba8b8e845f591c6ed84ea844310e459d41c78dce52aca9041bb99da021a040c5ef097d01de040806100ee018c0dd40818102028403b408180ee58b4b17407780ee037404081c12589020603b80dd00ee028c04040d79bda035c92785a92499035e2d185a524a102f62d48caa810301dc040809d838204cc04ac095013a14fa040c0770c6a0b9427384dd010201dc01c81d90b16163c34f842d06f201dc01c81d90b1e035c27384e509ba02f4216873d08025e2c248876f01f2116409081bc810301dc06e808082231374c1f40c1a7aa23d2040c2ad0c6a01de0608077033e03649df40778182070403b949b2886030404081c7017a01dc0e081350222045c031853f09ea0abcb6d838b054d071e03b80c10382526ca218063018201dc2048081017a070421681d9055e123c2c781352e2231b408b84f50b22548c5b340fd805e056c2d380fd027a015c1018a7306362e9a09ecbdd19e903f66f48da71bae33ec3538b3e80ef04f4a218125010203040e0824903aa03f41b385ff060a01dc10d849681fb04f40408249041e07040608605085a139ca2185f500c601841fb812500b2139426e84c1017a0abc07e8c4f0a32320c3b78b13038e27a45508a9f135a2a8ca118857050620441eb84230cda2f9416b83a317a9071ea988257124d04f62169443024a018c04080c1038204f41b385ff30220abc14b83050242264c5b3413d885a510c031808100c20fdc09280c1302207e4c1940fd93220aba040c42b010103ce0e088eb04421ce2040c0810182070407981a1026903ce09e8081038e018c07980bd01be03f4120862c81fb0fcc2494081838e036409e8241038e03cc44a8735017a02041f9822f092252e422585ae8103071c0798125017a101404084830b5e0aac07e422f817a322439a872d085a139c2fa812509ba12443868c4f03e6315468c8e8118ae36520f9ce8f1a3e315c6cd413d83e605f407981f306c6071c06f8063045e070406c886d0222018405e8225027a123a117c1f306c6071c079812501bd07ce0e380f303e60d9c08a80de83e7071c03180f3017a070421681f301be2d9c39c853f131601fc4b5835683e71cb41b281f2838f0304b8f413d83b2163c3e340f38856065c06081c1026a1374260842d2c5a584c2fa82ab033606642ff815100b204f418b80bd08b6108c11780f30a320fcc24183b703aa181412081c704ba319c224805716820f7c2b5838f10ae214c40887e30efa08240fd83d921fe0a24857477d9682015c5398ac1133e0c5462b951c889310b42fa866d085a11243e643b7832e070409a80bd09ba108c0798483045e130421696130bea0aac031806100b226acb35817d27aa209c3be8005076e07ec80990f121b655dc87f43b795aa2b7419283b6904f17d4336877d800a15de2bb963c8cdb467c8eb91c12aee41322bbd3c31921154659a8afd06f62d22117c55101e503060608123045e04bc05e842d2f7e037c64481df07920ef44f1422f818202f4097848f01f216bc03d842d05ca0b7412e982b045d0de61b48b66834b054467c40c183825d3405e845b038210b406684e7024e0ab415497bf034a142411681d30efa240c336837901c258b44be80c10aee03f21bccb9106f200bc9aa94a5104d069609384dd03820692413d5470002057c8114379a27a400485192a9230600b4bb541a5834a0de23bec66d0efa240a1bcd62d06f11df646888fc8aef120c2258c088a13070417289c887f31bf44ac40f38922101403ec0f900fa14241fc40bd81e6028405e80f30aee154c4334577838202f4079844700c601842448826888f04c409b84892be903ce583806301e616d405181d883e71cd466040f3960e0e6c03181d900c202f40e083fd07e203ccb0c8135091a18b45e68241055d03ce2158423160e03641cd806303b2320c05e8605085a111c03081c109821374273812507ee30042bb8a59055609241078305162607cc1b480f319fd07ce0f9972913d2270c3be4b1393ce2eda52ccb0701b23004031806107ee139c26e84c107e210ac21183fd0736076464180bd0c0a10b4223839308b60abc18b824114b2071e0e396a094b301642168c6715822c4c52c8bd7036225bc2b98857102208241ec4b13978e567c5d38995239d2b063e6899f00ae2d048888a730e922afc5898923197a0c541c6885710a60e3c2d488110fc600b41ec951d049e2b02600c1251a7e17fa5edd1cf209a05847d94497a772125c2594bb7885a1f34597ca73133e015c5fe8b40860b0d9c47580f306092c1e1ff81c1017a4cdc0984941a39e3c1c1e391aa817b250403180bd00c206ea4a0c0bd01425d3c05e84892c5a2502582d59f174d2b0656085df18022f6c6088cd917710c1603d830495832ffc5db8bd919b2303a4eac38923f902f64ea80bd090a04bc09380a32c5a0e7415480fd12f927de57b8b43160e)))) (q (q (ReplayFast.packedGroup 6 0x5244f596810239070621681f3142d052650b86810e8e15743ef88690da2281c1998149142e5aa419c8a0519160c440879602823b10b450b868114121d343198a0306c218c4505862f0c3a1574a9281f9038221a41688c8b0da25a1408e41f9885a07ce3188a0b0c3a20ec4148380838320e4b1941bb862e4fb40dd81bf862e247a0ddc42d08520c5cbc681bb0492253c66881492e1e0874188821f0c4a0a5413396a519c106ee216831701561004389894e834b10b418b82d106da39f45044011802e0044032c04f00c9063e29a8443031e15ec397967682a719ac9da967882a3004c00c8064812b0254b60925e82730f2c09c4135800a04d20a2c4912e4904f60b388fd090211fcc344139877a3cd209ac9ed14dd048e3d78b0081fb29dc6218b2881f71bec2c0958925b103d678f91e7079a486a079c607044d038607095031741038682d8fc102c2482a06fc4d92ded03663f983ba818312341fe848e815b12bc4b640a1a426482c1e78f18813b158c3478212812b16ec2df90f480c717ec53f406190d607a4386404f809e028404a81c101b2013c03080630d0a0514475804f068a0d3c0604095812a013c49e804f013a0704172804f069e272204ec8ef2c610256050804e80f70b1c34d944080ef134c385404f80f6013c21681df06d20d8c03b8c35099e10b4c21407b885a025404e85b30e0601ec06c81c1009e237c2fa80772f020cac4b68baf0f3254d405b8c34813b02540c1809501b201ec02781c1013a02b408b886d29965324393911d034902b603b8c79013a025406c807b00c6013c03b81c103b226942c5858f003a25b409a96190c2e013c36381c1026a02dc0cb80ad2a4623d2056c077085a02b407986f102fa1172056cc3506fe001412b409d812a0364027809d022e5324948869503f10276027807b012a037406c807718f2027430281c100c626942169619015a0abc4dc8c34815b0864633409d8c0a07042048063134a01dc21682412c32319c61a80b707da1c4204ac07b009e070409c809500f6013cb6a407b815a0b9403d809d0246037c16e81a4813b013c04e82e50382272403dc42d2f7e03ec06c81c1085a037409181a9305601ec2d780f501c60b94174822d009e01dc15681d5016e06ec070821b0306128c215842d019a06ec46597e1212e0bfc90640fb81460704027974c817f4df4337854e81772b2c54240ad80ee31e2027c0bf28ee13a427080bb02a2130403b842d084602b41b483670e5a0d9439a8c79191231bc46f804f02b60da40fd8c3519ea12046e1404f809e21ac09e404f8442279c07e9729152603ec23d848107be013a09ec22108a2261424d855681fb5ca454980fb2e8a0f7c18a8550815b03f405f842301b20374092806300c213a405d815100ee070421681a9015a17fc09e95350b1a26a42028557037e5f2c69d413d838202fc07e80d900ee04940a880ad0bfe018c27480bb18f204f4395859f0e521f2209ec42301ba01dc6338b9702a502b605f80ad0d6e10b42c6807701fa54d409280d9038206a421180dd00c60184274815107ee17fc4d489e104921014baa87090aad02b605f80fd01b201dc09285ff09d202ec0a88c79015a07042708077024a17fc3889477085a04f20dfc72b2eaa167a0a9c0ad080904f62318c34815b02b42ab40fd82a2028c05d971e81f709c458a40bf8176108c03b842b09d6045c0e080bf06ce0b3497894f7051203ec45a85af2d5902fe0a880bb0c0a01dc21685f502a202ec0518423085613ac05f8153037e31e406c806300c2045c09e83f301fa155c2ff873502b6322428b8c6d03fe07ca07ec06300c210b405d83f700ee31e40a880a301f904f62168077017605440518423085613ac05f8c35037e018c03080d907ee31e408b837902b60c140fd813c860b17d418b894b060a2e6a1bcc0a301be10144738462837f02ec03b8378817f045c03b81c106d25d6405f85ff12160a2463382190b5e03d425f87270e5e1cdc24f95aa82a701dc21584eb022e02ec1c580d902a60d9c4e285ff0511054e1c580d900c6018403b842b09d6045c0a880bb02a606fc1b195c50bfe155a0dfc151014601dc05d842b09d6045c1c5806100c6054c1f980d9037e155c2ff87350a2e31b422782af0b5e09041f641bf817610b403b842b09d6045c1c5815100c2018c0a983fd014603641fb80fd83820d4407e8248827b369c09e8cb881fb17d4157850d18da057464480fd01c1054e30280d909820fdc21680a308560e3c63c85f5080a54ec12482ab02a6037c64481f303760aec48983bf0a5a060c70d415382a6239c5f88463037e26d21c7cc79080a54ecc23438b80ee10ac05d8379ad7e13aa182cba70bca178c1698be281770ba405d412780f6128430386588177049c18288dd085a17d40a88077014610ac2758c7901760ab4172812f00ee10b407084ab12062fa447e40e1918630d205dc07718f204bc0a880a30382038405d842b0846049c18288dd098210b41c58249071e0b941688379135a087c31286e703d219921c7c2d128de0de4154937d13862e9a1c5c31705a2130421682e506f32c14b944305833204bc0e0815101460382162d14d1dd60f048a7422fa4a23d641e0926e8377312cbc84151837604bcb05815128ee31bc47a960b00c6076450d858b27aa50cc162942082a3) (q (ReplayFast.packedGroup 6 0xefc1a043018b6a0c041a0c18320fd0c060028061214a0f0c1df909b20e60ffc1fe83f1187e429c7b890a1211632748494219806a048410c81f585c20192030c04f00c20edc839406180c217d446f804f02a20c2c0c1947720fe0cac1de909b09ce13a49bb8069086226140ddc3f30e2d018602797e5214e12bc83985ab030641fc0028641009e34b480b80430b7e0544463806121161dec43980350b661ed40d380650a7e326402283bd213604bc095905103f60d04ae982b3204e14340634061809e193c32684af20e6060c83f9017118e34b4b0580350b66069c0328045077a426c097889520a210841f9842908c207ec0fa806121422b243a08567060206ea257c4210015128e1e69072859705ec09a419f833e0b2c12a44a18a56302a24dc60d25490ce65de8c44859318dc19c41efa5aa07bc16444978ec61b12239c36906c602e222ec04f0171112e66a9195231e1bec8c94449805e4f4a21cc47d086f00c4ac1440982064faca9b43eda4764944236907087bf06e41ef840129c90f7e0dc8fce877717f497b957087730a6434b437f8c0e0ee41cb86df013a12ca151c04f08ae11440a8952684e32f84532425da93222a2112c9b70412081c78d4219809e56d2101c6552bbd079623988d882d717d49dd801e81b3013cbc940498092211a063c0c71df60e3c8a5820703ca45a49a3822d01b205ac7d180c71df6009c1c782af0482440c068954700bf1e2402f41e583ca45c406383c11df507960638efb071e0794101934722d2007c1e691850b665e02101c0c71df6080c8c283cd22d20ff48c083df2079080e1c780c703ca07542e285f30be2007c21089a7026d07961c781e481b3031c77d838f01b107964c492b683c707540e9821905462e2206cc03d008200fc8b890b3256e527c2e892f101b1031e063816b1f46461c1c7914b055e078c8c2960b0b665e040278241068645c405c9103049617b4b0393dd0f860a8496190b303f656f20f1c38f055e031c8c3816b1f46452c2d181e304820d0c88182090c92013c592930f142a09bc12e41e3a30e031c1c7837f2295031e002842d0c82461c0b58fa3071e0abc0f2960b0482440c0c180c722d216ac98788732fca4b440f190b283cb0e3c157842d006a461c0b58fa3229646140f281d90482440c73797e5216507961129187230a168c1c782af0c8200d40b58fa32296162c2da81d522d20eec3fe87ff10021ed43bb93030ef64c3c30a91752206160c03f8813049614fc0f290b327aa54944cd41e584060794abc85e6844b461c8c285a3071e0abc320803502d63e8c1a18271268e076411291690b16440c49583ba87bf05ac7d18c7907e245d441e83cf22ee12148bd416b809e0e3c474816a86ff08241bf416b871e0abc01c9347265245a48c283df1b4605aa1c7c38f1df60ab41f6840922d240f48ad8fa302be461c11f802918f2116c081879b07e20ff43c7917525d64602204c38f1df60f2c8bd83cd078246148b883f78b661714add43ed871e3bec1f691850b660ffc8b483c122e217142f986bf079645ea1f6c3ed07fe45a21f6c38f07bf0f3477d43bba07a1e1423b9823077e45ec69c9170876f1edc063438f830604bc8bd91710786461406383bd22d10e2e2c1954c82d700cc0b588c710ba19d21bfc0052c110dee1bd8f571e5e0f247a6437b86f60f2c1e6929e86f7493c1e7924480b723d4b43405582ce0deca4f81d702ce0deca3492b70d3a0154bef805b0486253402784210581016e0b3837b2fbe101c733800506fe4aa47ab92852006017402d92e486ff001410585dd0bc63d6479f88851d610dee58887bc86f31d843ae82c0868b01b4b0a948d28f10ce636c94508667516c54e43199e5a07f486e431382125e32182d72d26de194217fc03301ba19d2056c0ad03510b3620f8b96857f5d941cc42718ed64fda12bc63d1825089e8ff86fb2401062e44f883b102a062a110c1c509be234a09ac221151a04d4a778a88826b0dac02781348443013c2a5421f8ffa0e6210ec5a5042b195c073892883f317f410a41f39fb21bf47dc41c18b521f4c3ea87cf2606162444486130bae19c20ddc6f5097506260c48a8116ae2d0c221892283130624295851f1692110c5a8418994fa2a1c22188e28293100438a411d885a052450b811d05ce099a08ec42d141210b42148a130292285c3b1811d141e5ef450684cf086e217c3fc80051402099c0dd8318829306242168149141a047450781172a4a1374a6c8a11309210cca648429142653bc50481832bfa27ac28f87bb197606fc50c4189aa4a10b408e8a0f0292283426e81170d4210a450982d13132322ca208d85052a4fdc6718a0726121d7410789eb17fa28620a4c6a1085a10a4509952502920b44c4c8a091916510414a8a070696001450c83131401052621684291426134422d86a12a4a53bc64a8317123e2de467089b319910476214842d0292285c5098751023a28643ae94ef0ca24fdc5048631140606dc1bd8a0a823b10b408e8421141504762168a1302921bac08e981d1412125415f8437000a2804429882110ae20dc50b81b70aba5494a24979b070206ec5028189030a1c7c16e89b3295a281a0a4c42d0ec619443188a0b27ee280ca928149140a336426086c082931d8c3e4411d885a18cc50183610e52187450c978d0382) (ReplayFast.packedGroup 6 0x5949aa83f12059059602f82a90cae116c0b28c792059059622d8587000a017c2d4856b0dfa0aa400186571eba186443d88050caa40cc3298095081a11d481b9035056e552204ac00300be15ac37e80050b520aa404a81650b0e194c32b86550c323d74818902d206621cc43d806d005e4b4c40283e7114613b422d847508a240d415bc4ab025e15da0b2c003012a017c2b586fd000a16a40b28677111e222c40293030c3217ec7b2935520cd059604a805f02ca419c23a9083056e421c09783cd1d7d0ade09783f71d7e0f0483a41658006025402f856b0dfa00142d482a9070e17ec30c887310f61e4c0b28f63205a01b40e885db228a3aec2db81831a6e41942c5900c82cb017c2d4856b0dfa000c00285fb0c3221e443f86710d4221ec3c99303070e0ab4154816500da0d1415b858309de60942ed812f275d160e02f8475206a40e41e6812f1d690ade15485b30be64eec2db8863039a0744803416580be16a42b586fd000a17ec30c887910fe19c4350838700060aa47ae81d109de45147b685b72925025602f856b0dfa00142c18657012a17ec02f85a918f2116c15b8676812b017c002856b0b06025432b80030dfa16a47b28ebf01a216444478793000205941fe9084812b241401d80d900be160c2b586fd000a04bc04a908720ea0f0c84140958bf60e1c32b81d10b52451430c85b710f234dc43f80950cee134c33845838b6a00ec001805f0ad61bf400285a905523d7481885fb00da186443d88790f2621fc2c190390b2a195481985db1d6a30fc81a80d9078640ba2cac5a90b23161433b4583920a3ad401392eb07fa40da2bbceb5078240ba001c401000513be1c1865703a21bf42d485fb2c2a451443c887f0bb219c2035c2ef00d5000e1fa805f0ad61bf400285a9055a0aa438a84ef048601d44ae85770b06161c2fd9031210a0ffc2c890670cee1dfc00188888aef13bc9938243055a1c5402f856b0dfa00142d482a90c3221e443f85770cae40dc81c859507fe40b22cac05f0ad61bf4002847b0b0217945754577800a017c2d4856b0dfa186443c887f09de4c9c1568715048625744ad8677228a19c41ff85d9173513be1fa805f0ad60aa4277845b18f21bf42d485770b2201ac177902d08f640da2c8d06708f642122bbd02108f64072277c3f500be15ac37e80050b520ffc2778657115a19dc80f901d0f3e222a277c05f0ad61bf400285a9055240b480c9031206e2fd4422887b10f213b4277880510fe40cc45185510056194c75a804f025e054424984568007000c71e456b855a15dc2ca82ad0aee164475c85af07960f042b5905a8b5f417c1e6859587fe414a2c8c57700720ab40328591009616bc8294577855a15dc01a859520a6019402585afa0aa04bc1de905a8b2b15dc2c8c2ad120a417c02f800518f2116c2d483fd07e204bc82e905720b6163e35280fa8b170e1446445898d4a416a2bbc2ad1ec23ae42bb90530706009c02f82ad055240ac32b81d1000a16a406883cd20be16cc2c490570bf6569c547878b0c8221842db85f08b13195c013877f07e641722bbc05f055a3ae40028f61004e03442bb857b8bf6569c3ca887d102e0ff482e457787e2415a2b5c3f720a9158e22d88c32ff260922a8c5a908f61bec33b425f98a2097a0fbc5952c4e07da2a7c04f2fc9152e00c801300c907860348c9303c114ee0738657137d0c2e027830a8a2f16ac3bd4503802614ea251c5950a05119e47a846681e703cca1d429b8ebe128a0c7c4d9031d05360a6829a8a1b0e1c61541f183ee16542c5873b03e114260db804f191908ce119849285270a4ca8744ad8a32279216ac4ad12e108c616c82d4823708c408d408f8e96023a281c58f0f0d12ee11f8c368967153438a44a38db65bd2223c6a90e0905e60dc8178876f5e343ae870c84731ba4281823886033a8c75795c71d4d037e06f95ce851700144c1420188b631620d2c1b9088d017e02f907306023b2c1e690a50b66017c83981a50be217141db40618b661c0a02fc28b00c23b2c2d881a500be08042f885f520a2171435f84a320fd017e1f8908b05160ffc7b880611d96009c259907f0082017a259c28b0b620694bc0405f800a034402f95a689470f1484d42018516018476585b1034a08043819016890f139494884872a550a2e14583011d950a2e14583ff1ee10a2e85290a70c92168c0688027000a0a2a0d2c64106023b2c853800509463dc401380d1034a42942d183cd20e60a2e1f88a8f2115069632090a7000a128c7b883011d96009c068828b20e60a34813842d096628041209063034a41441e583c121360fdc83f44b3851616cc1808ecb20e607f4103901720a20f2c9dd86bf21350a362d589ce851712ec1808ecb09463dc40688027000a429c216864107fa0fc421084292142422cbef97cd186e01b42fd95a7202e418c259878b0f1a1e5414592d30f9621f481383e7051a15fc120851d16c912ee1808ecb09463dc40688027000a429c83f83c518f2426c1f883fd08b6182c84590a12126569c97284ef0f160e8c21e44b3840e4b5a251c3ff094616cc85383f5211600e400283011d96190483985ab0ef607649928873048e409c96892d30782418c6a9907f2b1e101cbef901689470c0476590a507fe128a1dbc3c120fd0d0601b806486030184852830120e6))) (q (ReplayFast.packedGroup 6 0x14340cd8ed31e5e3c3c7968f231dda073498685a90bf6195c97b419b805a03440cd80e521be057c0fe89ea83cf15fc0efc3d101fd066e068819b21ca437418c87b8833703442d4857f151e21cc90f90d50f6a07f4ade41978a1a25ec0d18f791d463f5c7ca8fcd039a07f401f81e70b52195c2fd959c82cb0ab4b52978b0b660aa400180012f7e0ba42f985c32776542cbec842d05ca0b740b2864f032e4eac0cd802912f6077c0b18c7f07823f720efc2c51f8e3f0c46d8fb88337057c0b091e1078247ba0cbc005056e04d4399856f042e08e20b2c1190b665efc15482ad0006000417493bb0be614f424182e52d4a5e2c22d950b2fb21304216864105a2193c1f9816502061e74401819b0062065a0cdc2dd05ca542cbec8c89000a159c09a86e9056e085cc154197a5da228c1174165800a05945f78197005a057c0688f1d1e26571c7874197800a25ec0e4819701ce4cd40d182ed13ce33ca0cbc98f1f2e571c7ca416582ca159c37482ed032e25ec0cd81c9805200c4751419b800a0c0499a81fd1ee9065e016815f058a4cd40724165800a056c6448c7103fa327c1808265190a0d14652411985520ab400180010b66046cbdf82e92a16165c17285f30b864eec21693ef084210a4327811902e65324aba943517a6159c23382b730562fe4202819715fe5e2c27a80e302ca5b140cd80e50042068c678419b856e02640af845f08120f2c0f9419788b610d405b41198be6170c9dd950b085a532c4cb861b059e04641008afe82cb0af40af8934829b16a42d691e482533fe437e8ff6823706640c685b300020ab408d864f0c9a520c9a986bf0be64eec2e192e1024e60ac02d411b8bea16340cd8199032e06342d9800105ce1afc35e811b11be31dc4b680b72c5a01a2000c14d03aa1db401a812f0252077c0b2845b000202dc00181c9009e5e4c58c867482cb077c000812905d2013c097814d03aa0b7401a805900060ab412b978b061a123c2a3853d04ba5e4c463815108b2059461d845f2ede19d222cd7d92a161abc22c445f856e057c04c845f149a28245188a5106ea28f222fc45125fe328c64d445184d62ee45d48499176910265dd8b2904d6294a04cc32908120a0404c4409997e253a15bc391056e27bc13489ea87232abc53b89f31566126454b42b785021b2a12ec1df029a1004c154257809e00d40a897e500d2326457f41df8002013c097814d03aa00d400182ad0552124c0ee806502a25f940228257264a077a12bcbad15fd077e02784050492077ca9d8c9900d1077e027825d15fd0776238892f08de11f494d400187fe0ab40a6803501b22414097822d00060aa463c845b00020ff40ee920b24223f048a9920f0df600b42d4853a83bb31e422d804f2fca0fc40ee8c63240107760ef8257005a077408186f90f36223c3c7809100da454465891fc84af3ef47e38fc31f8a16a42c741dd805a05848fd921522aa433403681dc83bf47cc8a78fbb23de095c2d48161081100061fe82ad18f25e2c22d804f029a077c01a80d9120a0ba4097822d05ba000c154821d056e0d4c1c8800120060f0c7f14001800631e422d81030f36212c3c782ad2f1605340ef82e9045a0b74000838908a21c041f8928688a32a1c5698a9b093214ca1c8d26907864a921a9c16302be3ffa15bc2b702c6057c7fd83c31fb90ade081879b269a212c981888f06660adc37f92a3196245fa15bc9ff150e2b4c54d85e5093214cc951421d81c2040c3cd934d2606223c15b83331fee4a6494e9179005a1bfc10e43338dfa16a42e542b7a5364a8494f8701057619042bf4257a3e21a948fa41df861a31e20e4cc8908ee077a05ec3450b0e02f20b2d79312c1053601a82dd27aa019402282e508cd02560a681c8800705941ff8095000600944bb41658006009485180951d920ab47b780d1009e05941fe83cd20e105967b7906100be427c38a817b0dfe5b8204ac03501b2009400190a320fa04bc1e19098804b000c04a907d004a42640b283bd20e10596001809520fa009484c8905078a3b2204ac0031a4a009484c85b30b8a060c2f885f31d920f2c8388c79268e0ab432683fd07fe114c24682490c0e197c12b40258d7e04bc2d9800300be0ab401293bb1d9241c4830901503fa4d1c1fe83ff213e1c5423083911edd009600183f7025e0d4a001c05f0b5200142b586fd012a059415b8393000600bc3bf834508ea00942bf887910fe19c435084510b6617cca8585c30b8a0ccc09783f311f5114602f82b7000600bc2b586fd02ca0d143bf809508a204bc1f995eb079a3b12228c05f056e000c017856b0dfa05941a284750efe02541f99094804b009415b805f0ad61bf40b28003068a025432483f32bd50cce22d805f08be425427e8332868b16a433b93f126a9009632097be80070adc0b280950006017c2b586fd000a0fcc7b585510efe222c012802b26063a6c2bf812f009e19047b497932f7e20d215bc09500060adc1f88f62856f02541f8834520de0adc04a856b025e3aec068864909760fcc8364345856e04bc75d86bf012a000c02f856b0dfa0ab42fa842d01a20fcc0bd8715154e27fa15bc2b7055a15ac02f86fd00060d141f98094868b05ec38a8471154e124c55e42b787e202520b2c0950006017c2b586fd000a16a415485870cae3d7430c887b100a) (q (ReplayFast.packedGroup 6 0x41568062803b0ab400d80130002000c1548163003a0fd4031c0f500260004156971b055a004c00082a900c63bac8a68095879a455a031c2ad0026000c32b8877111e222c402930325da478c03191dc803b05840b180211f723f247e388db1f25006e009800100060ab41548c7907fe0fc41fe845b00364eac00e8029012a058c0b08fc91f8e3e4c2d286fb0a75025600182a9012a057c1a980e51fd23ff47ce85a5070e17ec0e88657038219dc869888b063e333a04ac00300020ab49d580291f8647ec90b92150b4a0014046c64901a22a3a00dc01b07fe0ff40468c79055a5a94bc5845b0026000400182a9268e08b404a809905761a84050838f1ffe039c9c182f08143169405081970dfa1be460c917e81433f0c61891548133484c95286fd2545025604a8f4f254a45f495180290b520852046c2e5003631e415683ff2d4a5e2c22d808d268e08b404c8ab515a20a0c54340998002000c15486ff0e02046c1c7409595a2178c543408d85520ab40018001002631e422d808d00360ffcb5282e90575023678d92192436455c01485a90df6085200ec01d02c605847e2401d9242484a00dc2e5012a10a42168c79055a0ffcb52978b07fa0fc42da801300020aa400d86330bee11143058237003a0474b62808d19660384256401d855a00040098c792d4a191c16e82b68037025421483ff07fa0fc463c82ad2d4a5e2c22d80130002000c15482d10ca21d8c9a3801b2f1a10b43208099023a191c4fe89f913fe27cc2f284d5003a4edc94e84bb252d0266046809926a60c4204cc22d025102364e596e28037004c328876318f20ab4b52978b0002000c15482dd2f1a182c28784c1268e10b432080990036023463589dd13ce0f540af8281072102369a3822d011a279c1ea8a9f05022652046c60b098231e422d808d017d02669a3822d085a190415b8647275604740688c6b02c602fa04ac42908420ffc1fe83f100265e3415485b518f203ecc0e8099012a5f7c2169347045a123415696a52f16116c009800100060aa416e935317a612dc28a812901422b1c08c84cd01c20ada094c21d1546135454f411988b606245638a8b0bca275207dc4450b9102662da80130552182c2fb981d0b6a0aa430585f7012a31e415696a52f16004c00086510e8a137404c40e582be065a04cc4c1074210b416880c505ba0adc323811d13ee544442b885f106e1fe409180990ff5025663c80130ec65ef400a83b2811b058437c887b01f5004e2d980130b8a1b4a03cc65727f9008601681c880275efc2d980132646026c99280390002000c15682a900f2130435f85f3277616dc2e180950a8210a4172812d02920ffc9a180a30156008457f808d01ca100423f869880434d0c11680ab133a0082046c3d513ce295c228402188420fd404680e5058a00840a680e70cae068c8898b2b23b902364f38af9153d01e6009800300f2116c63c840103b901e62d98013264a4c8c17280a307fe1004326849300f24d0c57f4079a7760b7c63d401d82523f02009c01318f2007403c889b1846446c2fa9755191e122c215819109e101e600e82ad002631e4b529347045a16cc000800305525efc320808d00f204649059217242a455435f860b03a217cc90185b711f20fc48fd411998f2116c05f81610df221ec08c860b07e203ea08cd20f094e484207dc0fb240e20f48ff40fb8afe129c113883d241102fe7e08fc91f8e182c4798fbe80f35e2c22d84c101f612341f88079017e1a8426693bb0712062475081fd1eed0236bdf8641003a0ab40098c792d4a5e2c22d9347045a000400182a9023205cc0b2808d0e021bfc063811b81ce046a046c197011a499c1e28f50811b1bf404680e7018d065e7fe86fd1ffd05ce0b193ab02be0f147ee4165959a13541748ad282335efc00e801307e210b432082ad002631e4b52978b08b64d1c11683930b66000400182a905a2046435093bb02e6065c0b2802d02be300c3f5819b0dfe499c8bf92811ea20e1402081d101ce01b4677419b950e27fc140832c82cb3abc7fe8f8502c61bfc0b2419798f2116c37e85a90afe21ec43c8c0310fe19dc97e86571f32182c7cd41738baa031c1a986b101ce227c08d87ef011a0f647ff8f870e0205960fe8a868233190408c80c706a6039c08d808d1ff23ffc35f870115a502361a98c0305e221ec0469382823740147ac80d105e104662168641010e046437f8ffd25323d440af80d10d7e27f208cc581111e300c7fb8ffd0d7e058c56940878dfa15fcac4858080f3021c05f80fb023201e436a41199e3a0f148f940fb9e320f148f740bfa3d20f147894087a416483c90891f900f316a407d401d87fa004ebdf84290b660aa415680030002046cbdf82e90be6170ca8585970232130421682d102ca13acb9282e502e6004c20284210c9e0074644873d05aa159c03c844f03d1007638a801d0346120407180e7010e25fc3ba805d18f9007638a8ab701ca08bc1a9870108fa2af2009c11905520ab400180010b66046cbdf82e902ca05cc17285f30b865c942168641002613fc27e864f0ace1ccc6448c71000a2bfc2408395045e25ec722880f151d004e2d985f30b6e542c9dd842d0c82155c22b939d0eba004c071801d265208b412486eb017e092ca5f81e9032e00b40cd81a301ca08bc0af81e68337) (ReplayFast.packedGroup 6 0x42dc63c845b010e431208dc00117bd04661e180012171041e0ff820901f6060c0028001218a430c85c8649020e42a41209347055642dc8048c572155041e2dd8385218a16940e790c5055642ac32b83ba817b1bf405e40fb820e046476b81fb01f5046610480fa820f081c07dc0012ca103e600082ae81eb1664371950a817f237c5d780b88147028c82980bf20be241475c800520c20ffc7b083f101a2009c82b857b00bd02fe0519053017e0ffc7b040bf817e3ae483085a3000a028c829802707e2023482b40bfa0c219242d180050146414c2da804f07e25f941ff83fd20ae402c7b085fb0ef601b40ff85bd10e621d4969877707ce179c82c8c3f0b12017a051c0a31d72153c05f40f38ffa4d5205fc0a31d7202fc82f83bf0306415205fc0a31d7202fc097905b03060ef482a40bf81463ae401a85b3017e03cc0fa86330be103ce2e081f4817f016c0518eb9030641542d9876d006a402c81f81fb009e02e432780bf00ca069c2b385e9077a0114645905b19362254118830916020acc81540bf80b6028c75c818320aa16cc01a864d00ca17cc0d383bd008a416c4ef889481470e4c02c83c107960f3482a905b20be17141fb85b30132028600f85f08133016c2d983f70b8a01840b8946930364eec95b949f0c9e12c4a05837f0e81025600f80b88123274c488408b88f6017a03cc217054901d60278afe80df1004124406b82c2040a02dc05b0342064c1b483630002013c05c873f120a04c2033d4590bcd018e0278a3680b7016c0318067009e0da41b2815b03b60d9c000806b003e00440a88c47055d01ae027847280cf3474124808302ba028c035406380ce018c000957b1b7d019e031805b1bc9018e000820f00b6018c027815b049a0014644836906c6113459c83f51ba255ec6d7406380b6092468e405b9912056c002805b009e347412084730c820aac035806300ce16ac6664063809e000465a8063197101ae0008d5f00c63582033cd251d2a315c6cf406382b60d9c1b4836303f60acc657405b82b6076c1b48363048e016a026c0e701fd01062e38678807f083c124401d81a2022a00dc4cb2ee5004e11f85fb00da4b3ca468e02801b08d4177806f03f1000e00283328003004c0008003055a0aa400d80d7003a018c033803f00f201340af91e1229a47948f391e307e60744073865723ba0e1c03685fb2962431c006881f0f660f942dd840711fd003607381d10fb20034b15804105624adc8ed404d8006000400d801d00c6019c01f81590026035c15682a9009a1c548f092472496458c9248fd30dfa074432b83f5245a0e1c2fd806b0382448c869824300ea2db4176831f06362e140be8222809b000c000801b003a018c033803f0026035c15682a908020fcc7ec8fd71f723f547ca8fcd03e6074432b83870bf60704b1590d305620c7c8a285bd0b763de40268fca80f33ca4787840102be3a8a033c02d005207242008f28807f0aa415680030002004c00d801d00c6019c0489249249a3cb48b3840107e607440738fd724620e1c0368099112232c49218575012a33bc03c803f00820ac486e9227009b0134bef409588b60fb44ab84ab05d213aa048c2a9055a000c000801300360074031806701ae02448f08f29248e458c37e81d10cae02541fa922d070e17ec03581c12246434c12182ed2a0e53fa04ac71502f6082c543409185520ab400180010026006c00e806300ce035c20083f3012247748a691e31f720e1c2fd81d101ce195c04c881f0f660f942de85bb080e23fc8634091800a0fcc20082a9055a000c0008013003600740318067012a3e548af806d0bf637dc0484095855a000c000801300360074031806707e6039c0ef86fd259e15fc2fd8649245d019e06b91e72496493c9288f2f08020fcc0148fd9246608fc0464063803a004c000806300ce0004009801d00c6126c00180010026007403182ad003602544ba83f312e6000c15480c701ce074401883830026035c00082ad01423c7c79f823f00da1124a3c8ec10f160dec0b392d30ee212ac1f2803d080e0ed2050c0030552031c073801301ae000405083cd25090286018806d0132201c40f88a32ace0f341f297e906f6059c94a840709da158c25584f281331e8407f409580ce03d40af897280cf100424d4063803a000c031840118ae004c00082a922fa0f3477a406380064bb440387a10902040c15480030002004c62b8063131a3e7a031c0030026000415682a902be02547754055847e0cca00ec0130036035c0008003055a0aa428c801d00c600840bd805508fa028202ac0210a321c5406b805508fe019c8f291670dfe0852033c47f00421bec10a914d1f2a3bb411f84a500ba2a1a02ac5190e2a479c928870100aa2a1a031c01d055a1464009801b01ae000400182a907ea018c06380e70872493c9288f2f246600a42fd8099020e116c0ee8463017e437c03380e590e629fa033c03f040a1ed4af3824b00cd02fe148816680cf0e1c06381d1007e16f43b8886100ce01bc3299129048603cc13f80f908ad026692885fb01321e6a031c01b003a004c06b800308fe018c01880a1ac020e62031c0030002004c00d80d7003a0fd4031847f0dfe0284154916522be459c2fd840b14fd028642882150cae00a433b8f2d1e463cac44585fb01334c0c53f40638026))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc1f88d0a80ff0a9401e807d1be60ac41528df3052201f401e855f0aba0af470086fb2b9a213443c8b931ace01fc166829b07d630b42218c2880ff01fc1f582cf8abe156454c8443184d01fe03f86090ab615742ac94011882313462f93a529690af615282ce856337e429782b0854b0a4401e807d0abe0f9440d884d2b9a0a9470083db0106156c2ac82bd12d6154c29e854718be2b1461786fd0842108c6e58c5b058a29845cc824128122f1215ec55f0ab60af429b841f18490af62af855b0ab2309c62084210846150c6228a551892184437e8b8b1b960aee120940906710a962af83e510362134ae6882f08760a941fe860b1c9d0a961fe855f07ca206c42695cd10fe16a47318d1b0026377c15580011b2e36ec3549536852300f422d82bb05220af41528c791c010af614882bd00790b3e1f98df2857b0af4167847907fa3402167c3fd1bf90af624084751a290a4601e807d0b52161415e82cf05c6157c1f982911be50b8e15e82cf007a01f42d4855f09020fcc1488d0a85ab157c2ae9664859f161415d82cf00790af62c282bb007a0af4167c27f1c010af615e803c858b18440448a64857b0af42ba866b0abe156c2ac804f09c2299c62e8c330a8a10849ad8c65173e5b0c1438c1a857b15d422d855d0ab213ac54c804f0842296c6299477050e303215dc45b007a11ec23f8c791a010a4600292c880fb01f4705858500fa382c1f88e4100da01f4705855f0ab60f8c40d884d1a4e0a441fe8e7a80fb00f42d682bb1cd211d41e482891d1239041de8e251b320f2c6504053895610541da8a9900fa15e402942bb805e00f42d682bb1cae11a4acb843a857700f42d682bb1cf615d424182bd0902349a15ec55b0ab20a2462084fd1c810aee01e855b0ab2103423d8803109a14c40b08d2685630fcc70040ad8a0202b2152c4752ff90a462ad85592fe90a26bf992f32c2d09fe23d84811a3502664588b2304d62ed201ece97007a157c0c18ca7013238441ff83f119ca391c0138288813300f413f8183194e16cc1c983cb1ce20fdc04c801f2f010a2600287a884ff3a4414883ff1c220014324827f05120f82148ce910abe33941488ca7079e0f347388e1107e2182c63c8e471cba116c1f287d100bd0a460c1803c85134b1c28b403d8ab615742ac8e29007a3a441df83c31c2239c41f88c7907fe1c6c2428e4708b633941448e82807b38a42af855d007a33941ff8e110782329cb0580490002090c6ad8dc51afa07ec37b403d9c52156c2ae8559007a329c1e083c51c2239c463c83fd07e2121422d8e831c8e0a2602f8e5d02c210f44248530807b38a42af855d006a241402780651c225f9401e8d5b0b7e0eb4405880910321ff41f293551c8e022c1f98e8284ff0fd472341ef89be4d5ca6481c50eca07bcc43416d806605b40e841399e6209fc1e4813884ff09fc1e283c31e5509fe346922484cb579407c425d835a1192034c04f00d1095e4fa8a7b05022aa2126c7d7136508f60278a33047a53bc126423d809e28cc11e8bbe849b2ecc1408af2847b0a14579423b866e4afa11cc509260108de21596bd0a9a5e1411ac429058108ce06888ba845f04fc17c4223826a06bc0d68a20843b5ca497f811c80b7016c17f409d80b6027210cc05b0465084e02d8cc4840f016c4b8420580b6276a0fcc05b0cb5014602d805083e7016c48041ef80b612d2029c05b00a507a602d874283cf016c3a041df80b61a22038c05b00e1074602d8674839f016c2b341c980b615520e0c05b08a506a602d82128343016c0d440ad80b602b20cdd4d908865d9a0cbc04b108d064e01a81f4831314ac0d8960d2642344a045c47d0115036ea3b86932c4e376c171804f0312064c3b197e511de1b0c2f593290b2e003c06d8c868327013c1604189809e0b0402d81210d2626cc6ed82e30ec629d42f593e9072e0d5c460854f1bb505f61f5871682e70a041418a2f085a2e920b8c16707f2240a0b2c243048e074c0ea8001052a07ba0aec20703f63aca0adc05b04750536397823c829325842ba8c68827719fc98c41318a560eaa096c4db051104a601b80d8820f07144a840fb80b6013c0958674810f120cb7b4073800201cc1ff8087020e04a48eb904d00e64d1c07d8183235a0e1486085bf025a27a47d9801307e246e2096d0c1048e0aac1208fb3020e451c88785a90cae5882094c073268e16d404380fb03f6404c094824705563e0c87f8107215e00b42d4882d2aa104a64f4836d010e07ec80980fb00e616d43b6934721fe04a41cf871b190643dcbc381630dfe2ad2094c08703f643fc07d80730b6a1db402790f50d8e1aa46038a5104d62ee408dcc5125c1046607181a280e7021c0838073010e001408c81fb21b63e0c80990ff0902315c05e90af055627a208cc073010e467c7d9904d23ae021c0028481034602f4073982913d1041e8ea81fb21f901ce08381fb01f6060c63980fb024a04ac043810703f647548cf8035000a013c0a88065008a01cc10c910f175a091c126837702762ce41fa91b8820f03ec0278035010e060c86090db21c643f41de88c702a20194bb8853f008a04ac0398219175a091c867837706da02e448f84090e02100487b407380e62db4121856125bd021e0ff820901f6060c00281070bc6179408c811b025e42d486190b9077e) (ReplayFast.packedGroup 6 0x88e06a829d05160b04002822315d22bac12982970269094e0028aeb04a62b840a3807d09960af416e87c484a7045400284dd118a4ba4a65825315c5088e06a8115053a0a2c002823302e60a041118a2509ba231497494cb144e094e21981830f7657f409a422385020014111807d0996094cacf42238d0200140a381350446179426696e881ab001414e89d1138e0b1406a82bf046605cc1408a25059e01f40a381350446179426696ee859f06dc38c42bf81aa0a741628005138e27445008ae915d62b840d9810f057e04d40a3807d099615ccacf8857062e1f74166d0cb01f10afe1608005026258cc03e87f5084a20dcbcd8adc81ab00144e3829d05160b0415f813501aa0a5c57540d58582001406a8254858b001456b828114390afe26e82c12d0e06e4c09939b0306119c9a19291296a030cbed9525122200cca7240d589ba1ad4b438121000a05cc09881350372604c9cd818305c2119c94880d5108e0664c20429d851600145c18b850e8e0a740028a21028e2dfc0da8adb2d0e01742f28b63093213541d08b690ae6215c40882bf16f61bbc55282d116ee1f1461e42bf8d3a52d214ec00505822d7c0028a2115b601740028135170a088c5c18a21128a251c56d828b058219042f28b63093213541d08b69053a045416885cd16e60a5415f97e5058d0afe4d982c10bf24fd4a92429da9c21bbc33d969a852f04c412ac42900f9094e18b831d01f20a5450f4173800a05cc5c24233800a2fac1408b8282a713440a941fdac4e271a0aec15d1d6e07f48044207aa7212ac00c82070d7613aa0e0c4312fbe070208cd49d0231086608481e6831b06343ab41f1806a0004af28b0c813302642b28a12837716a437d85e710e221bc43f93032ea6184a0c8c005046504b60f88072823f06ec21840a98a3a2d3a04dc337053a03e202dc05b01360ad202dc09b07fe1d8c32680a9023e4d0c97081990322016c00f815b0d7209d41ac411f8bd201240ad872f057e036c12a40a9813610b4ab9409b8e620fd43b1809b2d7617ac99382fc81371004398864d013602a405583ff023e094c35f801f085a00542f581e70dbe1d8cc329327048e31ec07c812d058a0a5c10c42538c9a079c423825301f50b160f589868433573c10c846315fd0afe3b1863327ee4b3445f8358857b58dcba1411f8ec6108415e811f0d7e26c4328411f823e0af621097df07fe007c88295cb09c20af208fc42108020ffc3b1811e857b1b24c1e801e8383441400f411f934217a42f5864d26e260140e086b9023e1b7c00c821903d10aee45b82288563011420e42118562132426a821114be09bc5e142b1856213345e442b18422296c1378bc0855b0e0c1c29220854b23b43c58ce885230df4144c4a114c6147c534427f826e10b40a882af2b324e74b5b93e4843f326c1408ce68423303426a8c1083df10641d94023804654b20cdc0232959063e01187aa8233008c3d640e58046219203fcb7f0e462e0a03eca2905022b92038c3130b4101ae2d9816a80ab1a440f74053809e10c2015c18f0e4e00aa01ed2d301c900760028027003900ae392819a804b073c2f9402380aa008c012802b07fa335a015c055004a32b466f8023007a11fcbf883f1199500961ff8023807a01ac011802b004a3802015c02300d609fc01e402380d6014c011802b0512013c01e855b0ab201c403e83cb07824b4c415843b07ea0a449768e411cf6200c1f4884d1aee14c40ac8b6c80fb014c011802b007a16b410f4071807a346c03f8d2680a701ac02a803d1986382c0388e00804701ac02a803d0046330c7058e0100a601c6bf883f51be5014e011806b1c0200f4012c47f1a01008e035803d04fe0ab403580231a3601ac73d803100fa0a92011c2ad007a0094018807f1942008c73483bd03063892011c03d006201fc0118e890092355401980531c4a0b54404821080a701ac2ad85591b3236cc025980909222704c004023806600f4018807f07920efc7348e250096049409580710232008a012c03d056200946908d151a4e573429788491a1e4b4c1df83e11a0a014c6854025855a01ac01e8559004a349c63a8cf70df60124b05978519d623c40fd8b5685630ef463a81831a090ab601e806b00aa335c23d8289006232b2152c3f51c7101fe2d6807e852300f42d683991006213403e95cd1c9e38e470e80531cc50a2601e85ad00aa337c66b807f857e573203ec3a907c101ae02a803d08020fcc66f8cc319960f8496987fd25da32b202ac03d00fa16a4148806b005e4f641cc828910062134ae680551c5e0fcc7274055807a01f4148806b005e16a41cc8803109a57343fe88090512015471c807f0549015601e807d052201ac02a86fd0b520a241c9855f0ab60fcc6e982ad056215d420f8bf718490ac62af855b0ab230bc210842318b629841428b4a855b156429b853d0a8a0b3c55d842108460b1452a82bb1715015601785a90732200c42695cd0ffa202402a807f07e60a9673182a50796325a152c183009e5f9470e82d51a9501fe02983f31c3a0f0416a8c970a9e352a02ac02f0b520e64401884d2b9a0a242ad85591c72015471984830aea31042a18c4880ab00bc2d4839905122004981880310fe01542c08dd30d520ab46d8406b852201f401e82a500fe0fc41fe8e392b9a213c3d0806b054a)) (q (ReplayFast.packedGroup 6 0xb40b085fb000a33a43ca887d14fd00361fe91d3000e0ffc7db819107fa0ffc63c83f1237a001c8e98fb723b217ec22d80290f161e44969879d2ac6471424291cd020a079407391950556031a003c007001a0ff4820400d801a413a013c05b02d50036003800d08023d7a006c027001a4132013c02f0b560e4c00380270c8210b4326864f000a0fcc822806d151e1decae380d110e6116c75b92d302a25fa427681e91c09009e0138eb7005e0e4c003851907820f2c8219049172a0fcc822807726aa1ff440392d30f2a0f9420381c1019a0014ad34027830617d4195802701264122013c8df009e05441c9802725a6336c0794027800e1de420383f307ca4112003c0071ebe412c0028043209e0fc4822806d0bf6009c4828eb70bb61e5443e881700bd009e1f89045209e0014826807d0b463adc013808c80874104021807f209a01cc1e6854f1d6d01fe820904f000e3d7c825807f10f62014045935480ff16cc8278043000a412c0508035009e5f943b68065008a01fc05f40a1800a0574030807f8c82129c02f4043a082001c202800d209a010c75b85b320820f0482185c51cce0282021c00d209a16cc827904b2c1600d4053804f0eda01940a884612fca011447880bf1932017cbc286fb17de2bf41378408801b0f3475b8183077e410a003c0af07fe4104825904f000a0fd482280070b6601fc439887d00864b4496987ed2d6a00649928247203640fc6998893001a0e9438084ed04d209ac8149047065a037cbc2828880ff41042d592d90df6017a021c87310f61ed440280430ce6022c45140438092060cb0590092086090c02185bf2ba6406a003d04d079a01fc75b887301ba5f9496887b52012001c80d80c384860062057c3ff2082412405383cb1d6d029e0c18093877a410a03fc0050c92145c1fa904480fb413c1fe904b07e24114826804f025209dc82190090b7607342da83c3209230fc02f8441208d01de2e2845b1c0a2524255857503de081a00cc01928ee013c0028093140201fc57281b500fa1904a3e874f07f6006409080a72f72214c3f180c305b601dc17a936715d62b64567813506ba1b4419180af0c8a04fc0cd867b01c9030e03e804f000a024c320947d15ae1a0c03e804f000a024c500807f15ca029cbdc88530c8251f43a7801905ca4db4a91936715d60cbc56c8acf0c8a008a053c07f000a024c572807d0c82013c26a947c812701f4320804f07f6092ca3e807f003200141428a2909aa17841428005014e287416b809305ca4db444f9367145e216c4708134814f0014467874f05b601dc17a9367145e287cb118135027e238418a838d093a214c33386690c8a008c09d8bfc80fb0064002807d29de2b9a03ec01900fa0cbc00c800501224cfc5ce94771746029c5b78499009e28aa053c01905ea01f600c82e5000a01f409a936700310246a77801880fb0064a77804f003251dc002947d16ea01fc5ce84d500f901fe452801880fb00640e1800512aa254c5ce807d26360de42e68ba480fb0b9400c407785b6625a00cc04f00fe01f4bec80a7058201dcb4380192f96119c9a197cf0186024200cc07f00fa5f6416080772d0e048400780170032264c114809186760242053c07f00fa4fd403f807d2fb2119c0cc82c12d0e01dcae097ce80ff01dc1608379124901f603b837905825a1c0908651040a08640848071026e127c12f407785825a1c09080770ec601f4145807f014e035406d81430306054419581f91f19035616082b500ed029e16080770ec60484328807f02425a1c0538137058201dc16f8142814f0b841a0407f80fa0a2c273807680fb0b04002807d04aa133c03e82c100ee1d8cb43812100fe029c06a80590ca2050e3b185eb0bd2056c12d814d0c0e0aea06ac759036e1d8c09080050ca2175440e83a10656108419240a781b601da03fc07d0eb206dc2b9885f0ff201dc00281730502149c03f80db143901fe1699633066a04d41ef8a1e80fb01dc1608005170a2b6c510823516fe1d2c0da85270ae2215c41b87dd099e017403e8b6900fe175410481ff00e6543c95b832b16f501fe002881d07420cac2108b7b288e2dda03ec00514422b6c02e84cf036a1d2c293857110a62104160876302421684366807d0baa17ac2f48275103a1b7c5b983a116fa605c0a184f92d1a2dea03ec12105821d8c32840778582001403b8b5f000a01dc5c180a7170a19ac5108adb036a1344293807d026a0c545b9807f138e08244d9867b047101feb2195c301aa2da203ec00500ee2e1405381b9000a2e0c51081b509a215a43358adb08b65a1c090807d138e07f410494dd1182586403f81830cf65c944238151085e115a03ec005144206d456d85e502a501de053800500ee2ba4575866b000a28040d982c1046a01f4268834b0a4e0c9c56c8857113205fc56b89b30cf64c042ea952480ef08cc16c8173014e001411182c500ee337403e4077800a051c03b813484470b04002825504660b641408173014e00142b481b7145a570c06ac67b1365029e14e8223014e0b6411940a7800a0a7414580d5022a088c168825300fa0dbc090968729ba27445758297026a06e49bf9309108e231c26094e50ae62b6442987e32656029a14bc005120e2424500812105821904a398ad9052a26cc9dc872727ea1942129c4e5303d) (q (ReplayFast.packedGroup 6 0x53bc2168a172dd60d1c10f80a101be07540c9816a811b001457440678032019cb6180e080cf02ac1a48b27085a285c17d821f0152154c033808d28d660c2054c349085a285c10f81b500020bec5ae8569309e03d460b946b2816214c58b9831041e1f8c36882f7051e0d3c157406791362d54054842d142e1d64a8888531042215c408959f05a20dac10f80050366108459980b300ce13745a3988105d60e8c585818508261c7c05785d501be504c02c806a815f5494a20819b052a2c5a033c42d142e2ccc05982d10c820284a92811b2fbe52d45a383a324be57b420992610b461dec2dc806681530dac2168a17043e226c5aa84c12d8a1084054941905a20284a92811b2fbe5322054cb55015e55aca928b5d2d2202a2057c117015e5f3409d884301750406a778b2701ea2a1400c86eb08522d5409882d111de05bc1078217179503d600c834f299903860278c0681a32d645938287016b013c50b408b93025f8203fc0d10169012e03e804b0d761d9c482807f091e02dc034407f809e012c35d807d11be0544482807f03060caa025c2e9009601f42c685b30201012e03e9755009e054403e88df0116139c274890503ce012c37383df0dba155c23186f300d1012e03e804f09d210c4463815101ea077c070803507d6012c03240f58d6e0184b5b407d809e1d8c2f485eb02a2231c03e86b70c9a079c13086df01c2077c2a781a681c309940ab803501f501f6174804f02a224140c180f5065653bc049804784023e3457f403d96a62c94b959316806f0d3c07c40178a320584165400b800231e400b80a3090a122401e800b08b60ffc01b8641001a001402388b900fa1a9c90c920511e6484a03ec02d000a485c904816101d20a941f89200808f00f4005801718f212241ff803704ce00140bd80a30e2a121422d8047242e48247e480e9005a058456982a507e2089a023cc79002e00f400580372f1a099c320848907fe05ec38a848508b6153c1f8842900e6143c56392132406063c866403798f2005c01e804f12c5005e01e800b0d8e04a42da803d001631e401b854f001a0ffc1fe96a500ca013c00b8047020e10c4a9180732a4a2dc4a5a80572d8a038201ec3fd007a01f4482921280fb00f41ff83f1080e241490c8fc523fa0f94002881f0f2a028c5e8807c807b00041fe85d518f21c5401e84e70d8d00f601b819107e2012c00095230a9e101c1fe83ff007a05e420f842118aa1dbc213872f2d6e00dc0c883f10096000420383fd07fe00f40bc841f084231e462a814f2852077c157403da42a3f0c8fd85fb007a0f920c8c40718f21cdc3948419082e18c4496819107fe188c1fe841f0ca6128cb0f89050a9e000436181992d4a315490a8fc323de47ec86685a30b7617ec1f281cd28f50666329892d24323f148fe91f1219e17ec1f281cd0b7e1e0c3d885a9243506461cd8c78831f19542de8be68097012c158417d826e3b0c01987a682eb153c039415d816620dc0c7415b8a12032c557415383d6078a053c0a707b9033606681531e0a106c8ac40cd82b6054c782841b019a1c0c3b680be819b472cb6b80cd1f5e0ffc12383f50802090c8cd918d2216471c0038701006211f41a640cdadae47248e585a302b608b40ba910d048246340ae80cd0976471c1fe83f323362a548da41758b46054c782841b261e21cc96896070496013c3b680b882b7472c0a98f05001a10b40a98f05233605d48da83f307ea471c7d7815b30ca07c4003816108fa124c12b4175a33608b4320851710f6201497c41738dae155a0aec1531e0a5f940398241231a106c12082430eda3b0c05c82172e55056e8e5919b005e4724116864907e6471c0ad80cd09760a343b9415b82a63c1401a979318e5054e02c8136829b05f42184143a676208cadc402b8a6a00aa09dc1b9133904861d1840e82131154b2382f281bf037c2738c7881bf16c4326864f004a12bc1f883fd0be631e401d81d90002182c64180d5066e037c9a2402583ce0092079c1e70be5037e9c9851081bb25bc2b940db805a00a475040bf809e16ccb5c800100320c2c05f81d303ea23ba03bcc8b0dc201da06ac0190bea16c42f993bb034e170c2e083ff0c9e09240e7800118f20ff4157978b07e2027418382f306121442068c6bf012502be3198192814f0a7c07c40a18b66024c9dd811a81270ba40498693092d024e05a85eb0bd218cc12d83a70c86086c0a182a104bd02360cc81748117139c270937680ff3e349bb4077942e29441698a3e8087013c4fd400d800a0fc41ff800d000e01dc7da91bb005a0ff402191d1122e0584674879110fe241430591d523961a9465891490556112c2c0407787fa00341ff8007008616a403b8fb1236e00b42fd89050c16473c4f8864914fe2a3c43a80cd0eee5f940399673217d01de03b8fab00fe1e5443e84a70c9224148dc407f91760334482860b2fca46e45218073217619242de81ba80ef1bec23f85a925b221ec43c879310fe01dc0b0807d805a33a203bc6fb120a182c4b485808087001c0218fad238646fc28591b3000a12a2021c00701d211b402191d11f6a20cc8dd4043800e001448285a90086473c7d891b70c9200b454780cd2fca180485f40438b52195437d87e11f564b643c08d44801b0034786800707fa474c8ec83ff120a0fc47db91d7237a) (ReplayFast.packedGroup 6 0x5de45a24089801e036202ac00f028100f60078a83029600f42a2985c807b003c541834f0031003e0758b3d009e2854499893102b206b402a8b45015e00fc263808d162a033c5a98529117a4c4442a8b4d0f4a02245ad936d00021b6c01e9111003202e41a885432972523c00781d30b39033e0468055168a02bc01f80eb167a05640278a15038a2294592972b01de0b4488880cf169a148c59b827b16b62b9c96283510bea09e463c8148819f043405788a5007e2c943a98159011a5cac58a8055168a013c50a81ad01d62cf4276829b16b614b41aa819504f62c0c457882904de107c0678b8702422cc2086c0af007e03ac59e866b16b62294592804f142a09ec5738351096503be057803f114a2c943a98159011a5cac58a8055168a1a040758b3d098e013c50a81ad06e622843fb8b5b102a0a6c1908b4c811b01545a280af007e1a040758b3d009e28540d680ef16b602345a982c32b862d341688110811b03bc5ad8055168a02bc01f868101d62cf426381c5114a2c94450832905a2444459b8115136602345a6872f0b9e055448a40ef80324db4027810c81db06b44709321011102be0758b3d00aa2d140768b53098614a40278a15035a24cc498856d10aa1e9405786f326da2c540448b5a815f013c50a81ad01d62cf402a8b4501da2d4c26185290ada214c42080af162a22ac05c8153169902be0278a15035a03ac59e8055168a03b45a984c30a5215b442b88371b222c2407788b3169a10cc05740ed80aa2d140758b3d098a2294592835b310e013c50a81ad03022c240878537083e2d340ae8b3080ab03b40e288a509be2c9408c8b5b02365634219983f05a21eec02a8b4c823703b401f811b05a2233208dc04f142a06b407688a5164a04645ad80eb167a14b4335832915721c74269959482330884076c0ed16b62d4c0758b3d0232134401f82e9029d04660768b5b26da03ac59e8b530a52013c0ac800515ce00040a781192222043401e411981da2d6c0008b5326da2c940758b3d0a524f6c42a87a510a620843f1800502b2013c50a824d25e22c54b95828f1afe09bc11795a9262a02e4067871f041e2e1ca0484111661043619f80b881db2d4c07688e110be1fe408682d105ca58cc592410d96a6013c50a80ed126206b449988e110aa1e940448b1501d62cf4b418b09023210ccac6803f2c860434888411991c2214c420933b169a0446086804f000a046457340ed96a603ac2678b3c81d703ac5a9811b007e135408882d102d6070c0758b5301da2d6c09f88e110aa1e940278a15036a24cc4988089162a0cbc1bb411182d6070c0758b5301da2d6c09f88e110aa1e9442b87dd009e28540da8933126202241728b1502220bd41978b45059a2c220b5c0eb16a6046c01f84d5027e03b45ad8b2501d62d4c08d804f126624c447096712222001400c80b90c522c540b4c337042e0c3a09fc13f0031050617293671505046e08d94771649046e00c811b027f2a0c093c55308c1046e1b58019045a03b45ad80eb16a6013c4998931026202e408d968b1629046e168801909ce0dc4628943c8233561405c40ed99060062075c54901d6220c59240eb809e2854075841f166202cc5ad851912660dac0d981471506149409f81c5310e139401f80ed2c322c22075c119028e2a0c2a480eb0031046602788a5017103ae11688a5164a2d6c194874d08b60d6c0278a15035a24c40b58b4d02821b3c093825d19a605a43d18841285e4cec20f8b310166046c0758118824f151c041841f1662049c5a284d9083e151ca03952b0e4e1ca4bef81d70a061bc45cb839d0809049e24a812682d7151c015841f168a2cc4093c0c50746621c272803f099a497206cc2fb1505017e17d8b5a804b019c02f812b004a153c03980350032049c06c934325c255ac1208243042e011490e868513cd036602f812f0a9e0094093952525ea099cbc6801923b2013c03992a901b214641db818300ee00fc118895f24a210a4230860b07e22d04287899481b3017c012803525524a9c38d9251077e03649374127809e02e402f812f004a153c95494bf00a613944668c79018a05ac9374025806a019402f812b039201142a780010b660ae48ec91010eda07ec05f92e10c9e1934012872f0612049c0639141056655fa0b5c3bf24a1017e950800502d64aa41e4925107fe0fc41fe9005250e4a9c63c845b0712017a0b5c183120a49bc1de925082bb03bc0a0815c82a703140a640f1a97622cc0788292829f1d6c406413f827e2c845a68287142104fe0158a5c823719542d488f90ef6189c43980e510561a1c21f40898a5617340448d12820f0b4404b4101816a31e2028c05100e503d67e7816d29c903463ac8ac2802f020c00b400f801e18fa05dc001097102d627398028057136401540af82aa071a054c00102a501ee08a807a811b0a541634067ad86006201fc019007e2d54bbe80d1007e10a45aa403f811a019c54280a916ba15a455680af162e02ec07a8b59016a04fc19193ff01062ff41a1803e81eb019c54280af162e02a45ae822d127224dc320968a817702a45ae80af162e019c542822d127224dc0688641085a51cc50b40af815e02ec068842d0a0d02ee0578afb009e285c13994ef16b102be0548b5d0662085c0688101281502a6054804f26da301a054c001011a)))) (q (q (ReplayFast.packedGroup 6 0x1e43728b81017214e4a9285d2804b013cbae854f00e60004363803f00e231cc1b68a7716461354b36815f02c6022c20095048017002c4b04017802e0ba402586c6802f0004628854f05564ee400b8393001a241463c83fd005e153c0398c51009e016421494ef2a4a4b8421083b7023a00fc10e811b0462307457a8110802f153c15593b918a2005c02394ef25c20092023cc510a9e00be02780192d86090406c4025885200dc320854f00e60014027975d0032047401f821d056e31cc1a8833709aa08c4abe8a73133e0ab448c8628802f00d42a7804f030616cc2fa97d92a16231c0a8876d25c21abc02340099e3a009400e8649000a168c0048f0f01123a841fe83f11e261dec43d879301464eac06d8ce880130004012801d1dfa00243538f1e8013002422d800501123a840178025003a169c11280171e3a4d54ab7838b0ffd005e012801d0c923c72004c009004a0e4cb694009802e0014012801d0b4e022475080a31e3e120403693ab086e0024224406d8aea009400e83f31e261e140448ea100da028478e4017812e00140448ea10146005c78c808d026e15d478f84810fd2013c51180891d42005c78c8025003a04d404283f30f0a3c7478980a18bf61ff440092d326060f9cb0a84ed269d023622d80891d42001405180171e323bf4012801d0b4e3c7c3538f1d26aa200c43f82031e2a120c1e48f16811302240618ede81133c74012801d0c920014051840107fe3c64787847d0e1e331a012c0890176009432085b3009e5b0c2268703000202341b8800104bd0236000863904bd0226012864100c23c7c02785f51d0a02240348e87297e1132044c45b18f23c3c24080a2804b000477e8089000216cc00c81d3004a007ca9e80b501a9009600c864d0c9e171c9dd805b049200940798607042618f2012c0a1074e0092044c00f00c22f3a020c08d0081021ebc5801918f2007c2e385b3196d00f6044916522ba0f1c776403185ba00a608a803726fd007609f80310052486c00e96d2806300a48f19219014600c401e8fc5010e484c23e893f1145021e01e8fc52432028c01491e300620fcc8fe806d0182228c3fe880725a61e84bf484ed020a03a40739205010e455a060c0a30052478c240921a807b00a48f18083007a486a014d2190182002c78d80a30c16486c01492048183002c1688136803b028c00591e325da201c62b91570182484c01e8161003903060519219000a002c8f192ed10024c0c401883f100e1e543fe92d318ae455c0609205090200f401782d1009e0fcc8fe85fb07ca01b4ae38ce92c2a0f9c20386410dda13b43bc84032b9e483449d849509ad03060608f1b00160502060c0c1028303a40d191e2818348640148433018231e209fc001232100a6014846d01d21954082934d111e21dc38d9212807b3f1405185ad25da2004981800508020fd490991fd2ab2486201bc0190a9e10b40a881b901ea075401b81a700fa04fa01bc1b9085a0d3c01e80f5006e10a4133830d09d500deb23842d006e054401a82a705e61974032413faa160a9c01b4121835206f4282814482375d74a5a41198b8e5e52088c1b509aa207435583d328be55f2087c6d10339043630f9318821314ac22388e082073674a7883cd30cd03fe05482488043008412740f789da5ddc471851f150d02b6056845681df177c2f1803e81d716c49dd40e38c92003a04ac183293e025205ec4810179036612c80b8819f013c4de40c782a207444638156816f1da4a2940afac4e01da052ca7704d627ca046c69326dd0206216875d0c9a01bcbec808d01be02940578429084221ac000801f118e0544092910507de25ac27581e90b660202057c4012f0a0062052c06f27e9023603780010b6602ec9dd835104fd01c66418c7880df19343ae831300e20864049820500961c349b783fd003d017e03480052d862e3202ac0052d15013607b80f8804f071426f9526804b4eec9b787630772165c2d0401d8f42040c23b845b072600740ee80b713725bdc28080250002033462881f3022e060c0d097b52996070c02b4025800204da00ec0310f4203fc004810308d6120402a804d0f2a0e4c01280271e8a017c00e80a480bf11ac240929300de266402f406f8486091c0374027804a00c43d080ff0012040c240845b0f2a0e4c22a84ab011a0064121824711ee0aa408481d502ce009c030408d88b61154255801909020e4c116947912f5009601887a101fe038c00481030902116c02a8795006a0234b7b80af004a08b4a3c80d91ffd009624080af08b6115425596f7004a00d4b0582ab018e033c11f921701b3140407d40cf9fc60efc80140c78cc651e409a95f31ffd02be22d801908aa090c12388d50a9e5f02046c48108d64a4c0468019055601ba046c393000a0064a3c82430149022604489af1ded02261e083cd22d9017e235848108b6031c02f975f079a3d1202fc39308aa12ac0b3405588fa040a01ec1b9274205f2007c00f1506017c02a8317007a2d340078a83028e2d4c0758b3d009e285436787e5011a00fa02ac0eb167a003c541814716a600f45a6851b009e28540da81b900aa2c940448b5b0d9e023401f88bd09a20d2c3f2866b10ae2c5487c889927e62b9c0bf8165161102360078a8307be2c5401e8b4d009e28540a38b53036a06e40758b3d1cca) (q (ReplayFast.packedGroup 6 0x16e01b801b0032016c0338063123e00ba033ce7d2fde03ca02dc0711ca202ea01bc03106d609a408e845c8063005403380790062006c00c805b000239f405082d900ea247c05185e5006e00741158329015901d600a806700f200c400d805b000239f405082d90102028c01b8075293e03ac4eb809e80eb01e473e80a105b202040518075006f10a401b809130a202b2033c001001600c4033807300b6006c00a807581aa007a033c03100ba00c414080190036016c033936f30a615f403a80870242002403d8a91020e3c2c37e8f0c80f7006c033857d001200c4140801900b64dbcc298075010e04841918f3d175501d608c806780b6006c9f6805b03b6019c01882810036005400c821f0ea210845d880b300ba179426a965b2a22020c42b87bf0016083408393af1521019e03a805b29de026202dc06708b900c600c96c300f629c4042809308ba2bc4063807515ee06d400a803f09aa544c42b885f106e1f743fc81b900622bb411887db2c860c7411e8aef01e203d409d805a80f702140498af101b201d457b890f121a031c00a803f003601540988aef05a208c44d982950e5e0c4403d9392810b117400d8081123d01d600d933f014d006e00c801b00ea0d0c22e808508522bda042c01b003201d41a1835101260364487890d018e02fc0588015014a00fa03ac019068602c405f808500ea09bc00c8351024102fe00d801906860d3c04e40b180320d0c00d8019066e01fa042c01b00ea09cc007826f002a00fca77891b123202140528098810b006c03a82730852003a03ac015003600fc18b801906860d3c19b8351013a02ec03f80930ea61b44058808500ea06bc3a988530fe2229c08496dc816300641a180a78852117203ac015007e1f8c053951d0cf61a0c14796a10185006e00c8343002a006403180d9069e0cdc1a8801b00ea0a0410f8a9102422eac0588429013102c64b38965014b13540764075803600641a8834f00c6005405680a1014601e416c9633035e1fdc42d842928e2026200dc01906a20cdc1a78317002a09a41358121014a02d401a874700ea039c34080a710a6229c08780db0162032c04c810b003502c644d806280eb09a400a826b006a00641a881210e8e0cdc05a834f014a0c5c05880bf00ea043c45788a710b6029c3308683013251d403640bf822e005401a825309ba02646c2807709aa0332058c019069e09a4052833704d602d41a88121002a00d43a38063062e0b740368683014e214c453810f01b6226c04c84d511c1029e36883610fc603941289464813b29c453b826f0181024e5948afd04de01c203fcb0f15de09bc058405b8606034200ac019002a016cbc7845c80b70ba402d407d87e21c5c0294061803a03dc071891c80830104007405b80c2005400c86c728ee01fc120801509c2031427484e700fa1c5c08f83f100b603e203ec01500f901fea04807d89d2014a030c01500c20064bc78015017d01be12c80a70add016e6408068808303041438a76802b1d8c00a805b0e6217ac037864d00fa010403f80930d6e037c0f3801f0dbe0272020c0410e6102763268019013a067ca05824101f10106174807d0c9a1d8c00c80410b424dbc080801e8083016c03e864d00de17ac00a87630e5e1b7c04e8041003e037c1d3409d813a318207bc00904160072025c1b30095025608880f717f5013e0278094815f013c05740a5809e029207ac04f01e904be027815a823f013c08f412b809e0532092c04f0521026602780988243013c204411b809e0782088c04f04e101de02780768217013c4d14105809e0f5207bc04f17c103ce0278a6c81d3013c53540e7809e05da065c04f0195036e02796c881b3013c22640d3809e235a068c04f141d031e0278a028187013c50240c1809e27aa05dc04f141102e60278a20816b013c52040b1809e281a056c04f13dd028e0278a3a8143013c5184091809e28d2046c04f1489022e0278a468113013c5274085809e284a03cc04f147101c60278a1880db013c51e4065809e27ca025c04f13f1011e0278a48808b013c5264035809e2942017c04f14a500960278a4a802f03dc5a888e31695003627185f4801700bc210800b09820094017812f0852005ca77854f00e6047401f804f118e00d40488b7100ca01149709525006e04ac0e881512eba049402c821d056e1d440d88abf10a621644108797001a011c13782310262567c0df8afc808f2bc4c1b948901622bd41ed80d309ba12fc0418405015a14040b9400d804a005c2a7800b025e00bc039803f29de10a401a8065008a4b8410e8751023a013c4638b7100b20e4c0068c79022208c426e8af4805f019c012801700160494097802f04a631e4023800f00d203bc2ba8b9a808f005c0ba402f8a9e013c4bc80b8804b0064005803500ca01140278017025e153c0ea876d04ce042c2784017801604ac09780350a9e060c2d989052c16069c025804f03a217d42f98037085218bc2e1864f1592005c09086dd018d005e2e1862f0c9e2b240908309268a0cdc07c400b806a153c0278059002e00040c68c512a46002c2ea81830b66069c46381d10356071402585f52fb209fc97086af0132084406880cd00ee087c118881d08a2108457a400b8032153c03980170002548c0c68035009e0754586975d03a20714005802513ce) (ReplayFast.packedGroup 6 0xcc2ba8f291e9e003463c40338a32008c00885e3310e13940168c791e5500460088039083e014c29b804d0046017411b8033028e621c024802d00d200fc26f84e5006e017c1d1852d24ca572c7a7403f802200e429b988700d200b402081470092107c029804d0046017411b8033007e017c0158037099a0e8c7a495cb24bd00fe29684d300b500460258069005a010411b8033028e0124292803f00be1394276804d004601742a3805b1e9e107c2668011006e01cc09492fb032e164ca40404b807e545402f403f802a08dc019852108b613b402080690e8e19ac269803f006e015ca948681031500fe01684df253d008e0258b1f001e008c5948237164602ec1398af1000a2b6c00f803f07620ebc20a82c903aa14e40fb94be8097003c02786a100d2008c59482371646135405d827315e2001456d957d10ae20dc0da84950dde0b44bc2835100e256641d0946925ea048a011c023009e02ec007804b09a6133458e8b1f028e01cca02802b14ee0e843938b21083e612458d84330285012e011807500fa2c7c007804b0c222b6c02786a100d21d3c05d814714ee139458e866b0a5a54a444f889710762054446809100aa09cc5908b0f15e214dc047407d809e1a84034802d083e2bd4033c06724bd01d600780230176013c3508069083e2c6c03983a12b72209440883d700b2009a039c4df038a045c25e952b25221a5429b85470545012e05d800f009e1a84034802d0e9e107c58d86210c962204443883710520e04adc8b1f0096137c94e404b8742013c3508069005a134c1de8b1d090e4932011cb23001e013c350806909aa02ec1398af1000a2b6c0da86eb00e6215c44c874f00463e94390861d003e1ab40649409009650f4107812701f9008e591800f009e1a8426a80bb04e62bc40028adb036a1bac03988530e9e191403a8a7701062c3c01186810d062c7c580834f00fa02a4be040759646003c02786a109aa02ec1398af1000a2b6c0da86eb00e6215444687a510a6246c03a8b0f042e0cdc03e40758a56183c0428bfd010e062201fc075065600fa03ac075017615a435084d5005200b41398af100de01c4590800b1e92024c7a74075817615a402c832b005a09cc578806f00ea01c459081390206024e26e851b163900a6350802881231a04263827c811f085c4a140898da20214689870717fa4cb4043c67f0cfa4c62042c7e30eaa344c368951d0e0e008c1918bfd165a4d6432b810c81070cf410b807c81031a0c16b85e10d6501e603c813880ff0d7c34593c680fb005c12440298bca00a203dc1cb083e023203cc575027900a6077800e8007000c0144075800601f2006c0030019017e001805e801f000c007407380060372038c003023d01be001812a8097000c025406b80060252034c003174d018e0018068809f000c02740618006598202bc0032759014e0018bfe809b000c044404980062ac2021c00317b101060018c1e8077000c5f640398006305201bc003181d00ce0018c20805b000c2fa401f8006014a00bc0030156090c01c8247002a006c0ea80012d8603e403785ed002e5be431d859b01360a6406792b72712018200bc993259a013447780fb18a1004e0098003002e2ac41408042802f0a14141806480270104001c0010016007c2da9347007604dc30593930006589c13185970b3e006a001c00b0002007c63c813709ba00cca34871b0c164e4c016978d0a264d1c6418013034a10a401b8003002e250201bc01f268e00cc4ec94ef0002002c63c88ef00364b34120820f002608ec01681370e36320c0d280150852015c3238b2e8067002c00088ef25c2006a016c0010016007c06f8136803f002c0008015003e4fd40058001003e004ca92802d022a266c00d80ff003100b60058001003e1084bef94ef002a10a400989d9068e0064115802d0492083c00d823b030e05c44818b2f15460b5c53c402d8032002c000824111de00da009c02d006601242a58012802f018c00b402d800200b2033c0c50035018e02e8124806f502c00d402d8032006c31982430c05004e64c801a80073c2c0018eff00ce3c3401b8f03000e00b40018eff0b52004c00483fd1e0e2fcc0b0847f042a018a033c3ff1d3d00de00183f11dfd000e78583931e1a001c77f80030012315c0314003800e3bfc01b8e9f000e3bfc786848125da200c400887f2606000c00482470031018e1558ee880b7621c05b85f5252d0156191810e809f0054070404b802a046a01bc23f017900c60658509009604ba014c01b2812014a00dc001006200a4135801b04e6003c73e8037123e024c005804f003200c4014826b04e6003c02a81d503a6006c73e8037123e024c00a803f04de2c04341836125820ff41ff84292d4a10841f88249013226ec58d820f09aa03f43159427011e2c8202ac031005209ac139800f006e006c48f8031005209ac139800f003639f402a8092809f013c0b84055806200a4135801b003209cc0078e7d006e5494bc687e700fe0ee413789191236002c0ea86a30ed2026402a8097013900de00d8015006d00a600a8029003600de00580d500d500a600d8015006e00a401f80e91cfa00d2014c037003600a4a9180ba8053006ca918073006e00c4031802900da0c143b48375013100a600d805b0dd6018c00580f72a4a5e343f380290209))) (q (ReplayFast.packedGroup 4 0x13c004802300d60014011800900c2006400888e509320e8400680430092006c00f816900de1c5c01d803907b613ea008c0190002002c1154005805a008c00280b9006a00440008175045500460268009008a135400280b9004600c4b0d885710a6215444c88410f4a2234040826d00da02840b480272f0a150c28c80110049009e05a8065009a1d54069802f021604140444011ac4e001405c8351049a02d4a6f83db05925664b5b81ed03aa14e2004c023000a08dc008800900b2051c0e2802b00ba00bc0458065017214b4019802d006a19ac013804709ee227c44b883b102a22340488055004a02d40aa958510620142019c011046e0024011805d005e1d240a380650056022c02c9887030201b420f8537011a0094310807f008e0ba498f402b806e1464c438069005a13940a38009046e008c02e8033006a00ac023807b099a0e8c0334037aa2a0024011805d006a00442f184e5038a01642a3805b099a26740234009802a00240088035001b0a140114009801601a40168ec700120034272806308fa15d47a7400980d200b40048f4f1e920714a9385471809002601680691e923b1c00c8023038a04dca1a8133006e0b74089816102c63ab40048245025900de0a381c52a4e13345554033805e00942928064801b002c00880230bc6) (q (ReplayFast.packedGroup 2 0x54016824106860014006801300122f6c03b80af2726098c0084003802e002c0018007ad8600540168005001a00741b680071f66057c11580128007005c0058015005a0aac120834301ae0014001800f030e059c47e803d00f20082008cca90035003e0eb801a801b00a4027400985020a1c0074005802a) (ReplayFast.packedGroup 0 0xc8001001604dc00b800b00061c6c3058007002e5e9c0ea81d30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37712 : (runProg 6 (evenMask 217) (s37712,get4 s37712 0) p37712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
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
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h24 h36 h74 h76 h82 h84 h88 h90 h100 h102 h104 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7034 u118 118),(R u1 Z4 1)⟩,⟨Z978,(R Z4768 u84 84),(R Z7711 u122 122),Z978⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5730,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3828,(R Z7146 u74 74),Z244⟩,⟨(R u24 Z1199 24),(R Z5069 u84 84),(R Z7813 u118 118),(R u24 Z1199 24)⟩,⟨Z2156,Z5982,Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6698 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4180,(R (R Z7397 u118 118) u122 122),(R Z481 u12 12)⟩,⟨Z1481,(R Z5236 u84 84),Z1481,Z1481⟩,⟨Z2328,(R Z6131 u74 74),Z2328,Z2328⟩,⟨Z3197,Z6820,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4444,(R Z7629 u122 122),(R u15 Z727 15)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6404,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z6928,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7078 u74 74),(R u65 Z32 65)⟩,⟨Z1063,Z4788,Z7736,Z1063⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5751,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2814 63),Z6590,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3864,(R (R Z7169 u74 74) u122 122),(R u102 Z288 102)⟩,⟨Z1274,Z5135,(R (R Z7848 u118 118) u122 122),Z1274⟩,⟨Z2204,(R Z6023 u118 118),Z2204,Z2204⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4225 u84 84),Z7448,(R u79 Z557 79)⟩,⟨Z1509,(R Z5263 u84 84),Z1509,Z1509⟩,⟨Z2354,(R Z6159 u74 74),Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4524,(R Z7650 u118 118),(R u79 Z752 79)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2541,(R Z6444 u118 118),Z2541,Z2541⟩,⟨Z3420,(R Z6969 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7108 u74 74),(R u1 Z92 1)⟩,⟨(R u82 Z1107 82),Z4838,Z7760,(R u82 Z1107 82)⟩,⟨Z2108,Z5843,Z2108,Z2108⟩,⟨Z2859,(R Z6623 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R Z3906 u84 84),Z7340,(R u79 Z335 79)⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨Z2242,Z6062,Z2242,Z2242⟩,⟨(R Z3118 u122 122),(R Z6742 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4264,(R (R Z7488 u118 118) u122 122),(R u15 Z622 15)⟩,⟨Z1536,(R Z5297 u84 84),Z1536,Z1536⟩,⟨Z2381,Z6256,Z2381,Z2381⟩,⟨(R u127 Z3262 127),Z6869,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4652,Z7675,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1822 36),Z5495,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2621 113),(R Z6488 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z6987,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R (R Z7126 u74 74) u118 118),(R u76 Z172 76)⟩,⟨(R u24 Z1183 24),Z4894,(R Z7789 u118 118),(R u24 Z1183 24)⟩,⟨Z2140,Z5867,Z2140,Z2140⟩,⟨(R u113 Z2956 113),Z6674,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4032,Z7365,(R Z400 u88 88)⟩,⟨(R u76 Z1426 76),(R Z5202 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2278 76),(R Z6096 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3163 127),Z6783,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4320,Z7592,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5320,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6302,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6890 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z936,Z4716,Z7693,Z936⟩,⟨(R Z1892 u38 38),Z5648,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2665,Z6522,Z2665,Z2665⟩,⟨Z3579,(R Z7007 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7056 u74 74),(R u1 Z12 1)⟩,⟨(R u24 Z988 24),(R Z4773 u84 84),(R Z7722 u122 122),(R u24 Z988 24)⟩,⟨Z1989,Z5736,Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z6562 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3842,(R (R Z7150 u74 74) u118 118),Z261⟩,⟨(R u24 Z1204 24),Z5077,Z7833,(R u24 Z1204 24)⟩,⟨Z2173,Z5990,Z2173,Z2173⟩,⟨(R u63 Z3036 63),(R Z6703 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4191 u84 84),Z7425,(R (R Z485 u12 12) u26 26)⟩,⟨Z1492,(R Z5244 u84 84),Z1492,Z1492⟩,⟨Z2339,(R Z6138 u74 74),Z2339,Z2339⟩,⟨Z3213,Z6826,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z735 15),Z4460,Z7633,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5398,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7095 u74 74),(R u1 Z37 1)⟩,⟨(R Z1074 u81 81),Z4795,(R Z7740 u122 122),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5822,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6599 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3874,Z7295,(R u102 Z292 102)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5141,(R (R Z7852 u118 118) u122 122),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2214,(R Z6028 u122 122),Z2214,Z2214⟩,⟨Z3087,Z6726,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z608 76),(R Z4231 u84 84),(R Z7452 u122 122),(R u76 Z608 76)⟩,⟨Z1516,(R Z5267 u84 84),Z1516,Z1516⟩,⟨Z2361,(R (R Z6164 u74 74) u118 118),Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z6844,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4540,Z7655,(R u79 Z757 79)⟩,⟨Z1782,Z5432,Z1782,Z1782⟩,⟨(R u49 Z2546 49),Z6454,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R Z7113 u74 74),(R u65 Z117 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4853,(R Z7764 u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2115,Z5849,Z2115,Z2115⟩,⟨(R u24 Z2872 24),(R Z6628 u122 122),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3970,Z7344,(R u79 Z346 79)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨(R u36 Z2247 36),Z6070,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3122,(R (R Z6746 u74 74) u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z647 79),Z4272,(R Z7576 u118 118),(R u79 Z647 79)⟩,⟨Z1540,(R Z5302 u84 84),Z1540,Z1540⟩,⟨Z2386,Z6276,Z2386,Z2386⟩,⟨(R u63 Z3266 63),Z6875,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4668,Z7679,(R u79 Z793 79)⟩,⟨(R u36 Z1832 36),Z5504,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z6991 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R Z7131 u74 74),(R u1 Z195 1)⟩,⟨(R u24 Z1187 24),Z4900,(R Z7793 u122 122),(R u24 Z1187 24)⟩,⟨Z2144,Z5871,Z2144,Z2144⟩,⟨Z2976,(R Z6683 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4048,Z7372,(R u1 Z415 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5206 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2287 76),(R Z6106 u74 74),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3175,Z6806,Z3175,Z3175⟩⟩,⟨⟨Z695,Z4328,(R Z7596 u122 122),Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5341,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6896 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z941,Z4732,Z7697,Z941⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨Z2678,(R Z6530 u122 122),Z2678,Z2678⟩,⟨Z3596,Z7012,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7062 u74 74),(R u65 Z20 65)⟩,⟨Z1025,(R Z4779 u84 84),(R Z7726 u122 122),Z1025⟩,⟨(R Z2001 u40 40),Z5741,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2768,(R Z6567 u122 122),Z2768,Z2768⟩⟩,⟨⟨(R Z272 u38 38),Z3849,(R Z7160 u74 74),(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),Z5091,(R Z7838 u118 118),(R Z1259 u26 26)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6000,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u127 Z3050 127),(R Z6707 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4196 u84 84),(R Z7432 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1496,(R Z5251 u84 84),Z1496,Z1496⟩,⟨Z2343,(R Z6148 u74 74),Z2343,Z2343⟩,⟨(R Z3226 u122 122),Z6830,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4484,Z7640,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6430,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,(R Z6944 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R Z7099 u74 74),(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),Z4802,(R Z7746 u118 118),(R u24 Z1079 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5831,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2840 127),Z6610,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7330 u118 118),(R u15 Z308 15)⟩,⟨Z1341,Z5145,Z1341,Z1341⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨Z3095,(R Z6730 u122 122),Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4241 u84 84),Z7463,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1528,(R Z5289 u84 84),Z1528,Z1528⟩,⟨(R Z2370 u38 38),(R (R Z6168 u74 74) u122 122),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),Z6851,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4624,(R Z7659 u122 122),(R u15 Z762 15)⟩,⟨Z1809,Z5456,Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z6463,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z6978,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R Z7117 u74 74) u122 122),(R u65 Z128 65)⟩,⟨(R u24 Z1133 24),Z4857,(R (R Z7768 u118 118) u122 122),(R u24 Z1133 24)⟩,⟨Z2130,Z5856,Z2130,Z2130⟩,⟨(R (R Z2907 u88 88) u118 118),Z6660,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3992,(R Z7351 u118 118),(R u24 Z365 24)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨Z2254,Z6080,Z2254,Z2254⟩,⟨(R u63 Z3128 63),Z6768,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4300,Z7580,(R u79 Z658 79)⟩,⟨(R u90 Z1544 90),(R Z5306 u84 84),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u102 Z2391 102),Z6284,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3270 63),(R Z6879 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4684,(R Z7683 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5597,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2636 113),Z6502,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,Z6996,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3797,(R (R Z7135 u74 74) u118 118),(R u65 Z221 65)⟩,⟨(R u24 Z1191 24),(R Z5058 u84 84),Z7803,(R u24 Z1191 24)⟩,⟨Z2148,Z5954,Z2148,Z2148⟩,⟨(R Z2987 u26 26),(R Z6687 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,Z7385,(R u1 Z426 1)⟩,⟨Z1453,(R Z5211 u84 84),Z1453,Z1453⟩,⟨Z2303,(R Z6112 u74 74),Z2303,Z2303⟩,⟨Z3185,Z6812,Z3185,Z3185⟩⟩,⟨⟨Z711,Z4352,(R Z7604 u122 122),Z711⟩,⟨(R u24 Z1624 24),Z5350,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2478 u40 40),Z6330,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,(R (R Z6900 u74 74) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4756,Z7702,(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5662,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6538,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3614,(R Z7026 u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7069 u74 74),(R u65 Z25 65)⟩,⟨Z1052,(R Z4783 u84 84),(R Z7730 u118 118),Z1052⟩,⟨(R u104 Z2009 104),Z5747,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2778 u38 38),Z6584,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3860,(R (R Z7165 u74 74) u118 118),(R u102 Z282 102)⟩,⟨(R u90 Z1265 90),Z5125,(R Z7844 u118 118),(R u90 Z1265 90)⟩,⟨Z2192,Z6016,Z2192,Z2192⟩,⟨(R u127 Z3061 127),(R (R Z6712 u118 118) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4209 u84 84),Z7441,(R u79 Z550 79)⟩,⟨Z1502,(R Z5257 u84 84),Z1502,Z1502⟩,⟨Z2348,(R Z6154 u74 74),Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z6835,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4500,Z7646,(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5408,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2534 113),Z6436,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3721,(R Z7104 u74 74),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1090 24),Z4811,Z7756,(R u24 Z1090 24)⟩,⟨Z2090,Z5839,Z2090,Z2090⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7334,(R u15 Z320 15)⟩,⟨Z1350,Z5173,Z1350,Z1350⟩,⟨Z2237,Z6054,Z2237,Z2237⟩,⟨Z3106,(R Z6737 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z616 76),(R Z4247 u84 84),(R Z7484 u118 118),(R u76 Z616 76)⟩,⟨(R u90 Z1532 90),(R Z5293 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2377,Z6246,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z6855 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4640,Z7664,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1815 u100 100),Z5462,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2595 49),Z6476,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3501,Z6982,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7122 u74 74),Z141⟩,⟨(R Z1176 u88 88),Z4888,Z7784,(R Z1176 u88 88)⟩,⟨Z2135,Z5862,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6668 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4008,Z7357,(R u104 Z386 104)⟩,⟨Z1412,(R Z5196 u84 84),Z1412,Z1412⟩,⟨Z2269,Z6088,Z2269,Z2269⟩,⟨(R u127 Z3152 127),(R Z6777 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4308,(R Z7586 u118 118),Z671⟩,⟨Z1553,(R Z5310 u84 84),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6290 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z6883 u118 118) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4700,(R (R Z7687 u118 118) u122 122),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5605,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u36 Z2655 36),Z6512,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3561,(R Z7000 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3814,(R Z7141 u74 74),(R u65 Z233 65)⟩,⟨(R u24 Z1195 24),(R Z5065 u84 84),Z7808,(R u24 Z1195 24)⟩,⟨Z2152,Z5966,Z2152,Z2152⟩,⟨(R Z2991 u26 26),(R Z6694 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R Z7393 u118 118),(R u65 Z450 65)⟩,⟨Z1470,(R Z5219 u84 84),Z1470,Z1470⟩,⟨Z2318,(R Z6124 u74 74),Z2318,Z2318⟩,⟨Z3191,(R Z6816 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z721,Z4368,(R Z7625 u118 118),Z721⟩,⟨(R Z1654 u88 88),Z5366,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u104 Z2498 104),(R Z6344 u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3321,Z6922,Z3321,Z3321⟩⟩,⟨⟨(R Z969 u81 81),Z4764,Z7707,(R Z969 u81 81)⟩,⟨(R u102 Z1957 102),Z5705,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2700,Z6547,Z2700,Z2700⟩,⟨Z3619,(R Z7030 u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7035 u122 122),(R u1 Z5 1)⟩,⟨Z979,(R Z4769 u84 84),Z7719,Z979⟩,⟨(R u102 Z1968 102),Z5731,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3829,(R Z7147 u74 74),Z247⟩,⟨(R u24 Z1200 24),(R Z5070 u84 84),(R Z7814 u122 122),(R u24 Z1200 24)⟩,⟨Z2163,Z5984,Z2163,Z2163⟩,⟨(R u63 Z3025 63),(R Z6699 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4184,(R Z7422 u122 122),(R (R Z482 u12 12) u26 26)⟩,⟨Z1482,(R Z5240 u84 84),Z1482,Z1482⟩,⟨Z2329,(R Z6132 u74 74),Z2329,Z2329⟩,⟨Z3198,Z6821,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R Z7630 u118 118),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5371,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3682,(R Z7079 u74 74),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1070 u81 81),Z4792,Z7737,(R Z1070 u81 81)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5752,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2815 63),Z6592,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3866,(R (R Z7170 u74 74) u118 118),(R u102 Z289 102)⟩,⟨Z1277,Z5136,(R Z7849 u118 118),Z1277⟩,⟨Z2210,(R Z6024 u118 118),Z2210,Z2210⟩,⟨Z3075,Z6721,Z3075,Z3075⟩⟩,⟨⟨(R u76 Z599 76),(R Z4227 u84 84),Z7449,(R u76 Z599 76)⟩,⟨Z1510,(R Z5264 u84 84),Z1510,Z1510⟩,⟨Z2355,(R Z6160 u74 74),Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z6840,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4528,(R Z7651 u122 122),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),Z5415,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2542 49),(R Z6446 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R Z6970 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R Z7109 u74 74),(R u1 Z104 1)⟩,⟨(R u82 Z1108 82),Z4848,(R Z7761 u118 118),(R u82 Z1108 82)⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨Z2860,(R Z6624 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3930,(R Z7341 u118 118),(R u79 Z340 79)⟩,⟨Z1375,Z5182,Z1375,Z1375⟩,⟨Z2243,Z6063,Z2243,Z2243⟩,⟨(R Z3119 u122 122),(R Z6743 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4268,Z7570,(R u15 Z634 15)⟩,⟨(R u90 Z1537 90),(R Z5299 u84 84),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u102 Z2382 102),Z6260,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),Z6870,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4656,(R Z7676 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1826 36),Z5497,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2622 113),(R Z6490 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,Z6988,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3769,(R (R Z7127 u74 74) u122 122),(R u76 Z178 76)⟩,⟨(R u24 Z1184 24),Z4897,(R Z7790 u122 122),(R u24 Z1184 24)⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z6675,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4036,Z7367,Z406⟩,⟨(R u76 Z1430 76),(R Z5203 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2280,(R Z6098 u122 122),Z2280,Z2280⟩,⟨(R u127 Z3164 127),Z6784,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4324,Z7593,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5321,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6306,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6891 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z937,Z4720,Z7694,Z937⟩,⟨(R Z1893 u38 38),Z5650,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2666 36),Z6524,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3589,(R Z7008 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z7057 u74 74),(R u1 Z15 1)⟩,⟨(R u24 Z989 24),(R Z4776 u84 84),Z7723,(R u24 Z989 24)⟩,⟨Z1990,Z5737,Z1990,Z1990⟩,⟨(R Z2750 u118 118),(R Z6563 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z268,Z3845,(R (R Z7151 u74 74) u122 122),Z268⟩,⟨(R u24 Z1205 24),Z5081,Z7834,(R u24 Z1205 24)⟩,⟨(R Z2184 u74 74),Z5992,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u63 Z3037 63),(R Z6704 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4192 u84 84),Z7426,Z512⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨Z2340,(R Z6139 u74 74),Z2340,Z2340⟩,⟨Z3219,(R Z6827 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z741 15),Z4464,Z7634,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5399,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6420,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7096 u74 74),(R u1 Z39 1)⟩,⟨(R Z1075 u81 81),Z4796,Z7743,(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5824,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6600 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,Z7320,(R u102 Z293 102)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5142,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2217,(R Z6030 u74 74),Z2217,Z2217⟩,⟨Z3091,Z6727,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z609 76),(R Z4232 u84 84),Z7458,(R u76 Z609 76)⟩,⟨Z1520,(R Z5285 u84 84),Z1520,Z1520⟩,⟨Z2364,(R (R Z6165 u74 74) u122 122),Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z6845,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4544,Z7656,Z758⟩,⟨Z1784,Z5443,Z1784,Z1784⟩,⟨(R u49 Z2547 49),Z6456,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z6974,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R Z7114 u74 74),(R u65 Z118 65)⟩,⟨Z1129,Z4854,(R Z7765 u122 122),Z1129⟩,⟨Z2116,Z5850,Z2116,Z2116⟩,⟨(R Z2880 u40 40),Z6654,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3980,Z7345,Z349⟩,⟨Z1390,Z5188,Z1390,Z1390⟩,⟨Z2248,Z6071,Z2248,Z2248⟩,⟨(R Z3123 u122 122),(R (R Z6747 u74 74) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4288,(R Z7577 u122 122),(R u79 Z648 79)⟩,⟨Z1541,(R Z5303 u84 84),Z1541,Z1541⟩,⟨Z2387,Z6279,Z2387,Z2387⟩,⟨(R u63 Z3267 63),(R Z6876 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4672,(R Z7680 u118 118),(R u79 Z794 79)⟩,⟨(R u36 Z1833 36),Z5506,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,Z6992,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3778,(R Z7132 u74 74),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),Z4901,(R Z7794 u118 118),(R u24 Z1188 24)⟩,⟨Z2145,Z5872,Z2145,Z2145⟩,⟨Z2977,(R Z6684 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z421 1),(R Z4124 u84 84),Z7373,(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),(R Z5207 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u100 100),(R Z6107 u74 74),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3177,Z6807,Z3177,Z3177⟩⟩,⟨⟨Z705,Z4340,Z7600,Z705⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨(R Z2475 u40 40),Z6316,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3299 127),(R Z6897 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z960,(R Z4751 u84 84),Z7699,Z960⟩,⟨(R u102 Z1899 102),Z5659,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,(R Z6532 u122 122),Z2684,Z2684⟩,⟨Z3603,(R Z7014 u118 118),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7065 u74 74),(R u65 Z21 65)⟩,⟨Z1046,(R Z4780 u84 84),Z7727,Z1046⟩,⟨(R Z2002 u40 40),Z5742,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2774 u38 38),(R Z6568 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3854,(R (R Z7162 u74 74) u122 122),(R Z273 u38 38)⟩,⟨(R Z1260 u26 26),Z5099,(R Z7839 u122 122),(R Z1260 u26 26)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6008,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u127 Z3051 127),(R Z6708 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4203 u84 84),Z7434,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1497,(R Z5253 u84 84),Z1497,Z1497⟩,⟨Z2344,(R Z6150 u74 74),Z2344,Z2344⟩,⟨(R Z3227 u118 118),Z6831,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4488,(R Z7641 u118 118),(R u79 Z745 79)⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6432,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z6960,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7101 u74 74),(R u65 Z62 65)⟩,⟨(R u24 Z1080 24),Z4806,(R Z7747 u122 122),(R u24 Z1080 24)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6611,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7331 u122 122),(R u15 Z309 15)⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨Z2224,Z6040,Z2224,Z2224⟩,⟨Z3096,(R Z6732 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4243 u84 84),Z7464,(R u76 (R Z613 u74 74) 76)⟩,⟨Z1529,(R Z5290 u84 84),Z1529,Z1529⟩,⟨(R Z2374 u38 38),Z6234,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3255 127),Z6852,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4628,Z7661,(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z5457,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6470,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3467,Z6979,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7118 u74 74),(R u65 Z129 65)⟩,⟨(R u24 Z1136 24),Z4858,Z7771,(R u24 Z1136 24)⟩,⟨Z2131,Z5857,Z2131,Z2131⟩,⟨Z2912,Z6664,Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),Z4000,(R Z7352 u122 122),(R Z375 u40 40)⟩,⟨Z1399,Z5192,Z1399,Z1399⟩,⟨(R u36 Z2256 36),Z6082,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3136 63),Z6769,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4301,Z7583,(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R Z5307 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u102 Z2392 102),(R Z6286 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3271 63),(R Z6880 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4688,(R Z7684 u122 122),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5601,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2645,Z6503,Z2645,Z2645⟩,⟨Z3557,Z6997,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,(R (R Z7136 u74 74) u122 122),(R u65 Z225 65)⟩,⟨(R u24 Z1192 24),(R Z5060 u84 84),Z7804,(R u24 Z1192 24)⟩,⟨Z2149,Z5956,Z2149,Z2149⟩,⟨(R Z2988 u26 26),(R Z6688 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R Z7387 u122 122),(R u65 Z446 65)⟩,⟨Z1465,(R Z5215 u84 84),Z1465,Z1465⟩,⟨Z2304,(R Z6120 u74 74),Z2304,Z2304⟩,⟨Z3186,Z6813,Z3186,Z3186⟩⟩,⟨⟨(R Z718 u74 74),Z4356,Z7607,(R Z718 u74 74)⟩,⟨Z1629,Z5352,Z1629,Z1629⟩,⟨(R Z2479 u40 40),Z6340,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3318,Z6917,Z3318,Z3318⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4757,(R Z7703 u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5692,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6539,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3615,Z7027,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7070 u74 74),(R u65 Z27 65)⟩,⟨Z1053,Z4784,(R Z7731 u122 122),Z1053⟩,⟨(R u104 Z2010 104),Z5748,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2779 u38 38),Z6586,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3861,(R (R Z7166 u74 74) u122 122),(R u102 Z283 102)⟩,⟨(R u90 Z1267 90),Z5126,(R Z7845 u122 122),(R u90 Z1267 90)⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R Z6713 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4211 u84 84),(R Z7442 u118 118),(R u79 Z551 79)⟩,⟨Z1503,(R Z5260 u84 84),Z1503,Z1503⟩,⟨Z2349,(R Z6155 u74 74),Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z6836,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4504,Z7647,(R u79 Z749 79)⟩,⟨(R u102 Z1755 102),Z5411,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2535 113),Z6438,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3415,Z6966,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3722,(R (R Z7105 u74 74) u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1091 24),Z4812,(R Z7757 u118 118),(R u24 Z1091 24)⟩,⟨Z2104,Z5840,Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,Z7335,(R u79 Z328 79)⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨Z2238,Z6056,Z2238,Z2238⟩,⟨Z3114,(R Z6738 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4248 u84 84),(R Z7485 u122 122),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u90 Z1533 90),(R Z5294 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2378,Z6248,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6858,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4644,(R Z7665 u118 118),(R u79 Z786 79)⟩,⟨Z1817,Z5463,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6479,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3762,(R Z7123 u74 74),(R u36 Z157 36)⟩,⟨(R Z1177 u88 88),Z4890,(R Z7786 u122 122),(R Z1177 u88 88)⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6670 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z390,Z4020,Z7359,Z390⟩,⟨(R u90 Z1421 90),(R Z5197 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2271,Z6092,Z2271,Z2271⟩,⟨(R u127 Z3153 127),(R Z6778 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4309,(R Z7587 u122 122),Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6291 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6885 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z917,Z4704,Z7688,Z917⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u36 Z2661 36),Z6514,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3572,Z7004,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3816,(R Z7142 u74 74),(R u65 Z237 65)⟩,⟨(R u24 Z1196 24),(R Z5066 u84 84),Z7809,(R u24 Z1196 24)⟩,⟨Z2153,Z5968,Z2153,Z2153⟩,⟨Z3018,(R Z6695 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7394 u122 122),(R u65 Z452 65)⟩,⟨Z1471,(R Z5220 u84 84),Z1471,Z1471⟩,⟨Z2319,(R Z6126 u74 74),Z2319,Z2319⟩,⟨Z3194,(R Z6817 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R Z722 u74 74),Z4424,(R Z7626 u122 122),(R Z722 u74 74)⟩,⟨Z1655,Z5367,Z1655,Z1655⟩,⟨Z2503,(R Z6346 u122 122),Z2503,Z2503⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨(R u24 Z975 24),Z4765,Z7708,(R u24 Z975 24)⟩,⟨(R u102 Z1959 102),Z5706,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7031,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R (R Z7036 u118 118) u122 122),(R u1 Z7 1)⟩,⟨Z980,(R Z4771 u84 84),Z7720,Z980⟩,⟨(R (R u102 Z1975 102) u118 118),Z5732,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2743 113),Z6558,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3830,(R Z7148 u74 74),Z249⟩,⟨(R u24 Z1201 24),(R Z5071 u84 84),(R Z7816 u122 122),(R u24 Z1201 24)⟩,⟨Z2164,Z5986,Z2164,Z2164⟩,⟨(R u63 Z3031 63),(R Z6700 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4188,Z7423,(R (R Z483 u12 12) u26 26)⟩,⟨Z1490,(R Z5241 u84 84),Z1490,Z1490⟩,⟨Z2331,(R Z6135 u74 74),Z2331,Z2331⟩,⟨Z3200,Z6824,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R Z7631 u122 122),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z6930 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R (R Z7080 u74 74) u118 118),Z35⟩,⟨(R Z1071 u81 81),Z4793,Z7738,(R Z1071 u81 81)⟩,⟨(R u104 Z2064 104),Z5818,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2820 63),(R Z6595 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z290,Z3868,(R (R Z7171 u74 74) u122 122),Z290⟩,⟨Z1280,Z5137,(R Z7850 u122 122),Z1280⟩,⟨Z2211,(R Z6026 u122 122),Z2211,Z2211⟩,⟨Z3085,Z6722,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z600 76),(R Z4228 u84 84),Z7450,(R u76 Z600 76)⟩,⟨Z1514,(R Z5265 u84 84),Z1514,Z1514⟩,⟨Z2358,(R (R Z6162 u74 74) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6842,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4532,Z7652,(R u79 Z754 79)⟩,⟨(R u36 Z1771 36),Z5416,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2543 49),(R Z6448 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7110 u74 74),(R u65 Z115 65)⟩,⟨Z1110,Z4851,(R Z7762 u122 122),Z1110⟩,⟨Z2112,Z5847,Z2112,Z2112⟩,⟨(R u24 Z2863 24),(R Z6626 u122 122),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3946,(R Z7342 u122 122),(R u79 Z343 79)⟩,⟨Z1381,Z5183,Z1381,Z1381⟩,⟨(R u36 Z2244 36),Z6064,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3120 u122 122),(R Z6744 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4269,Z7573,(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),(R Z5300 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u102 Z2383 102),Z6264,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z6873 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4660,(R Z7677 u122 122),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1827 36),Z5499,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2623 113),(R Z6491 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z6989,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3771,(R Z7128 u74 74),(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 Z1185 24),Z4898,Z7791,(R u24 Z1185 24)⟩,⟨Z2142,Z5869,Z2142,Z2142⟩,⟨(R Z2961 u122 122),Z6680,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4040,(R Z7368 u118 118),(R u1 Z408 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5204 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2281 76),(R Z6099 u122 122),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3165 127),Z6790,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4325,Z7594,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5323,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6310,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6893 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z939,Z4724,(R Z7695 u118 118),Z939⟩,⟨(R Z1894 u38 38),Z5655,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2667 36),(R Z6526 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3591,Z7010,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7058 u74 74),(R u1 Z18 1)⟩,⟨(R Z994 u18 18),(R Z4777 u84 84),Z7724,(R Z994 u18 18)⟩,⟨Z1993,Z5739,Z1993,Z1993⟩,⟨Z2762,(R Z6564 u118 118),Z2762,Z2762⟩⟩,⟨⟨(R Z270 u38 38),Z3847,(R Z7158 u74 74),(R Z270 u38 38)⟩,⟨(R u24 Z1208 24),Z5085,(R Z7836 u122 122),(R u24 Z1208 24)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5994,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u127 Z3045 127),(R Z6705 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4193 u84 84),Z7429,(R u15 Z524 15)⟩,⟨Z1494,(R Z5246 u84 84),Z1494,Z1494⟩,⟨Z2341,(R Z6140 u74 74),Z2341,Z2341⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6828 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4468,Z7638,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5400,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z6941,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7097 u74 74),(R u1 Z40 1)⟩,⟨Z1076,Z4797,Z7744,Z1076⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5827,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2834 127),Z6606,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z294,Z3876,Z7324,Z294⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5143,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2218,(R Z6031 u74 74),Z2218,Z2218⟩,⟨Z3092,Z6728,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z610 76),(R Z4236 u84 84),(R Z7459 u118 118),(R u76 Z610 76)⟩,⟨(R Z1526 u26 26),(R Z5286 u84 84),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2367,(R (R Z6166 u74 74) u122 122),Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z6846 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4548,Z7657,(R u15 Z760 15)⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6460,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z6976,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R Z7115 u74 74),(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),Z4855,(R Z7766 u118 118),(R u24 Z1130 24)⟩,⟨Z2121,Z5853,Z2121,Z2121⟩,⟨(R u104 Z2891 104),Z6658,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z353,(R Z3984 u84 84),Z7349,Z353⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨(R u36 Z2250 36),Z6072,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3124,Z6766,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4292,Z7578,(R u79 Z656 79)⟩,⟨Z1542,(R Z5304 u84 84),Z1542,Z1542⟩,⟨(R u102 Z2388 102),Z6280,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3268 63),(R Z6877 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,(R Z7681 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),Z5507,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2634 113),Z6496,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,Z6993,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R Z7133 u74 74),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),Z4902,(R Z7795 u122 122),(R u24 Z1189 24)⟩,⟨Z2146,Z5891,Z2146,Z2146⟩,⟨Z2979,(R Z6685 u122 122),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z423 1),Z4128,(R Z7375 u118 118),(R u1 Z423 1)⟩,⟨Z1447,(R Z5209 u84 84),Z1447,Z1447⟩,⟨Z2295,(R Z6108 u74 74),Z2295,Z2295⟩,⟨Z3182,Z6808,Z3182,Z3182⟩⟩,⟨⟨Z706,Z4344,Z7602,Z706⟩,⟨(R u24 Z1617 24),Z5346,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2476 u40 40),Z6320,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3300 127),(R Z6898 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z961,Z4752,Z7700,Z961⟩,⟨(R u102 Z1906 102),Z5660,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2694 u100 100),Z6534,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3604,(R Z7015 u122 122),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R (R Z7066 u74 74) u118 118),(R u65 Z23 65)⟩,⟨Z1048,(R Z4781 u84 84),(R Z7728 u118 118),Z1048⟩,⟨(R u104 Z2004 104),Z5744,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2776 u38 38),Z6572,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3858,(R Z7163 u74 74),(R u102 Z277 102)⟩,⟨(R u90 Z1262 90),Z5101,(R Z7841 u122 122),(R u90 Z1262 90)⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R (R Z6710 u118 118) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4204 u84 84),Z7439,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,(R Z5255 u84 84),Z1499,Z1499⟩,⟨Z2345,(R Z6151 u74 74),Z2345,Z2345⟩,⟨(R (R Z3228 u118 118) u122 122),Z6833,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z746 79),Z4492,(R Z7642 u122 122),(R u79 Z746 79)⟩,⟨(R u36 Z1726 36),Z5405,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2531 113),Z6434,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z6961,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3718,(R Z7102 u74 74),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1085,Z4809,Z7754,Z1085⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6612,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7332,(R u15 Z315 15)⟩,⟨Z1344,Z5147,Z1344,Z1344⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z3097,(R Z6735 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4244 u84 84),(R Z7466 u118 118),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1530,(R Z5291 u84 84),Z1530,Z1530⟩,⟨Z2375,Z6242,Z2375,Z2375⟩,⟨(R u127 Z3256 127),Z6853,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4632,Z7662,(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6472,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3498,(R Z6980 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7119 u74 74),(R u65 Z130 65)⟩,⟨Z1167,Z4885,Z7782,Z1167⟩,⟨Z2133,Z5859,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6666 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z4004,Z7354,Z380⟩,⟨Z1401,(R Z5193 u84 84),Z1401,Z1401⟩,⟨(R u36 Z2259 36),Z6084,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3140 63),Z6774,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4303,Z7584,(R u79 Z660 79)⟩,⟨Z1546,(R Z5308 u84 84),Z1546,Z1546⟩,⟨(R u102 Z2394 102),(R Z6287 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3272 63),(R Z6881 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4692,(R Z7685 u118 118),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u36 Z1842 36),Z5602,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2647,Z6504,Z2647,Z2647⟩,⟨Z3559,Z6998,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3811,(R Z7137 u74 74),(R u65 Z226 65)⟩,⟨(R u24 Z1193 24),(R Z5061 u84 84),(R Z7806 u118 118),(R u24 Z1193 24)⟩,⟨Z2150,(R Z5959 u74 74),Z2150,Z2150⟩,⟨(R Z2989 u26 26),Z6690,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,Z7389,(R u65 Z447 65)⟩,⟨Z1468,(R Z5216 u84 84),Z1468,Z1468⟩,⟨Z2312,(R Z6122 u74 74),Z2312,Z2312⟩,⟨Z3188,Z6814,Z3188,Z3188⟩⟩,⟨⟨(R Z719 u74 74),Z4360,(R Z7611 u122 122),(R Z719 u74 74)⟩,⟨Z1645,Z5360,Z1645,Z1645⟩,⟨(R u104 Z2491 104),(R Z6342 u118 118),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4761,(R Z7704 u122 122),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5701,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6540,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3616,Z7028,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7072 u74 74),(R u65 Z28 65)⟩,⟨Z1057,Z4786,(R (R Z7732 u118 118) u122 122),Z1057⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨Z2806,Z6587,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z286 102),Z3862,(R Z7167 u74 74),(R u102 Z286 102)⟩,⟨(R u90 Z1268 90),Z5131,(R Z7846 u118 118),(R u90 Z1268 90)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨(R u127 Z3063 127),Z6718,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4212 u84 84),(R Z7443 u122 122),(R u79 Z555 79)⟩,⟨Z1504,(R Z5261 u84 84),Z1504,Z1504⟩,⟨Z2351,(R Z6156 u74 74),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6837 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4508,Z7648,(R u79 Z750 79)⟩,⟨(R u102 Z1756 102),Z5412,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2537 113),Z6440,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R (R Z7106 u74 74) u122 122),Z88⟩,⟨(R u24 Z1092 24),Z4827,(R Z7758 u122 122),(R u24 Z1092 24)⟩,⟨Z2105,Z5841,Z2105,Z2105⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7338,(R u79 Z331 79)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨Z3115,(R Z6739 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z618,(R Z4252 u84 84),(R Z7486 u118 118),Z618⟩,⟨Z1534,(R Z5295 u84 84),Z1534,Z1534⟩,⟨(R u102 Z2379 102),Z6250,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3260 127),Z6860,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4648,(R Z7666 u122 122),(R u79 Z787 79)⟩,⟨(R u36 Z1820 36),Z5490,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2598 49),Z6483,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z6984,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R Z7124 u74 74),(R u36 Z160 36)⟩,⟨(R Z1179 u88 88),Z4891,Z7787,(R Z1179 u88 88)⟩,⟨Z2138,Z5864,Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R Z6671 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4024,(R Z7360 u118 118),(R u104 Z392 104)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5200 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2272 76),(R Z6094 u118 118),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3154 127),Z6781,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4311,Z7588,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5312 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6292 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6888 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z922,Z4708,Z7689,Z922⟩,⟨Z1885,Z5607,Z1885,Z1885⟩,⟨(R u36 Z2663 36),Z6518,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,(R (R Z7143 u74 74) u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1197 24),(R Z5067 u84 84),(R Z7810 u118 118),(R u24 Z1197 24)⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u63 Z3019 63),(R Z6696 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4172,(R Z7395 u118 118),(R Z455 u74 74)⟩,⟨Z1478,(R Z5221 u84 84),Z1478,Z1478⟩,⟨Z2326,(R Z6128 u74 74),Z2326,Z2326⟩,⟨Z3195,Z6818,Z3195,Z3195⟩⟩,⟨⟨(R Z723 u74 74),Z4428,Z7627,(R Z723 u74 74)⟩,⟨(R Z1656 u88 88),Z5368,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6347 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨(R u24 Z976 24),Z4766,Z7709,(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5707,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2707 49),Z6551,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7032 u118 118),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7055 u74 74),(R u1 Z8 1)⟩,⟨(R u24 Z987 24),(R Z4772 u84 84),(R Z7721 u118 118),(R u24 Z987 24)⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6560,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z258,Z3831,(R Z7149 u74 74),Z258⟩,⟨(R u24 Z1202 24),(R Z5072 u84 84),(R (R Z7817 u118 118) u122 122),(R u24 Z1202 24)⟩,⟨Z2167,Z5988,Z2167,Z2167⟩,⟨(R u63 Z3035 63),(R Z6701 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4189 u84 84),Z7424,(R Z484 u26 26)⟩,⟨Z1491,(R Z5243 u84 84),Z1491,Z1491⟩,⟨Z2338,(R Z6136 u74 74),Z2338,Z2338⟩,⟨Z3201,Z6825,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R (R Z7632 u118 118) u122 122),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5394,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z6931 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R (R Z7081 u74 74) u122 122),(R u1 Z36 1)⟩,⟨(R Z1072 u81 81),Z4794,(R Z7739 u118 118),(R Z1072 u81 81)⟩,⟨(R u104 Z2066 104),Z5819,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2823 63),(R Z6596 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3873,(R (R (R Z7172 u74 74) u118 118) u122 122),(R u102 Z291 102)⟩,⟨(R Z1287 u81 81),Z5140,(R (R Z7851 u118 118) u122 122),(R Z1287 u81 81)⟩,⟨Z2212,(R Z6027 u122 122),Z2212,Z2212⟩,⟨Z3086,Z6723,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z601 76),(R Z4229 u84 84),(R Z7451 u118 118),(R u76 Z601 76)⟩,⟨Z1515,(R Z5266 u84 84),Z1515,Z1515⟩,⟨Z2360,(R (R Z6163 u74 74) u118 118),Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z6843,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4536,Z7654,(R u79 Z755 79)⟩,⟨(R u36 Z1772 36),Z5417,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2544 49),Z6450,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z6972,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R Z7112 u74 74),(R u65 Z116 65)⟩,⟨(R u82 Z1119 82),Z4852,Z7763,(R u82 Z1119 82)⟩,⟨Z2113,Z5848,Z2113,Z2113⟩,⟨(R u24 Z2866 24),(R Z6627 u122 122),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3966,Z7343,(R u79 Z344 79)⟩,⟨Z1388,Z5185,Z1388,Z1388⟩,⟨Z2245,Z6068,Z2245,Z2245⟩,⟨(R Z3121 u122 122),(R Z6745 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4271,Z7575,(R u79 Z646 79)⟩,⟨(R u90 Z1539 90),(R Z5301 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2385 102),Z6272,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3265 63),Z6874,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4664,Z7678,(R u79 Z792 79)⟩,⟨(R u36 Z1828 36),Z5503,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2624 113),(R Z6492 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z6990 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3773,(R Z7129 u74 74),Z194⟩,⟨(R u24 Z1186 24),Z4899,(R Z7792 u118 118),(R u24 Z1186 24)⟩,⟨Z2143,Z5870,Z2143,Z2143⟩,⟨Z2966,(R Z6682 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4044,Z7371,(R u1 Z414 1)⟩,⟨(R u90 Z1433 90),(R Z5205 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2284 76),(R Z6100 u122 122),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 Z3166 127),(R Z6791 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4327,(R Z7595 u118 118),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5324,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6895 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z940,Z4728,(R Z7696 u122 122),Z940⟩,⟨(R Z1896 u38 38),Z5656,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2669,(R Z6528 u118 118),Z2669,Z2669⟩,⟨Z3595,Z7011,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R Z7060 u74 74),(R u65 Z19 65)⟩,⟨Z1023,(R Z4778 u84 84),(R Z7725 u118 118),Z1023⟩,⟨(R Z1999 u40 40),Z5740,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2764,(R Z6566 u122 122),Z2764,Z2764⟩⟩,⟨⟨(R Z271 u38 38),Z3848,(R Z7159 u74 74),(R Z271 u38 38)⟩,⟨Z1235,Z5090,Z7837,Z1235⟩,⟨(R (R Z2186 u74 74) u122 122),Z5996,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u127 Z3049 127),(R Z6706 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4195 u84 84),Z7431,(R u15 Z531 15)⟩,⟨Z1495,(R Z5247 u84 84),Z1495,Z1495⟩,⟨Z2342,(R Z6147 u74 74),Z2342,Z2342⟩,⟨(R (R Z3225 u118 118) u122 122),Z6829,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4472,Z7639,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5401,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6428,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z6943,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R Z7098 u74 74),(R u1 Z42 1)⟩,⟨(R u24 Z1078 24),Z4798,Z7745,(R u24 Z1078 24)⟩,⟨(R u104 Z2076 104),Z5828,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2837 127),Z6607,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3878,Z7329,Z300⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),Z5144,(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨Z2219,(R Z6032 u74 74),Z2219,Z2219⟩,⟨Z3094,(R Z6729 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z611 76),(R Z4240 u84 84),(R Z7460 u122 122),(R u76 Z611 76)⟩,⟨(R u90 Z1527 90),(R Z5288 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2369 u38 38),(R (R Z6167 u74 74) u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R Z6847 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4552,(R Z7658 u118 118),(R u15 Z761 15)⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨(R Z2567 u18 18),Z6462,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3463,Z6977,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R (R Z7116 u74 74) u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1132 24),Z4856,(R Z7767 u122 122),(R u24 Z1132 24)⟩,⟨Z2122,Z5855,Z2122,Z2122⟩,⟨(R u104 Z2902 104),Z6659,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u24 Z356 24),Z3987,Z7350,(R u24 Z356 24)⟩,⟨Z1393,Z5190,Z1393,Z1393⟩,⟨(R u36 Z2253 36),Z6078,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3127 63),Z6767,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4296,Z7579,(R u79 Z657 79)⟩,⟨(R u90 Z1543 90),(R Z5305 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u102 Z2389 102),Z6282,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3269 63),Z6878,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4680,Z7682,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1838 36),Z5587,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2635 113),Z6500,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,Z6995,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3795,(R Z7134 u74 74),(R u1 Z213 1)⟩,⟨(R u24 Z1190 24),(R Z5057 u84 84),(R (R Z7796 u118 118) u122 122),(R u24 Z1190 24)⟩,⟨Z2147,(R Z5946 u118 118),Z2147,Z2147⟩,⟨Z2986,(R Z6686 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),Z4132,(R Z7376 u122 122),(R u1 Z424 1)⟩,⟨Z1452,(R Z5210 u84 84),Z1452,Z1452⟩,⟨Z2300,(R Z6110 u74 74),Z2300,Z2300⟩,⟨Z3184,Z6809,Z3184,Z3184⟩⟩,⟨⟨Z707,Z4348,(R Z7603 u118 118),Z707⟩,⟨(R u24 Z1623 24),Z5349,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2477,Z6326,Z2477,Z2477⟩,⟨Z3316,(R (R Z6899 u74 74) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z963,Z4753,Z7701,Z963⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨(R Z2695 u84 84),Z6536,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3613,Z7023,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7067 u74 74) u122 122),(R u65 Z24 65)⟩,⟨Z1051,(R Z4782 u84 84),(R Z7729 u122 122),Z1051⟩,⟨(R u104 Z2006 104),Z5746,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2777 u38 38),Z6580,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z281,Z3859,(R Z7164 u74 74),Z281⟩,⟨(R u90 Z1264 90),Z5116,Z7843,(R u90 Z1264 90)⟩,⟨Z2191,Z6015,Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z6711 u118 118) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4208 u84 84),Z7440,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1500,(R Z5256 u84 84),Z1500,Z1500⟩,⟨Z2347,(R Z6152 u74 74),Z2347,Z2347⟩,⟨(R (R Z3229 u118 118) u122 122),Z6834,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z747 79),Z4496,Z7643,(R u79 Z747 79)⟩,⟨(R u36 Z1727 36),Z5406,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2532 113),Z6435,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z6963,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7103 u74 74),(R u65 Z65 65)⟩,⟨Z1086,Z4810,Z7755,Z1086⟩,⟨Z2089,Z5838,Z2089,Z2089⟩,⟨(R u127 Z2847 127),Z6614,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7333,(R u15 Z318 15)⟩,⟨Z1345,Z5171,Z1345,Z1345⟩,⟨Z2236,Z6052,Z2236,Z2236⟩,⟨Z3105,(R Z6736 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4245 u84 84),(R Z7467 u122 122),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u90 Z1531 90),(R Z5292 u84 84),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2376 102),Z6244,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),(R Z6854 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4636,Z7663,(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5461,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,Z6474,Z2594,Z2594⟩,⟨Z3500,(R Z6981 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R Z7120 u74 74),Z139⟩,⟨Z1168,Z4886,Z7783,Z1168⟩,⟨Z2134,Z5860,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6667 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4007,Z7356,(R u104 Z383 104)⟩,⟨Z1403,(R Z5195 u84 84),Z1403,Z1403⟩,⟨(R Z2265 u12 12),Z6087,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3151 127),Z6776,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4304,Z7585,Z669⟩,⟨Z1550,(R Z5309 u84 84),Z1550,Z1550⟩,⟨Z2397,(R Z6288 u118 118),Z2397,Z2397⟩,⟨(R u63 Z3273 63),(R Z6882 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4696,(R Z7686 u122 122),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5604,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2652,Z6510,Z2652,Z2652⟩,⟨Z3560,(R Z6999 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,(R Z7140 u74 74),(R u65 Z232 65)⟩,⟨(R u24 Z1194 24),(R Z5062 u84 84),(R Z7807 u122 122),(R u24 Z1194 24)⟩,⟨Z2151,(R Z5960 u74 74),Z2151,Z2151⟩,⟨(R Z2990 u26 26),Z6692,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,Z7392,(R u65 Z449 65)⟩,⟨Z1469,(R Z5218 u84 84),Z1469,Z1469⟩,⟨Z2316,(R Z6123 u74 74),Z2316,Z2316⟩,⟨Z3190,Z6815,Z3190,Z3190⟩⟩,⟨⟨(R Z720 u74 74),Z4364,(R Z7622 u122 122),(R Z720 u74 74)⟩,⟨(R Z1653 u88 88),Z5365,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u104 Z2497 104),(R Z6343 u118 118),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3320,Z6921,Z3320,Z3320⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4763,Z7706,(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z1955 102),Z5704,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6546,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3618,(R Z7029 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7074 u74 74),(R u65 Z30 65)⟩,⟨Z1058,Z4787,Z7733,Z1058⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5750,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2811 63),Z6588,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z287,Z3863,(R (R Z7168 u74 74) u118 118),Z287⟩,⟨(R u90 Z1271 90),Z5134,(R Z7847 u122 122),(R u90 Z1271 90)⟩,⟨Z2203,(R Z6022 u118 118),Z2203,Z2203⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R Z4224 u84 84),Z7444,(R u79 Z556 79)⟩,⟨Z1508,(R Z5262 u84 84),Z1508,Z1508⟩,⟨Z2352,(R Z6158 u74 74),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6838 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4512,Z7649,(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),Z5413,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6442 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3418,Z6968,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7107 u74 74),(R u1 Z91 1)⟩,⟨Z1096,Z4836,Z7759,Z1096⟩,⟨Z2107,Z5842,Z2107,Z2107⟩,⟨Z2855,(R Z6622 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3886,Z7339,(R u79 Z334 79)⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨Z3117,(R Z6740 u74 74),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z621 15),Z4256,(R Z7487 u122 122),(R u15 Z621 15)⟩,⟨Z1535,(R Z5296 u84 84),Z1535,Z1535⟩,⟨Z2380,Z6254,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R Z6862 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4651,Z7674,(R u79 Z788 79)⟩,⟨(R u36 Z1821 36),Z5491,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2610 49),(R Z6486 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z6986,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z7125 u74 74),(R Z162 u12 12)⟩,⟨(R Z1180 u88 88),Z4892,Z7788,(R Z1180 u88 88)⟩,⟨Z2139,Z5865,Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R Z6672 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4028,(R Z7361 u122 122),(R u104 Z397 104)⟩,⟨(R u90 Z1424 90),(R Z5201 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2275 76),(R Z6095 u118 118),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3162 127),Z6782,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4312,Z7589,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5316,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6298,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6889 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z934,Z4712,Z7692,Z934⟩,⟨Z1886,Z5636,Z1886,Z1886⟩,⟨(R u36 Z2664 36),Z6519,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3578,Z7006,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3823,(R (R Z7144 u74 74) u122 122),(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),(R Z5068 u84 84),(R Z7811 u122 122),(R u24 Z1198 24)⟩,⟨Z2155,Z5980,Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z6697 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4176,(R Z7396 u122 122),(R (R Z480 u12 12) u26 26)⟩,⟨Z1479,(R Z5235 u84 84),Z1479,Z1479⟩,⟨Z2327,(R Z6130 u74 74),Z2327,Z2327⟩,⟨Z3196,Z6819,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R Z7628 u118 118),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z5369,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),(R Z6348 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z6927,Z3324,Z3324⟩⟩,⟨⟨(R u24 Z977 24),Z4767,(R Z7710 u118 118),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5729,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2712 49),Z6552,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3633,(R Z7033 u122 122),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37712 ok37712)
