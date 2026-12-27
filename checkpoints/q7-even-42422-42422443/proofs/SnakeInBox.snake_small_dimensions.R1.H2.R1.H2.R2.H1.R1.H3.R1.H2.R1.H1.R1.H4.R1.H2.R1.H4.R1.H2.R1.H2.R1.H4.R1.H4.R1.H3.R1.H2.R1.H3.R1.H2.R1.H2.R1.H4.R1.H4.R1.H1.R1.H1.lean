import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s29333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 1333122668064743462) (lf 138551351017536) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728595) (lf 122609640243282) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 828753594659717158) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 6420169578360718196752) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740181) (lf 6375833612) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 118756382949384) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 14496399402) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147990677) (lf 8855337961075482624028) (lf 12147990677) (lf 12147990677)) (node (lf 33539064504349) (lf 105014501015590) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 81371108376588) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 990910677626093624) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 113261375242286) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 107758515421244) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248952553) (lf 1044916484390076436) (lf 17248952553) (lf 17248952553)) (node (lf 3408193) (lf 1098986069003436100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 1044956066809110620) (lf 6241804309) (lf 6241804309)) (node (lf 141303956283625) (lf 1044926379994873894) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301739535) (lf 102264245534736) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 12818677772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 8560117987306438590472) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 7748515314347014651954) (lf 2105591) (lf 2105591))) (node (node (lf 10134659209) (lf 11677319208) (lf 10134659209) (lf 10134659209)) (node (lf 1564859) (lf 12818284586) (lf 1564859) (lf 1564859)) (node (lf 132506789388489) (lf 891813885987192844) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 107759387836476) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 8855301945472603127860) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 891820491177246788) (lf 13490495625) (lf 13490495625)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515)) (node (lf 3342663) (lf 1098997070428012626) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 109964249595939) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 105012487602184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 828737101985054728) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 118758396756006) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971784712) (lf 10469310492) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 81368088805396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1089999768121016514) (lf 8560172030501967134728) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067569) (lf 9003056040948131495986) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302433935496) (lf 864793387331960872) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 565315) (lf 1004403883919212594) (lf 565315) (lf 565315)) (node (lf 137454927306954) (lf 1098986069003108364) (lf 137454927306954) (lf 137454927306954)) (node (lf 3244331) (lf 14496399420) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 105565330604086) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 107759388057668) (lf 15772278987) (lf 15772278987)) (node (lf 8389566517) (lf 7305793440084505690132) (lf 8389566517) (lf 8389566517)) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286643) (lf 105012488142856) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398212635) (lf 8559955857719852957704) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 14496006186) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 7379517370382741323804) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780468) (lf 990873288258060308) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986815079) (lf 1098997065461956616) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 8560172056890246201400) (lf 3252619) (lf 3252619))) (node (node (lf 12550627475) (lf 16643981352) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 105015708975160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 134148204101644) (lf 16040943823) (lf 16040943823)) (node (lf 3359031) (lf 909834884116725828) (lf 3359031) (lf 3359031))) (node (node (lf 25841275035655) (lf 109963645616186) (lf 25841275035655) (lf 25841275035655)) (node (lf 13893198023) (lf 1099000917913403462) (lf 13893198023) (lf 13893198023)) (node (lf 8121147507) (lf 909808495837659156) (lf 8121147507) (lf 8121147507)) (lf 3228003)))) (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 10994520702000933650442) (lf 113263120072776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026216531) (lf 120960775348316) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 801731997163995174) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 122608700391436) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369885) (lf 7231925392399170682888) (lf 8389369885) (lf 8389369885)) (node (lf 139105000128732) (lf 828760191998033970) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3691175955) (lf 9298086840443081441308) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311925) (lf 1004411579695415334) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642313) (lf 882796790993436684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 8560280143281303289912) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 6863008549512073887796) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490512069) (lf 122609640030268) (lf 13490512069) (lf 13490512069)) (node (lf 1990771) (lf 801722101559345172) (lf 1990771) (lf 1990771)) (node (lf 3522881) (lf 118760544239686) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 136354072559706) (lf 1974465) (lf 1974465)) (node (lf 7852499013) (lf 1098999263142862940) (lf 7852499013) (lf 7852499013)) (node (lf 136905641238713) (lf 7748515307749944885286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 9298023783451228373008) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 134148203995148) (lf 101717107859607) (lf 101717107859607)) (node (lf 942147) (lf 891787497708158984) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 882803390747803698) (lf 2056439) (lf 2056439))) (node (node (lf 14563860617) (lf 900818886352863272) (lf 14563860617) (lf 14563860617)) (node (lf 35738222010401) (lf 122608700391466) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117024664621465828) (lf 107756703416332) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 1044943972181000252) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 109963242962996) (lf 1564833) (lf 1564833)) (node (lf 15638143177) (lf 1004413780731969604) (lf 15638143177) (lf 15638143177)) (node (lf 16846315699) (lf 8560117993903508357140) (lf 16846315699) (lf 16846315699)) (node (lf 3457353) (lf 1044956074325377116) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 107215269134376) (lf 2617434119) (lf 2617434119)) (node (lf 100617462112403) (lf 122604673794056) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 118756382703624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332411) (lf 9003056034351061729318) (lf 8255332411) (lf 8255332411))) (node (node (lf 1543675923) (lf 6862972507520915324956) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 882810540257738772) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258181) (lf 972886380290555912) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 909828284765143096) (lf 8657969217) (lf 8657969217))) (node (node (lf 972878685320429704) (lf 900825483422728232) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1614019) (lf 882803389875388466) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868458) (lf 1098989367538040844) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359023) (lf 1098999263142838332) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 9150485880549023481910) (lf 10805813393) (lf 10805813393)) (node (lf 15772246155) (lf 1099000917779185732) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576181) (lf 8117450179329202356244) (lf 139104664576181) (lf 139104664576181)) (lf 3490135))) (node (node (node (lf 22541129293829) (lf 13422362691) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325524299827) (lf 1098953083654496264) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 6567788562548890320904) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 909834881834975274) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161436819) (lf 7084387479601361141788) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 1044957719029415956) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986798631) (lf 9003056017858387312648) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 972886383511781432) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 8855247898978539700270) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 1004410481391730744) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 7748380189865518874644) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 8560235113882099269700) (lf 3522871) (lf 3522871))) (node (node (lf 100617059360903) (lf 138550948364346) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165199) (lf 990902975072010314) (lf 13893165199) (lf 13893165199)) (node (lf 7986896951) (lf 8560235087493820203028) (lf 7986896951) (lf 7986896951)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 136352864600136) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 14496399423) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 7231952430489609371686) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944059559941) (lf 1116971880478474256) (lf 15944059559941) (lf 15944059559941)) (node (lf 1098979476296319124) (lf 122609640030220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353181) (lf 9002812823478508863496) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879))) (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (node (lf 11658900734477227950108) (lf 1044940128051331110) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108807751488355205487820872) (lf 127550328487948) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227925) (lf 9003056044246666379320) (lf 3227925) (lf 3227925))) (node (node (lf 120957017759898) (lf 9297978767246163886132) (lf 120957017759898) (lf 120957017759898)) (node (lf 14564270279) (lf 127550328660028) (lf 14564270279) (lf 14564270279)) (node (lf 7986896947) (lf 7748434233061047418900) (lf 7986896947) (lf 7986896947)) (node (lf 3227973) (lf 1098987168515063878) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 138555109113976) (lf 32439284441139) (lf 32439284441139)) (node (lf 1531287651155066948) (lf 1099005865245966440) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 136904835801273) (lf 9002893904764476096550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745222791) (lf 131951059927056) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 105013292908564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 990866690986704904) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 9002902918560800620594) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 1080962874132037672) (lf 14563942549) (lf 14563942549)) (node (lf 11806492703664705601592) (lf 14497079338) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117024664621449416) (lf 134148203708428) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309863) (lf 1098989367538040892) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 8560262138234951729288) (lf 118760409915460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121131123) (lf 891794094777925652) (lf 8121131123) (lf 8121131123)) (node (lf 3244363) (lf 1099005866923688040) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 136352529055784) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 891817738707189768) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 666607514460258312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 101159096746026) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 6862999529118679597084) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297269) (lf 1004411578487455764) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443580645) (lf 9002920909869565952008) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 1044936275599523896) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 1135012667535654952) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 118760075051058) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 127557845188620) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 7453376426261984362564) (lf 3522863) (lf 3522863))) (node (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (node (lf 14832722117) (lf 122610043633734) (lf 14832722117) (lf 14832722117)) (node (lf 139104664461493) (lf 7453376399873705295892) (lf 139104664461493) (lf 139104664461493)) (lf 3473755))) (node (node (node (lf 79791760605864921497911300) (lf 981902379597906006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 122605478772748) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 8560036922513145774088) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 1044942872669356074) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3556941843) (lf 9150422815860589019164) (lf 3556941843) (lf 3556941843)) (node (lf 138001260109979) (lf 122605479493652) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257863) (lf 828743699054886924) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 972888582535069752) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 7379535394676855488558) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093634) (lf 122610043519032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186217) (lf 801722100888190996) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506491) (lf 1044953873959944260) (lf 3506491) (lf 3506491))) (node (node (lf 126456052433063) (lf 8855337980866691924032) (lf 126456052433063) (lf 126456052433063)) (node (lf 1974479) (lf 1098989367538212938) (lf 1974479) (lf 1974479)) (node (lf 16712130775) (lf 118757188796436) (lf 16712130775) (lf 16712130775)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 119860592590926) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 134154915668084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554745) (lf 882796790993616934) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1206980094170578948) (lf 9297969740255699828752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424767508531) (lf 120952655151116) (lf 65424767508531) (lf 65424767508531)) (node (lf 778319) (lf 7453313342881852227592) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1044932977064640562) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 9298275991627431346204) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1098969576328912934) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1044932977064558604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 945863679390810172) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 8855274923874838855732) (lf 778273) (lf 778273)) (node (lf 119310502125705) (lf 134148203733052) (lf 119310502125705) (lf 119310502125705)) (node (lf 111830139851395719213236274) (lf 801722104780570644) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3162439) (lf 1098997069891141706) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 63225610002451) (lf 74773166129160) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248672278) (lf 134155384815724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9187586568371679461560) (lf 9002920926362240368678) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1187857) (lf 819740897712603164) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 801722103908155412) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 7453367386077380771848) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 990910677223440434) (lf 1958079) (lf 1958079))) (node (node (lf 12416458889) (lf 900819985864507432) (lf 12416458889) (lf 12416458889)) (node (lf 12953526433) (lf 12818677802) (lf 12953526433) (lf 12953526433)) (node (lf 8255266859) (lf 118760409694220) (lf 8255266859) (lf 8255266859)) (node (lf 3506473) (lf 115455969345596) (lf 3506473) (lf 3506473))) (node (node (lf 1826967) (lf 7084387493895012302902) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 1044942878508122180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389599349) (lf 990873288056471572) (lf 8389599349) (lf 8389599349)) (node (lf 3408207) (lf 1098999263142969436) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 900827140072210486) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177462849682) (lf 118756383383560) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16711885001) (lf 7231790284410349322248) (lf 16711885001) (lf 16711885001)) (node (lf 16846250203) (lf 1044936275599491114) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 8855247889082935050268) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1004418175557320724) (lf 12953526453) (lf 12953526453)) (node (lf 2007269) (lf 9002956938666584981512) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 7453367412465659838520) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 13825065000) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 105015306715186) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194347) (lf 120953527566348) (lf 16175194347) (lf 16175194347)) (node (lf 3326259) (lf 891820485607211076) (lf 3326259) (lf 3326259))) (node (node (lf 1876149) (lf 105565599039546) (lf 1876149) (lf 1876149)) (node (lf 61028197556295) (lf 1044943972181205062) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027414004498612) (lf 891794097328144404) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3318163))) (node (node (node (lf 9731907717) (lf 16643981347) (lf 9731907717) (lf 9731907717)) (node (lf 93091568025198314593337364) (lf 105015306240012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191345281055680184474) (lf 74770817564680) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 1098989367538040874) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312403) (lf 8855301932278463594524) (lf 10537312403) (lf 10537312403)) (node (lf 137451705688218) (lf 1099000914557960212) (lf 137451705688218) (lf 137451705688218)) (node (lf 16577781959) (lf 945837291111350284) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 8117513249515194957880) (lf 3178765) (lf 3178765))) (node (node (lf 51131384602653) (lf 105564793733166) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486466157489704943750) (lf 1098983324787834936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200706664) (lf 891794094777778196) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3309885) (lf 990899677409542212) (lf 3309885) (lf 3309885))) (node (node (lf 31338833174537) (lf 117660629778496) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974473) (lf 990907373118521426) (lf 1974473) (lf 1974473)) (node (lf 16577781975) (lf 9003001981259928535060) (lf 16577781975) (lf 16577781975)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1333122667058085896) (lf 9150666030031676768320) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6107619411) (lf 1098993770618060882) (lf 6107619411) (lf 6107619411)) (node (lf 66528440393833) (lf 91263491981350) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5033271307) (lf 6641530507245635469328) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 14965768204) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369947) (lf 1044909887320309768) (lf 8389369947) (lf 8389369947)) (node (lf 140754468946164) (lf 134154915053610) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147925125) (lf 9150485866255372320796) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 882810541465698342) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 1098959680723648524) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 1044953873154637880) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 131953073193006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 122608700391484) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248952553) (lf 81371108556820) (lf 17248952553) (lf 17248952553)) (node (lf 3440961) (lf 9002956972751445442630) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 136353804124246) (lf 1974447) (lf 1974447)) (node (lf 7852417093) (lf 1044957723861254236) (lf 7852417093) (lf 7852417093)) (node (lf 141303956283609) (lf 91266713354278) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301723147) (lf 9150422809263519252496) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 7248535564) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 828737105475076104) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 972885283597484082) (lf 2105583) (lf 2105583))) (node (node (lf 12416376981) (lf 819754091852234792) (lf 12416376981) (lf 12416376981)) (node (lf 1564855) (lf 14965768234) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 118759604289548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 1098986069003108412) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 9298023803242437673012) (lf 1319067) (lf 1319067)) (node (lf 128107668906181) (lf 891820484734795844) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577880275) (lf 7748461254658811691028) (lf 16577880275) (lf 16577880275)) (node (lf 3375433) (lf 8560280157574954451026) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 860285394489851912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 74770817318920) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615723) (lf 1098997067475222566) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187983) (lf 1080949679992406044) (lf 1187983) (lf 1187983)) (node (lf 66524279136297) (lf 105013293056020) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 882780301003620360) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 1098976173398786098) (lf 8658067521) (lf 8658067521))) (node (node (lf 972865490509791368) (lf 900822184887795752) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 581699) (lf 105015306321970) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 118760543928332) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260715) (lf 134154915053628) (lf 3260715) (lf 3260715))) (node (node (lf 4362346525) (lf 9150449851752004452406) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 122608700719172) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187077582389300) (lf 7453367392674450538516) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3359063))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 74774039224328) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 666607518889443336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 127550328635434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1004423673115541524) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 8560280116893024223240) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 882806689282687032) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 16912449576) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 122607895019576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 6567788569145960087572) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 9002920942854914785348) (lf 3424567) (lf 3424567))) (node (node (lf 56628003282983) (lf 9150485882748046737466) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714443) (lf 945866978798223434) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 9002920916466635718676) (lf 8121147479) (lf 8121147479)) (lf 3260771)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 10994736874783047434250) (lf 117661166649416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 122610312216668) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 8560090982201348735014) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624369291) (lf 8855139796094808195088) (lf 13624369291) (lf 13624369291)) (node (lf 12416622741) (lf 108858027065356) (lf 12416622741) (lf 12416622741)) (node (lf 1567320846287716380) (lf 7305712368694143107080) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 140754468896988) (lf 7231952437086679138354) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 5838659603) (lf 117658213859356) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 1004418176765280294) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642281) (lf 891803990382395404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 990893080339775544) (lf 3522833) (lf 3522833))) (node (node (lf 87971467575444) (lf 7084369478396991160372) (lf 87971467575444) (lf 87971467575444)) (node (lf 119310502125765) (lf 14497079356) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679251) (lf 7231925398996240449556) (lf 7852679251) (lf 7852679251)) (node (lf 3547567) (lf 8560280150977884684358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1974417) (lf 138553095848026) (lf 1974417) (lf 1974417)) (node (lf 6241689621) (lf 1099000919389798492) (lf 6241689621) (lf 6241689621)) (node (lf 136905641107641) (lf 972885282792177702) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956871) (lf 109960827043856) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 134155384815628) (lf 135802102669479) (lf 135802102669479)) (node (lf 942115) (lf 909801896486076424) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 9002893911361545863218) (lf 2056431) (lf 2056431))) (node (node (lf 14564139159) (lf 927840484519739432) (lf 14564139159) (lf 14564139159)) (node (lf 70922862567481) (lf 108864469516330) (lf 70922862567481) (lf 70922862567481)) (node (lf 1080992019110461640) (lf 14496006156) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162407) (lf 1098987168514752572) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 8855337974269622157364) (lf 1826977) (lf 1826977)) (node (lf 14564270217) (lf 945863686705791044) (lf 14564270217) (lf 14564270217)) (node (lf 16309182643) (lf 828743702544842772) (lf 16309182643) (lf 16309182643)) (node (lf 3539273) (lf 120960775454812) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4764917767) (lf 109955995164712) (lf 4764917767) (lf 4764917767)) (node (lf 133602945179827) (lf 882810539452432392) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 990866690986311688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 1098969576329019430) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 7379481341585722294300) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 882786897200971796) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 8117459179931387346952) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 945857082320977976) (lf 17249050873) (lf 17249050873))) (node (node (lf 972878685320413320) (lf 12885426216) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630403) (lf 1004410480989077554) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 118761349333004) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408175) (lf 127550597431356) (lf 3408175) (lf 3408175))) (node (node (lf 12953329821) (lf 117659958689846) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 909835982755938374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028069) (lf 8560172037099036901396) (lf 139104933028069) (lf 139104933028069)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 1099000913752653832) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 747672308961034248) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 945863679390810154) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 7748434236364146507923) (lf 7379535384781250838556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 81371108728852) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 1098953083654602760) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 8560181064089500958776) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 6863008546213539004462) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 1004418177973239864) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 972868788909555732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359035) (lf 945863681135755332) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 9298239979323086733370) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714383) (lf 1044946171204460618) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 138551887888456) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 14497079404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 972878685722312742) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9887580933094851559428) (lf 95667175669776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 14497079308) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 828737102253850632) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 882803388063383602) (lf 1056863) (lf 1056863))) (node (node (lf 1499287) (lf 138548935098396) (lf 1499287) (lf 1499287)) (node (lf 11658900736126696718364) (lf 105014501408806) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 108807751488355205487820840) (lf 134148203560972) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277077) (lf 1098979471933669432) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408724) (lf 7084387492795500675124) (lf 120956816408724) (lf 120956816408724)) (node (lf 15638012103) (lf 127556167467068) (lf 15638012103) (lf 15638012103)) (node (lf 8255332435) (lf 972875385979420692) (lf 8255332435) (lf 8255332435)) (node (lf 3260741) (lf 972892981789605962) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 63225610018867) (lf 9298276037806919712880) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 1099005860212703327) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 972886382303821862) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13892706439) (lf 136349106503696) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 81370236141588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1044909887320457224) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 8560199075189475590194) (lf 2023647) (lf 2023647))) (node (node (lf 12416360585) (lf 1135006070465789992) (lf 12416360585) (lf 12416360585)) (node (lf 96718788228421268288241696) (lf 120959097602090) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 891820483057057804) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 118761349333052) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 131953475846196) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 122610043617348) (lf 1663051) (lf 1663051)) (node (lf 66528306159669) (lf 909808493555843092) (lf 66528306159669) (lf 66528306159669)) (node (lf 3293515) (lf 134154915053676) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 1004413776705437704) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043081) (lf 6567707497755597504520) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980598971) (lf 882806686598234154) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 7084360458003596869660) (lf 3422773267) (lf 3422773267)) (node (lf 12953526455) (lf 909808494965243924) (lf 12953526455) (lf 12953526455)) (node (lf 15638241477) (lf 972892977360420872) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 101162318004280) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 13422362664) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 990896933328093234) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211023) (lf 14496399372) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 7748524331441874059332) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 1810629) (lf 990900776048754758) (lf 1810629) (lf 1810629)) (node (lf 1135043461982863588) (lf 972886381095862292) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 14362894422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325524299797) (lf 105014500835340) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 747672312182259720) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 107759387836458) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3557007381) (lf 9297996768450533867548) (lf 3557007381) (lf 3557007381)) (node (lf 104466155454618) (lf 1098959680724000788) (lf 104466155454618) (lf 104466155454618)) (node (lf 15638257831) (lf 81367887151116) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 8560199078488010473528) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 102266258800686) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 1044940129259290680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657386792662171752) (lf 828743699055067156) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3522875) (lf 118760410021956) (lf 3522875) (lf 3522875))) (node (node (lf 126455515504774) (lf 9150485886046581620800) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695889) (lf 1099000918181838922) (lf 1695889) (lf 1695889)) (node (lf 16712130743) (lf 1098997066267262996) (lf 16712130743) (lf 16712130743)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 136353267253326) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 134154915053663) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 891803990382575654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1206980094371930116) (lf 100065222246416) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424767508503) (lf 122610311200780) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827035) (lf 7748461248061741924360) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 1098976173398392882) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 810743593928343592) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1099000915765919782) (lf 516151) (lf 516151)) (node (lf 132506789404873) (lf 1098976173398310924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473693) (lf 118760409694268) (lf 3473693) (lf 3473693))) (node (node (lf 221207) (lf 9297996781644673400884) (lf 221207) (lf 221207)) (node (lf 128106595147913) (lf 134153237332028) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691)) (node (lf 3211591) (lf 1098989367538319434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 63225878437907) (lf 860268901815189512) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248573974) (lf 666607512983797768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302006923448) (lf 9002956955159259398182) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9346855575561) (lf 837755296490520604) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 1004400583371014164) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892547) (lf 7748515291257270468616) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 1044953872751984690) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14563942537) (lf 12214255656) (lf 14563942537) (lf 14563942537)) (node (lf 17248559289) (lf 134153237332010) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 990899676335603724) (lf 7181262891) (lf 7181262891)) (node (lf 3522857) (lf 1098993765584617532) (lf 3522857) (lf 3522857))) (node (node (lf 1564815) (lf 102266795671606) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 1044942872669577284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867061) (lf 1044916484390223892) (lf 68727597867061) (lf 68727597867061)) (node (lf 3440975) (lf 1099005860212736104) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376486105234) (lf 990866691188293640) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 136354006221000) (lf 7305577260705321746440) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250171) (lf 101162317971498) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 9297969746852769595420) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184565) (lf 118760074805268) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876165) (lf 990910674404868104) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 7748515317645549535288) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 14362001448) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 122607492759602) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 1098999263142838284) (lf 16175194343) (lf 16175194343)) (node (lf 3375413) (lf 9002902928456405270596) (lf 3375413) (lf 3375413))) (node (node (lf 15302295684) (lf 8855301948771138011194) (lf 15302295684) (lf 15302295684)) (node (lf 43435743043599) (lf 108858899685446) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513980596) (lf 9002902902068126203924) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 16643981379) (lf 13490004101) (lf 13490004101)) (node (lf 11363716799950764785684) (lf 122607492284428) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9224371956933029675162) (lf 882780298319052808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 1098993765584617514) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147925139) (lf 9150449837458353291292) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 105014500868134) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 118757188075532) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 8560235107285029503032) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 109962840309806) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 1098979471933562936) (lf 1646665) (lf 1646665)) (node (lf 16175194345) (lf 909808493555695636) (lf 16175194345) (lf 16175194345)) (node (lf 3326269) (lf 9003002007648207601732) (lf 3326269) (lf 3326269))) (node (node (lf 57728185999399) (lf 119859653066816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646737) (lf 1004423677276291154) (lf 1646737) (lf 1646737)) (node (lf 16577781943) (lf 1044916484659019796) (lf 16577781943) (lf 16577781943)) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 10920940896786378440712) (lf 9298239982621621616704) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7718232147) (lf 1099000918718709842) (lf 7718232147) (lf 7718232147)) (node (lf 70926621122665) (lf 1044926379994726438) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2885902347) (lf 6862891436130552741904) (lf 2885902347) (lf 2885902347)) (node (lf 12148170901) (lf 107764957872140) (lf 12148170901) (lf 12148170901)) (node (lf 6241869853) (lf 6789203534629336137736) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 1098999263142838314) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 9298059818845317169180) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860061) (lf 882796792805621798) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755017) (lf 828753594659684364) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440913) (lf 118759604715576) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 136351119769646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857281687560) (lf 108864469516348) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974505) (lf 1098959680723828756) (lf 1974505) (lf 1974505)) (node (lf 3473729) (lf 990910678565617734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 873778601320824964) (lf 3187075) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16174669969) (lf 138552827412566) (lf 16174669969) (lf 16174669969)) (node (lf 5570600981) (lf 120953527591004) (lf 5570600981) (lf 5570600981)) (node (lf 141303956283577) (lf 1098969576328626214) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301723143) (lf 9297996761853464100880) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 14966161420) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 9002839845076273135624) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 8117450195821876772914) (lf 2105567) (lf 2105567))) (node (node (lf 14563860629) (lf 837768490630152232) (lf 14563860629) (lf 14563860629)) (node (lf 1564847) (lf 107764957872170) (lf 1564847) (lf 1564847)) (node (lf 136905372803273) (lf 990893079265738764) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 909835981346619452) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 7896107282434980642868) (lf 1319063) (lf 1319063)) (node (lf 119310502109321) (lf 1004411581708681284) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880243) (lf 972878684514353172) (lf 16577880243) (lf 16577880243)) (node (lf 3408201) (lf 9003002015344788996178) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319406406267060242) (lf 860288693024784392) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116164807) (lf 882780298318807048) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 8560280133385698639910) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187977) (lf 1116978477548240924) (lf 1187977) (lf 1187977)) (node (lf 35737953542185) (lf 81370236289044) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 882806686598266936) (lf 8658034801) (lf 8658034801))) (node (node (lf 972878685320429716) (lf 12482723880) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 614467) (lf 122607492366386) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 1044943972181000204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 1044956066809086012) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 9298023804341949300790) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 1098986074036666436) (lf 15772377291) (lf 15772377291)) (node (lf 139104933028083) (lf 7748515297854340235284) (lf 139104933028083) (lf 139104933028083)) (lf 3408215))) (node (node (node (lf 22541129293831) (lf 13087801408) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325255864371) (lf 122604674187272) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 9002677715489687502856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 134148203708458) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 1044940126843371540) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 9003001974662858768392) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 9002893914660080746552) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 1135043453861691432) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 882810542673657912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 747678906030800916) (lf 16040911055) (lf 16040911055)) (node (lf 3473719) (lf 972892981386952772) (lf 3473719) (lf 3473719))) (node (node (lf 88859811084653856798556166) (lf 9298059835337991585850) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 1004418179181199434) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 972892978165727252) (lf 8121147447) (lf 8121147447)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 119860189937736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026183699) (lf 127557845188703) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259515448) (lf 9002812839971183280166) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 111061010333835) (lf 9297861653864642740240) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443187381) (lf 111057050353676) (lf 16443187381) (lf 16443187381)) (node (lf 16980353243) (lf 7748434226463977652232) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 972878686527619122) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 122610043371558) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129453998121) (lf 990883183660941324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391763) (lf 9003002001051137835064) (lf 3391763) (lf 3391763))) (node (node (lf 990879889489084564) (lf 100067638165556) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147973) (lf 14496292924) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679219) (lf 7305712375291212873748) (lf 7852679219) (lf 7852679219)) (node (lf 3178821) (lf 1044943972449714246) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 131954281660560) (lf 136355548954736) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852498965) (lf 127556167499880) (lf 7852498965) (lf 7852498965)) (node (lf 141303956185305) (lf 8560172046994641551398) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745222795) (lf 117657408552976) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 860278798225293332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 945830694041911304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 7453376416366379712562) (lf 2056415) (lf 2056415))) (node (node (lf 10805747849) (lf 963869282075574312) (lf 10805747849) (lf 10805747849)) (node (lf 70922862567457) (lf 111063492804650) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117020816129425608) (lf 127550328635404) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 945866977925742652) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 9298059832039456702516) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 945863680263340100) (lf 15638012041) (lf 15638012041)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162443) (lf 1098999269853921372) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 109964249595944) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 882780300131205128) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 1044909887320064008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 828760191729549354) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 95667980976156) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 1004410478975811604) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 891787500258377736) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 118759604322360) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 1080969471201902632) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 891817741525762098) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868452) (lf 1098993765584617484) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440943) (lf 1099005860212703292) (lf 3440943) (lf 3440943))) (node (node (lf 1319057) (lf 119858981978166) (lf 1319057) (lf 1319057)) (node (lf 1663173) (lf 1004418178912763974) (lf 1663173) (lf 1663173)) (node (lf 139104933028021) (lf 882786898073387028) (lf 139104933028021) (lf 139104933028021)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 1080973874818842696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286613) (lf 105013292728332) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 972868788104249352) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 118760409694250) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 105013293449236) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 81366679191564) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 891813888537444408) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 7379517380278345973806) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 118760075100216) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 8117315071340380995604) (lf 1974385) (lf 1974385)) (node (lf 3391803) (lf 9002956971651933814852) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298439) (lf 9298276008120105762874) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 111057922941002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 990910675210174484) (lf 16712130803) (lf 16712130803)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 9298276015816687157320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 14496399455) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554793) (lf 828753598149492774) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1206973497100812292) (lf 9150368766067990708240) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 14496292876) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 7231952413996934955016) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 118759201669170) (lf 1007735) (lf 1007735))) (node (node (lf 1761431) (lf 9150666010240467468316) (lf 1761431) (lf 1761431)) (node (lf 1564735) (lf 122606687453222) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 97860561813516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326229) (lf 891820483057057852) (lf 3326229) (lf 3326229))) (node (node (lf 120957017759892) (lf 7379535397975390371892) (lf 120957017759892) (lf 120957017759892)) (node (lf 13490512009) (lf 12818677820) (lf 13490512009) (lf 13490512009)) (node (lf 8255332403) (lf 8117369114535909539860) (lf 8255332403) (lf 8255332403)) (node (lf 3293509) (lf 9002956974950468698186) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 63225878454323) (lf 107764958093380) (lf 63225878454323) (lf 63225878454323)) (node (lf 47834326425623) (lf 1099005867393450088) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 8560181054193896308774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 122605478952980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 74774038937608) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 9002920932959310135346) (lf 2023615) (lf 2023615))) (node (node (lf 14563844233) (lf 837769590141796392) (lf 14563844233) (lf 14563844233)) (node (lf 11806492703664705601568) (lf 122610311200810) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 909834881834975244) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 990907372917112892) (lf 3424553) (lf 3424553))) (node (node (lf 1237135) (lf 136351522422836) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 990899676537126980) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389566579) (lf 945837291111677972) (lf 8389566579) (lf 8389566579)) (node (lf 3342667) (lf 1044956067077619804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 13355786375) (lf 13355786375)) (node (lf 837769598330101906) (lf 945860934235734024) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564384969) (lf 6789068426640514777096) (lf 14564384969) (lf 14564384969)) (node (lf 16846315739) (lf 909828284765110314) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 7379508363183486566428) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 1004413777510744084) (lf 136902151184567) (lf 136902151184567)) (node (lf 1908965) (lf 8117513223126915891208) (lf 1908965) (lf 1908965)) (node (lf 17248952513) (lf 1098979471933276216) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959644179) (lf 1117002666804314152) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 1004423675128807474) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 134154915053580) (lf 7584210991) (lf 7584210991)) (node (lf 3227955) (lf 972886384317087812) (lf 3227955) (lf 3227955))) (node (node (lf 417827) (lf 9298276005921082507318) (lf 417827) (lf 417827)) (node (lf 14765605060) (lf 1004423676470984774) (lf 14765605060) (lf 14765605060)) (node (lf 9298276040563618513076) (lf 8117459186528457113620) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3178845))) (node (node (node (lf 9731907719) (lf 14631329882) (lf 9731907719) (lf 9731907719)) (node (lf 11363464596172608782356) (lf 12818137100) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003407855771) (lf 9002758780282980319240) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 1098986069003108394) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3556941829) (lf 7379562406379015110684) (lf 3556941829) (lf 3556941829)) (node (lf 137451705688242) (lf 1098983322371915796) (lf 137451705688242) (lf 137451705688242)) (node (lf 16040911047) (lf 882786895388639244) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 9002920936257845018680) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477261) (lf 9297996778346138517550) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 105015709368376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723052) (lf 81367887331348) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178813) (lf 1098997069488488516) (lf 3178813) (lf 3178813))) (node (node (lf 126456052375686) (lf 9298059838636526469184) (lf 126456052375686) (lf 126456052375686)) (node (lf 13893181585) (lf 118761350226002) (lf 13893181585) (lf 13893181585)) (node (lf 16577880279) (lf 8560280123490093989908) (lf 16577880279) (lf 16577880279)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 138552290541646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241804357) (lf 134155385634932) (lf 6241804357) (lf 6241804357)) (node (lf 136905775456441) (lf 118758396362790) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1171471) (lf 9150404794865009737744) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 127556167467020) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 972878683709046792) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 7305793456577180106802) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 837765192095219752) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 105015306240042) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 101159096745996) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 990899676335603772) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 7379562419573154644020) (lf 188431) (lf 188431)) (node (lf 14564270277) (lf 134148203995196) (lf 14564270277) (lf 14564270277)) (node (lf 16846332147) (lf 828743699323617300) (lf 16846332147) (lf 16846332147)) (node (lf 3227975) (lf 990910679370924114) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 92484965266054652776169490) (lf 666607518017028104) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748167) (lf 747672307484426248) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 990910676418134054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143082815497) (lf 864776894657396764) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 860288693830090772) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 972885280778911752) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 1098997068280528946) (lf 2105473) (lf 2105473))) (node (node (lf 14564139169) (lf 1116992771199516712) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231119008) (lf 134148203995178) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1044942872669356044) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 120960775323708) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 9297996782744185028662) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 1044957722250641476) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131109) (lf 81371108704276) (lf 8121131109) (lf 8121131109)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 1080971125167358006) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322962) (lf 1004423672310235144) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 7748299118475156291592) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1098979471933243434) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 6863008536317934354460) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 118757188689940) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 1044953869933412360) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 972885284000137272) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 14630469672) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 1098983324385181746) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194319) (lf 127550597431308) (lf 16175194319) (lf 16175194319)) (node (lf 3391797) (lf 7748542345840383574084) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9150449853951027707962) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 122608834936902) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982748852) (lf 972888580119150612) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3162467))) (node (node (node (lf 900799099506311300) (lf 16644595832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716799950966136852) (lf 105015708942348) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029609626) (lf 891787497708011528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 120960775323690) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626131) (lf 9298023790048298139676) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026781) (lf 860285396503117862) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 990873288056143884) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 945857084065988664) (lf 3260685) (lf 3260685))) (node (node (lf 51129237020685) (lf 9150485876150976970798) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 1099000916973879352) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194345) (lf 118757188255764) (lf 16175194345) (lf 16175194345)) (node (lf 3350935) (lf 1044942872938086468) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 131954281152576) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974417) (lf 1044957723190165586) (lf 1974417) (lf 1974417)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 1333122668064743432) (lf 9298276011418640646208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5839151123) (lf 120960776134748) (lf 5839151123) (lf 5839151123)) (node (lf 66528306077753) (lf 6789203551122010554406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033517067) (lf 7084252365015470014480) (lf 5033517067) (lf 5033517067)) (node (lf 16443154611) (lf 107758515421196) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605853) (lf 801715504489578504) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946140) (lf 1099005860212703274) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 1004410480183771174) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500754985) (lf 91263491948556) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457297) (lf 1098997068683182136) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230805) (lf 138550143057966) (lf 121506572230805) (lf 121506572230805)) (node (lf 1477237857281671176) (lf 115455096930364) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2105585) (lf 6789203541226405904404) (lf 2105585) (lf 2105585)) (node (lf 3506497) (lf 1044953874094161990) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1581201) (lf 131956025983066) (lf 1581201) (lf 1581201)) (node (lf 7852417045) (lf 122610311331932) (lf 7852417045) (lf 7852417045)) (node (lf 136905641238745) (lf 7305793449980110340134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301985295) (lf 105562780467216) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 134153237331980) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 882780298319200264) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 8560172053591711318066) (lf 2105535) (lf 2105535))) (node (node (lf 12416376969) (lf 864790088797028392) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 107758515421226) (lf 1581121) (lf 1581121)) (node (lf 9150666052579048063176) (lf 1044936275599491084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490079) (lf 118760543928380) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 8043681235024925491252) (lf 1319055) (lf 1319055)) (node (lf 128106595131529) (lf 909834883244310596) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846315731) (lf 8117396136133673811988) (lf 16846315731) (lf 16846315731)) (node (lf 3424585) (lf 9003056058540317540434) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 107214597963816) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 105012487749640) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 891787497707765768) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 1044926380263669798) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1134992876326158364) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 122605479100436) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 7748524298456525225992) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 891813885987225656) (lf 8658034753) (lf 8658034753))) (node (node (lf 972878684649324680) (lf 1135009369000722472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 680003) (lf 882810542271004722) (lf 680003) (lf 680003)) (node (lf 1639371844329750628) (lf 1044946171204288524) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326251) (lf 120953527566396) (lf 3326251) (lf 3326251))) (node (node (lf 1319069) (lf 109963377180726) (lf 1319069) (lf 1319069)) (node (lf 14698504331) (lf 1098986069003329604) (lf 14698504331) (lf 14698504331)) (node (lf 136905641320629) (lf 972885281584218132) (lf 136905641320629) (lf 136905641320629)) (lf 3424599))) (node (node (node (lf 40133315338247) (lf 13422362659) (lf 40133315338247) (lf 40133315338247)) (node (lf 33538661834773) (lf 1098983321566609416) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 747672307753074696) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 891820483057057834) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 9297978754052024352796) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 1044916484390510612) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986798663) (lf 1044909887589253128) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 7748524324844804292664) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 98967723868206) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 882806688410271800) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 7231871355800711905300) (lf 16040911023) (lf 16040911023)) (node (lf 3506487) (lf 8117513256112264724548) (lf 3506487) (lf 3506487))) (node (node (lf 88859811120682653817520134) (lf 136351925076026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 118760812568650) (lf 16040714439) (lf 16040714439)) (node (lf 7986896983) (lf 8117513229723985657876) (lf 7986896983) (lf 7986896983)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 127558315868264) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872496543863466164280) (lf 828753594928267302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944059559947) (lf 9664004112) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443154581) (lf 115455096930316) (lf 16443154581) (lf 16443154581)) (node (lf 14832853149) (lf 8560090965708674318344) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 8560118010396182773810) (lf 1056887) (lf 1056887))) (node (node (lf 1237139) (lf 131951865233436) (lf 1237139) (lf 1237139)) (node (lf 11658630518499585720348) (lf 1004423674323501094) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 66527500509225) (lf 1044926379994693644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178773) (lf 1044936275868319800) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 8855256909476329340980) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 110514274869385) (lf 120952655151164) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986896979) (lf 7453286327881157722132) (lf 7986896979) (lf 7986896979)) (node (lf 3195205) (lf 9003056051943247773766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 7852302357) (lf 127550597431391) (lf 7852302357) (lf 7852302357)) (node (lf 141303956054201) (lf 882796793678037030) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706443) (lf 119856431841296) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 1004393986301149204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 118756383096840) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 8560181060790966075442) (lf 2056383) (lf 2056383))) (node (node (lf 12416458901) (lf 12080021544) (lf 12416458901) (lf 12416458901)) (node (lf 11806208975238779568160) (lf 122609640030250) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621465800) (lf 7248248844) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227943) (lf 1044946171204288572) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 113261777895476) (lf 1269903) (lf 1269903)) (node (lf 128107668906121) (lf 1004418178778546244) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 882786895388966932) (lf 2007157) (lf 2007157)) (node (lf 3195211) (lf 127557845221480) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 1597480) (lf 9597689991) (lf 9597689991)) (node (lf 133603213615283) (lf 1004410478170505224) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 1098953083653816328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 1098976173398310954) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422740499) (lf 9297942725255005323292) (lf 3422740499) (lf 3422740499)) (node (lf 12416639157) (lf 891794096455729172) (lf 12416639157) (lf 12416639157)) (node (lf 7852564549) (lf 9002902895471056437256) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 990893079265771576) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378251) (lf 1116998268757737512) (lf 1946378251) (lf 1946378251)) (node (lf 1728707) (lf 1004418177570586674) (lf 1728707) (lf 1728707)) (node (lf 7584211051) (lf 120960775323660) (lf 7584211051) (lf 7584211051)) (node (lf 3506479) (lf 134148204101692) (lf 3506479) (lf 3506479))) (node (node (lf 1581217) (lf 131953610063926) (lf 1581217) (lf 1581217)) (node (lf 1810635) (lf 118760544133190) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 9002893894868871446548) (lf 136905641205941) (lf 136905641205941)) (lf 3440987))) (node (node (node (lf 9740205138888510980100) (lf 13826023502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325524332597) (lf 81370235961356) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 8117315064743311228936) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 990899676335603754) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946329107) (lf 8855274910680699322396) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 81371108990996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 801722100888010764) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 9002902921859335503928) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 7084387489496965791790) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 118759604609080) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440955) (lf 990910678431400004) (lf 3440955) (lf 3440955))) (node (node (lf 100067236438150) (lf 109964048269376) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695945) (lf 122609103372362) (lf 1695945) (lf 1695945)) (node (lf 16712130791) (lf 1044953870738718740) (lf 16712130791) (lf 16712130791)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 117661569302606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 14967046252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 9002839861568947552294) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1206980094371930122) (lf 98965710602256) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796951) (lf 14967046156) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 7305739390291907379208) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 990889780730888242) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 9298239962830412316700) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1098983323579875366) (lf 532543) (lf 532543)) (node (lf 108807751456828358694338600) (lf 882803388063301644) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375389) (lf 909834881834975292) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 102266661453876) (lf 270359) (lf 270359)) (node (lf 128107668906183) (lf 14966161468) (lf 128107668906183) (lf 128107668906183)) (node (lf 7718199347) (lf 8560090972305744085012) (lf 7718199347) (lf 7718199347)) (node (lf 3342661) (lf 1044953874362597450) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 63225878470707) (lf 105012487356424) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003799) (lf 134148204101727) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 9002902911963730853926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600842263877932630150) (lf 810733698323644444) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 860285395295158292) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 1098953083654209544) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 9002956961756329164850) (lf 1958111) (lf 1958111))) (node (node (lf 14564139157) (lf 864791188308672552) (lf 14564139157) (lf 14564139157)) (node (lf 11806492703664705568800) (lf 127556167467050) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 945863679390810124) (lf 7449960491) (lf 7449960491)) (node (lf 3457321) (lf 1044950569250865212) (lf 3457321) (lf 3457321))) (node (node (lf 1564823) (lf 138550545711156) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 1004423676336767044) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679221) (lf 118757188403220) (lf 7852679221) (lf 7852679221)) (node (lf 3359055) (lf 9003056064037875679324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620331187) (lf 1004418174752014344) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16711885015) (lf 666607515668217864) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 118759604289578) (lf 16846315707) (lf 16846315707))) (node (node (lf 82814444134824463330082835) (lf 98966515908636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 945860935041040404) (lf 16711622839) (lf 16711622839)) (node (lf 16443547845) (lf 8560235080896750436360) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281792) (lf 7305793459875714990136) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6107389979) (lf 1135017065582231592) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1044940128856637490) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 1044956066809085964) (lf 7449731119) (lf 7449731119)) (node (lf 3277107) (lf 8117459212916736180292) (lf 3277107) (lf 3277107))) (node (node (lf 1482885) (lf 7379562422871689527354) (lf 1482885) (lf 1482885)) (node (lf 1695823) (lf 1044943978019749958) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 8560181044298291658772) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3277149))) (node (node (node (lf 13490004103) (lf 16107724912) (lf 13490004103) (lf 13490004103)) (node (lf 11363716799950966136882) (lf 14965620748) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 828737101985300488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 1044943972181000234) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931262867980292) (lf 105563585773596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004372998078618) (lf 1098959680724262932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 909808493555515404) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 972892980581646392) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 7379562416274619760686) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 101162318291000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 882786895388819476) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277117) (lf 8560280149878373056580) (lf 3277117) (lf 3277117))) (node (node (lf 1035927981531652230) (lf 113262583201856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174932113) (lf 122610043732050) (lf 16174932113) (lf 16174932113)) (node (lf 16577880247) (lf 990873289130475540) (lf 16577880247) (lf 16577880247)) (lf 3260781)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 1581231) (lf 119861129461846) (lf 1581231) (lf 1581231)) (node (lf 7852499027) (lf 1044956072647655516) (lf 7852499027) (lf 7852499027)) (node (lf 136905775325369) (lf 990883183661121574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154255887) (lf 7084387473004291375120) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 127550328922124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 8117396129536604045320) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 7453367409167124955186) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 927837185984806952) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 105015708942378) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 882806686598234124) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 1044942872669356092) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 105565196386356) (lf 778255) (lf 778255)) (node (lf 15638012101) (lf 134155384815676) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547)) (node (lf 3293511) (lf 118761349546066) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 92487031319406406334308386) (lf 1004384089891045384) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 801715503818178568) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1044953871946678310) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784716) (lf 900805692213231644) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 1004403881905946644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990851) (lf 8117450172732132589576) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 9003001997752602951730) (lf 8658067577) (lf 8658067577))) (node (node (lf 14564139145) (lf 1135007169977434152) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 860288695843356722) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 107759387836428) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 127557845188668) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 7379562420672666271798) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 107764958199876) (lf 14698537163) (lf 14698537163)) (node (lf 8121131061) (lf 1098959680723976212) (lf 8121131061) (lf 8121131061)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1044940126038065160) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 8117233999950018412552) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 111055640952874) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 7084369465202851627036) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 122610043224084) (lf 16711688377) (lf 16711688377)) (node (lf 7449944167) (lf 118756383490056) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 8117450199120411656248) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 16107044904) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 1099000916571226162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194287) (lf 1099005860212703244) (lf 16175194287) (lf 16175194287)) (node (lf 3424565) (lf 972888583340376132) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 9298023806540972556346) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 1098987168514957382) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 8560199058696801173524) (lf 2023543) (lf 2023543)) (lf 3195235))) (node (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 12818284556) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956382669815962) (lf 909801896485928968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 127557845188650) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 860288695038050342) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266164902) (lf 1044916484389896204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 9002956965054864048184) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 9298059828740921819182) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 107764957872188) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 990873288056324116) (lf 1974511) (lf 1974511)) (node (lf 3375425) (lf 9003056050843736145988) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999369) (lf 136352327729216) (lf 57728185999369) (lf 57728185999369)) (node (lf 131955221397648) (lf 115455969452114) (lf 131955221397648) (lf 131955221397648)) (node (lf 9150697582724241866934) (lf 1098959680724369428) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p29333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432619185f302260ac2714ce29084e108c6e34e299bca10bc7b24417869e105a6b5ce2b085e35aa6b4d0c91ad210bc71450c9884e108c6b34e3b822a38ea863c1c305fa05440c14f67884e3d9a862c42f084e3da238fc78b0e3d430e0ab864b0806118a860c1cd028142fe32982f486ab00e41aa50bd893a116a85dc4f30a5942e62ad8559098142de19181130559206e40e881aa16742cc625cc4b02fe060461d4c4b98be05ec62550b589e614a2859cc57188605f46584f7b9bf23dec2128fa4882f16ac20b50b182b6062a857c6cd0d0538ee24e85f906d6113a718cd6f1c76109471850ad95f230142128bc8a15736fc79d84251e45105e0748416a153121451450a787620f841bc4d0d9ada34340bd8e1ea14b12ec00e81f485ef0c8417b50a3834606b40a047478efa1d1a850c1ab037205020c7c1c7035a063a84fc0df083142760b282f8a137014c0fa509989361274209509789f613dc35d424183aa090284ac1c70281424e1a780df082d42462128f34a11f194c17b508d8a6a074c6d250138d9a404a19ec6cf0679422e1a78416a113138c023851700e61fbc37ac7d90de9421e0e68148a10b044c159508389e607c27fbc31f039e0cf23a4cff70e9113a604f8216853b13a42c8829d095a079c37687e685f30c8417c50818642194c17c507f82ba064283ec6bf0b7619da83dd06d20e941e62648516a0ef159c2b184c0a0eb074c040820ca0e70ec41f38378a0df41bc7b883811ea941c67e383b0a0df0e0c1bf8f86a0db3fb437c506b8d521a7c31d50698d8219da833c115089941960d181ad0285418e190859d0b420bd2830c1d3010e08323cac7d90f29417e0d181ad0291417626d803f03b5416e26c85d4a0b3160c2be86ba8e2b1df438a4cd599aa33942118cbe8cbf12dc25c865e938713f44e1505781e6060a82ac6cf0d0d08562aa831d013e0852829c28f02951d5e2658756a0a340dc36586baa09f021c1054753904a1d4a826c28b029700ec0ed4147828e06940a5504b81d2106a14fc31b053d4126016835300de1bc6378878ea08f00b41a950458696016405a8378a087017c10d81f2a08320dc3a44719905a1c6281fc1cf207b04540a4501f8bca407a81dc57720733fdc3db50378c9e19342605035863e0cf2818c15308c940a62aa8576a04f15540ef8216a03f0c6c0ef8555042e0674150501b8226073c1698148a033192c0ab82eea02b0c8432d90138ab21aea808c49b0642197435d500f8b5603a412c41958b3613042f785d88327064c0d181949b4b12b4818854a904f13ac02683628de3209c37844a98952406a3d6c04700e512a678284d91e0e40442548c9d1b4a1eb4778834509b63b741c184c31e0a14cc812463d8ca61aea31cc63d0d4218e26d2c02d20291eb63d683cd1db91eb626c8f07085e10a42118da51e023bdc06f900e8dc319b42a544a9a02a1364783902709520f3c77846db8f321e32254d01309b23c1c370858b1dee12a4253807f003e130c25a84b3203e40a43c686db0f5a0ef422e8418a01f12d4259842320311b86782901300fe130c26d8edd0682407c814878d0f221b6c37087dd0df6395c69181d30a6a00c404a84ad0172138c80783951dd140a61a0902906a540ce25690318fe620943ee502f8a66151a809d013096a00dc01284db1dba1364783842f1b4a108c06f8ef6a05b14d42a3502b838e0512809d01309b63b74814c0311a45404e8098e56a04f10a4780501389b63b74782853500aa3ba41be834309b23c1c2619012a04b0d4c2a590238f221fd640b87f4a02b136c76e473da02a1cf280fc37b203d40862fe811f0561407e80d801900260e0c64e901d818a01f280dc4d51e05406677b84670831405e3d69015904a1e32807c0190026135478184db1dba40541c1900ea02b3c1429a84db1dba0d0426c8f0720270d4c3c886e10fea152c808c66f1d99403e03e8c9ca01b0064009807ca01704b409081bea01317f408f844c8e271ff438946218f5a209437c46158c2a188435d50078752149c30dc61b0c5a1aea802c4f30552153602d81f48a9315342508548a00704bc09181bea00314cc2a54fff9b7e0a346ce4ffd8cb60bd27fdc00500063fea06cc0db01b206fa7f7c4470bfd1cae7f7872a8d17127c2b483ec8d131a2434f868a9f8b0a247e24ffb8b1a0902399c4d509b23dfa376c6ed0e651e7e3ec879e9fb73f6c39e4ff98d3a15dc41a8ff7906e1ffa7fac8250f593fce26c81da8f331b6c3cc4ff18f323fbe41287e89fdb209439e4feb803e04127f4c115037d3f9e29a85331cd13f9627183608fd7017c27e829303e91b7636e87ea8eaf19bc2a546e58dca1d5a3cdc6dd0f353f8e1a483549fc31ba43a24fdf8a963f763d68fdb904a1fca7ecc6c10aed1cb6413872c9faf161429547b381ba0412374c6e90f653f561a4839106a93f4e412872a9fa31d543a0c8170e813f3e06f81048e0f20143834fcd8232047401241178236045c0124fcb8222043c0124fc9813e03024e1c05f03e90cd618b8334927b0a042eec0dd04b1175e2ee84b30bad24de49b82c705720b1449e4937926e270c15d894e926f0af416489369f8f0ddc1f783789f8b03742d082589f87071c08981489f7b05740ad8fbc9f83069c0d781909f7f10a420e8efe99930df41c18cc89f7b037401284bf04b5) (ReplayFast.packedGroup 6 0x11428ccc5e30c19465e0ac818aa32b039c07181bea3270eb4297519185b205028c7c32102ba06fa8c6c15d05f143ee05790faa2eb04348ba518b8eda1e028b1d16306a546260ae908ea0af16842ec453182a6121482b452f8a5e12bc29851278aaa027c38b871b20821c1c4019126a30f0f2c1ea5185808a079a8c1c2ad0bee096a8bdc10d22f5460606e8254a2ff047c227517d822a113a8bdc497063217ac1189179853e1da63b4869ca2ef0d3c1a68478a2eb17ac14f511fa23e1eea8b9c10d0bd63f9286fd0df018145c638e8770a2df1db43a547198e32060a809c04509ca404a8b6c1151f8d45ae11782b0a267054c23143dd87be0f742719133077945a60ee8204a2cf02543808796a2cb1b9c3a251638a2e458636e878ea26f0c8489b515f806a407c012515d9e8636dc2178f1aa2b712c425e85d8a2b313442ec4185866a06148abc71d0f0d455626c85d8a2a715b41165151822a11428a7c0530049453626a852ca2971b94371514982b2056c01251478a1a01ac844514582ba420289ec4912279450e35086a90d0d45062a5913f8e021fea89ec19320a61a2289dc5f50d7544e62ab83dca26f195c17b91358b4a1aea86ed0dd07a944ce3748724a26300c404c512f8cb60be2896c0ed028944161859104a2571e9c1c251298d620872893d02909d207f4060512589ae3f8a7f4c49d1fd1448e4078780a24303fc07c8024a23f1f1c21d511da0821c0a88dc1b50281446605383dea22f197423f511586b217ac086843aa227044c158511181420f7c1c08576a21f0cd487a80be8e331c64391471f8e3e20ca886c1a7036a050a885c4f32213014c0f9510789e607ca882c6c30669440e2a983dca20301ac06050ff89fa0dda87ec153090e11963228464a1f70f0c04645798d62113a2b9c5790d2215ca87cc1c321ef1b2419a50f58e121e1a879c03703b543c60a3811305c143be268852ca1db200c2bb50eb86b20f7a404c789101143a636c878ca1cf00dc81250e5a03e01f2871c1530c8a100c23150e18aa615da7e4cfc90181437e3db8702a187155c10b50a789e6426a844c0c11f9215da842c64508c5413e0da8148a093005484550478e8e1c9a818c03b204b13540ed501f809e01440df50138dce1c927f2c1a110153f2638588089f8f0d9c227483f8142030241ec0e90b56096a41dc0110036041241cc34d214d20de1a09024906b0c8c842429d83a20a72416c381211120ae1a09048904b0b0c80f46e189961b8240ec4952185205e327901289d30c7427448138682411a402c53b209d1f6e24a90308fb30d0c7f2423d83aa08f219bc317066d08360e9820c8417074c10547d3838a3f221aec34306b90d8e1a1836285430c6c15041e783a2079a0f2c1d103c9085e18e821687770d141dd420983a60822122c1d50489090e0ea8242847f075411f4333862e0cca198c31706610cbe18b832e8f170d2c7e3435386820d4a1afc34306bd0d861a1836086cb0d0c1b24465892a11921eec49907b91c863c587208f131e2c3c447738f161dca3b4c78b0ed11d463c587508e771e2c39d470b8f161c2a0d0c7db03411f063ed87c08e3b1f6c38e47bd8fb61ef23bec7db0fa51c263ed8708801f1df4007477b8efa1dea380c77d0e011bde3be86f68eb31df43ac46e78fb21b9a37fc7d90dfd200e40288028f5320143d44737900a1cda3f1c81d0fc51d7e40e875e8f8f20743e347a7903a1e9a06bc82d01ad203e416882a8f9b20b43e6476d905a1db23aec82d0eb91f9641b87e48dd720dc37547cb906e1f2a3e1c8370f851ede41b87b68ed720dc3b54761906e1d823fec7fd10251f5e3fe87d68eef1ff43bb47b1902e1ec237dc8170df51ca641287288db3209436c469d907e1a72406c8390d39202e41e869c8fcf20ec34e47e5906a1a722ccc80f0b311f8e40585988fc320342cc44ad8fc612b23efc7e109591f763ef84ac8e531f7425647278fce12b2392c7e50959068639381a08e431ca40d0470d8e4a0682375c7210341035e38680d6801f1bac00746e78dce003a371c6e3001d1b7e36f800e8db31b6400750dd87c20f2a177c31905dd118e24a84628873125c21c443b892e10ea1efc49907bd0ee61a283b8877b0d141de43b7868a0eda85fc321217d0d561a48354867b0c7c19e5067893a419a847c321211d427e1a7909ea1b70b647fb50618a764182825c5ab2095406618c9018904f0d0c4134ffd86423ff2399c4db0e650876192821c87db127c1f64477893611da1e5c34d07950abe19182ae85670c8c15942b586460ad2209c34f08250bd619082f485e70c84179441b869e106a20ac34f08290dde1a5837688a31274228444f893a113a226c49d08990ab619182ac85630c8c158437986960de21bac34b06e90dc61a5837086e70d2c1b94419869e1062224c49d0891112e24e844a88ff126c23f447b893611ea23cc49b08f111f624d847ca19b0d2c86650d985ae432271dc4551c7542661a79098a0a713648295009893a4022810c3232041410e4e181f509e60ec2721c4fd20851c8e39181a09ad735ac7214735903a1cd23e4c7db0f911d8e40e8762a1af05740c550d583de07c4718c011095e076a6b4cd691c61434e02b80ad03e5434627d84f30c69433e029805f0761433602f84fd06f102b605880ad0049432e25d801d03e5)) (q (ReplayFast.packedGroup 6 0x46ee0068242a36f14d42a54c038c5617625ebc78910452ee63638336975712c425e85d2965b1bb43cb4af58db21c3a56bcaf516862bfc56b8bab084e2b2256bc42f08462b5a57acb3316862bfc5968af5084a300a599c32106462cca5aec27f23752d0e1908323050a4602599c5a1050e095a596c22f23a60a1c5e24afb897212cc2964a6d8a6a152c1829060949708ac295445f88be0ef251bc37d06a526261c087ac846f14d459b41f7a3b6262411b81f7153a46dc0148a5e83ef26248db82371496136c0fb802b005229b48268a7d03fe29f459691db0d5e1a9c35a90530d062a9c31a8a7f0cde181c4b241f7846e292c26d8351165a009c4c48a37005e28ec8f581db03ee414c521825f0a6a299c2c68a4705ca2bea596c237131246dc5964a4b949600b40148a849497292c0188a36965b2a840148a6095db138c28a423795da2d0c0fbcb2506420c944c4832303e22c8453a91eb163a07540fb8b2b0686476c59b84dd0d5e1a9c0d481b1167213141e983cd16661a1c0c88b2d030219cc29988f311ce08dc6d24b43931246dc0fb8b4316ba2ee45d0ca4b07022e825dcc98906f60c9419181f1095e07bc0088fe296c347345a9c7450dfe473a5a1c1d313120c9419181f109ba07bc02091eb03ee2d745a9856d07f22d0c5b082e5172a2e1453f84c50a6a0d0c040854717721fca5a1c6af0d4e06a40d88b4296a726248f586af0d4e06a40d88325063e08b405c83fb16c22f5c5a1cb4714f22d0c5ac83d30d0e06445a98c1f830219cc4824bd783a60c944c4832303e213740f7804103ee0b945ca8b8514fe131429a8343010247a437c8bb98db208ec3944b61864227825aed1db17722a744c491eb23b62d5c6168b93239a1d1437f83d3239e060460f4aeda3b626240fb8351236e2bb45eb8a5f06fe47c440991eb0f1a2cdc5ab8c2d17262a747f691cc95db26248db81f706460c9418f84c914a20d4c3cb870103de07c402084af16ba15b411680b916c247a451b920315d92d8626483530f2e1c0453a8a411642026c901817b163e41345584b5d93120c9419181ef008213240fb91b714a20d4c3c887f516ba290459c8b212406152458f866f23ee2cea5aec32513120c8c0f884dd03ee46dc52884c906a61e3c36e85110a2a43548f5878d1fda2bb40ff8b5d14c228dc8e68a4695db2624192832303e212bc8f583530f1a3fb4902920715da413459f8b61239a2dd2576caed1586473455b520794da413453e520583a62624192832303de01048f583530f2e1c041a092050196003c0408a7d23ee10bc553520594f22d0c0bd91cea4071e5c37b81ff00e548062cf908aa3ff0b9459251fd8b3e13028fdc79f0e4947ce29d904720c12d7615b81b70352181c8f98b5ca3cb07fc01691e4a3cf00b48f351f98e7a0d4a528c37d070629428f8d1f11772133461651f786460c9414690d4a3eb06dc0d491f3851e05028f8d1b7036e06a419183250992131c5e290d520a60a340a051ef81aa1b628f6c46708252c4658882e0a3930c8c18f91c8a3d70c84191832503de006c12e84b903e1474e1908323178a474c5a351e9810202528f3c35323cb1e5c8f1c6f700e5478629a8728a3b7476c4c451df8a760eea8eec499014e06820fbc323064a13f402f81f6a3b70c8c1929082a3b3455c0c151d789c60d728eac05506ed2c5e043853b07792c4e041809886ab135c1d083549603167c2e94aff86420c8c57ec0e90b56097257dc001000608347e88242955b1ffc2bb4a738ea21a724c4d1d5155a29cc4c486af06421a9c0d481b116262c040c58afb02f647648eb8aff051a09fc58b868315fa19bc17288f2a3b32c0458989890d5e0c84353831f11d20b9457e8287162e1a0c33788fca3af2c044c486af06421a9c8ec82bf11760b9417f8afd23ae231a8eccb0113121abc19086a70646237417282ff15fa239c8ebc2870d0547564c486af06421a9c191831f051e0a2c1428b1715fe2bf45808b130d062bec33782e5137a251c15f89dea3a7168412b499b85fa266a8e8d13f0131473e0408098a39b0b9446dc53520e9234e46988d105fe236a8e5c38109c6011c1b1507986fa138c83c51c1887a424a8dfc4d7074b0e941aa4b0389221a1a4c4d1bf06420c8c8dd8afd160647044c48b0105ca2bea8e4d1c705c10e9e1d384d306a947162c2822ca37f47240db81a91606414c26c81db006e0504588c1b7035246fa581d05d1606471458b8b11085e2ab28e4d1c506460c7c4da82e115fe0b04161892696232c5c191831f0076076c26a8b11238e26d4170860715fd471e35386b52387470c31a51c58d4e0c8c35a831f23762bf48e08b1704d609945568aff209a0b8426a91c3826e18ca8e0d1bb15fa06dc0d48323063e414c26c8aad03b6098c01b8aff05c246fe3158142a37b00dc7f951bb86420c8c12b8255096646e600a81daa36f0c8c19291b580a607ba8d9c3190c8e1f928d8c1a7035e062a8d7d1af133a0bfc4ca51af86060c244eb510f8d92071488751ad91aa26b41828994a26b16a489a5139814e44e28d5c115028505660b4865d08f502a605480ab004901e60ad815900f201d401250f5a1ea0cda8d4c1510c8e0bba8d3c5fb056946962f5810d0541468e08b802504920ac28d0c5530ae9467e284895ea33b05fc0c08cfaa1c3142c870519b823e) (ReplayFast.packedGroup 6 0x490e26d803f248548ee14681daa2c306e40d581429fab136c01f8fd482ef127424f8176a29f0a8c1704c0f851a46f2584c2a304b2006c9044af184be41721c5c501147e138c272923b24b21374586914f181e0e2c5848af12496109c8b0524ba0ba127424d84150036492616781f48717127424f838b06e14906146905ca477138c8a78c0f01da13949238b0ca29f138c272914f23c310bc2129259245645828e1c7910fea1512578c501147e06e40d58af12259458624e849f161643345e6514f8a0228fa578c501147e2bc4597c0ed21412bc6578923d09c60e645e68135165e49825f7c4d9050e43ca597c4e309ca10942138c0f237e4962578caf103721acc15884e309ca1374850839921362c22578c501154b03b451f4a8395b2489c55d4a7b86fa2eca51fca3f000a29c48298aab245e2a441e98423151129de0e984c523c128fe35686a50d0e001451f8a9b154a19cc5414a3f947e001401d86ad03660be453b8a8313d20b9453d8ab581ba0a1412d8a658966076a51fc00514e11f7e0c08098800b00145748af10fbe2cbc55a84c507a22b340188a3f14ca0d4a597cae915e21f7c0028ab515c62fbc29a84c5006228fc92488368fbf2bc400283cf0fbd299629a8081006229923efc3cd0fbe2cd4594922f083a2cba60bd16106a51f7e1e68ae9245e453c3ef905317911f7e57483cd245e453c8e18535098a0d040188c170fbe162491d841d180948ee26c828f2476176a8e1cae909ca138c82992588fbf00c41a0853503a61f7c6d286fb0912473a60bc1d300762ba424d849f249a30ac26c828f2476176c2c484bd0fbe0f2c37d801f182d453e8a78429249d453e29a81d3098a2ebc6078bb7068e19b42c58da4987313648264af195e2001260bd1cf02da0412578caf1245e300460b83d1184e414c20f8c38982f2bc45e1922f1802414c2118c3897df0f345664a3f947e0df45684bdd8f2e1c048f44b5b89b60e9258ac5330106299624d8b14800f0e0c4094005a4964944532922f07a6001c829800517ca108c5f94005a49649445328533010648bc1e98007000a2ba4262849b23862c563cb87910e021fd404c854b02da0292003cae9098a2ea46078baf068a414c5e4858b000d294e172921a800f2e0c0038b2881fb139402281fd03c9001e337908c800b009c0188029000a2ea407e8a52800b00c45328533000e001457484c5245e0f4c6078baf20a62f242c58da50cde2e0a07ec4db069248bc35b86ad037a1a940d986b30936490482981db050a1a0c2d6808d0a82124c26080fd229e13fa532d26514ca00c482e8bc294cb2f745328b1517de4994041834524ce1e343cb87010076305c06380dd0db207545ad5267a4ca48bc01d905303b6417426191c31785305e082816d01312f7609a8c16962b127424f8047008a2f748668b14a4cb0a3c931c6ad0d4a126c3418101092547961c191e4a3871a9435991c306a6498c1bd90bca4c72ecc60e842317ed49469258ad524a20f4c566803115d213241be835315e2020c3c887f50936498c0b684930cc24002931cacd00622ba4264837d24bf0d4c3cb870101314946925925f24a1103636c840d0e51497e9258ad515a22ba40d581b3093613240188a3f06a62bc492f86610316124a92fc7910fea13248004a3f893a127c1bd838306e6015451f525187a62b32925d24b24a22b8c57c925f08522b32930c49d093e13942718aaf219a2b4292fcaf915be497c20f8ad8a4bf127424d9099082a12cc929c01524854946925925307aa49449178c1d083e2fda92ec0bb017a3f921ccc49d093e0e62607c49d093e13942718177960e43345d2409382ee02f46078092a4b712e41b84b0d893a127c58690cd17a1496624e849f163643345f0525781ba096a929d24b24a5495606283fea4a70f5460592518d4a1acc1ce90bd026e18d2927c42317f5493624e849f09ca138c587cb0f219a2f52925d05324562b8c56c841d159a2b7c923d1bf248d49263398ac6a48b0b9483052378b420374144825a986b1824611c81b0fcd303e91b807097fb013427583608e1b1f1c3864ae995d20f4c9228bfd181e30d420f8c22a48b48bc0dc849d0356126c20a9099002a12cc7f183a1073a050a607c4d7181e0e949229247a14218ac1ce90bca48b135c01e9243873a3f8a920c49d093e01541c78372a47f168412d40a58cc2124a051c0a3014a1b6291ec49d0936489a91dc6ad0d4a1a1a91cc5a10bb52ef60d581b303212ba65de923915d248bc5fe842320a630d21ccc399244948e62178425186a48ac5fe52378df61bca91ac6c90aa60714919d0ed066d48c63648330a1db43b43c25123a24619da917c49d093648a2916c42f084a2aac548922b8b3e4262914c0df0829489e1a7904aa44b01541b952238cba05a417c50ff80be43fa910c6d10c7518f6366863ca43f458428a521d8c6214b222fc08308bd486e1218fd111b5164e2c9859705dd48662788374a42f12e40fa521587ae482a909c0830129484609e812b037d483e0e3818aa417020c905520d89c60e040238360a41714cc1dd5209854607d2903c6530d0548162729184a407138c1c08516a3ef0a8c12c51f18d521a848eec5d10d05466e2fe919a9fbf020c2998fdf077505960b282f2a0af0a2482b51dba20a1bac3bf4185838606128e9d1dd1015))) (q (q (ReplayFast.packedGroup 6 0x4c6698c842f084a336298cccc5084e32ea8a8d15108b5061617e8184a62f252c46082fd12894c5626284cd1ee14c4e7e58148a6233dcc7d984231f3d342e02380451a1503a62d580e8a28314d4040914101294c3e17e885ea61b1aac3518686a1db1b2487690f8a617115481e418582a20612984c141028e045422d460f8d8e183c19b5307a32a105294ac5090aed1ade35c86b72529379e6f384231b914c1636483369397178c4e553038d9215d26a2c37f1a894c062e68634a5ff173431b52fd86960d241d852fba5f60bfc18588eca5f727a417e8912a3bb19140a9848708c545c635586a30d0647742e49076a033406417f830b11e1406648c82fd13d914c6180901922e214c213cc75f04f122a644288a885df03cc13e429f835a06d40468fca83370a7c0cd82eea5f312041ea460f97ae183a97bc76d23514bd641e919a913f01340f348878d561a8c5814885910a221c182889e91fb0c0418188fc9303028404f8980910b0bfc1858884a5e72f5c8cc516d88aa45b2074c0e908314bc6652837f1dc94b460809094a537091c96882f6a5171794160928a9133013494d488391320c24185888291332234183889886df0dbc03052ef860623aa976cee91e060df476e52eb8602275a4edc8f713b20c14500409b9036026a4d0c2ff11d523e627a837891b323644d089db060223e2974c6c713f94a2e363928a815702ac03052e7861a281a972cf3f1e360e0c65752e389ea0dc22b5c4af0ad54b861338e90940b281447c830513b51d7676a8d9d04d63a2213ac2750eba1e0296fc5c9215d23ce17d8307061223ca719c4e51c6541ce83984f5076115ae258856a939717944e552dd860e0c2448c4999860e0bec47848d9a5ba236417e8998a5bb0c1c17d88eea5b70c1c18489169f173e2c1bf8f76a5b3004400980b6a5af01641ba52d588aa45f2964cfcb25920092969c247211e4b460d682b0a59f49ec30752cd8f921e1a965c4ed0a5531c60ef8c70a59303ec0a052bb859e4aea963c4b9097a15aa3b8c77105dd1c7e244871ea58b1aac3518682a58746cc3238305105219da960c7cd1019159627685288ac315942b052bf8d7e16e430652bd89260f5204dc2c101354aee12591128c27192c0ab84628c1f184c347860ea573057c20c52b782be063295ac2ff0c8e16e433b529f889e4a7c22452b3a11611fa958ca150b7e26b21efc0a7021a0f7a957c64502a61c7e33b871f03054ab62e089b487bf0d642f583dea55738d471652a989b613647c052a7803e006c05b52a5848e4082951c11f0569447e08684388ed30c6c2f5876923490f7e88f83dea543100c21c529f823210626e9cdc71ba60df46f7506f88fa11dc0b1908a999341bc664529d8ce619bc786529b89d60d9294cc16902c2106294bc11f05653e366738f7d06fe3e3294ad19508314a4e318852ea3bb1aac35191dca5233c3c65183831dc54a3e16f852ea51b017c0f9472b8e561452945c33317ae1842664ccdd199232f2667cccf19d20df466252898b823ee2943cdcb24c237f2942c7310f3e209a3d4c7a9103d4a0e7f68804a5030e041c18f58a4ff181c7d9527da32a106a04dc5e50c21025e04d8001012d1bc601686f0a4330e6c02a92188de301c437888129847308c308527b9036200293cc0e104b149de0e4818aa43f487c1a952758196412a939c01b04b947ce1a291f2906f133441b527181021f7a927c0e5249d18f6190863c974313348004a5194a22e828c8c1cf2321438e24290e2a04f0c7481352538516494a902c1fd240946a618291a8a20b070c882480583a6201286dc6cf21b5001e2648006a4df020429a820aa4db0364082517f8bfa45fa935c4ed09de1aea141c5a10506176214fc5e5053d49a602e8372a4cf13d41ba526580b206fa930c429085e37d292cc2d103e138d61c1837f1c69494e829904d09aa4722927c1b30362493689a825aa497261404f88b2a4930bec17e88d684f308c413c51118aa602843c387850e121ef44019111018115862b084c0a47702842a983dea42f1b2c319509b839640d284cc2dd0289412e2c6824098030a0c12c4be580a62cbe062803700f92c561698144961714040758a3e94a7136491d41bd893a126c84c8415096600547f140eba496294c07580ed093a126c0de8b15085e42b45858b1a962b127424d8b07175e2c2e20a9099002a006c25c84b32492076a0dec1b9093a1acc24d81bd160e2ebc1a7904b082a4264158801b242d06f607681b9093a1acc24d842f215a2c6c1a7904b2132428415884b9213503ae529924b01da05dc0de81b903661acc9158baf16161324215837d17f62c54597803700a62fbc07582b1214a00941e7808c962b48ac2158bfb17ee1364019849b093e0a3460181db097a004c60083cb245a2f9458a835294a7492c07681ab0366109421380cd160e2f245d984d914a62cbc146862b1806076c25c85a1170600440f98b4b04ce2a240c58223136a05ec45b850b11b1300e26c828d1805294e5f791bd17062d2c12f859716522a245298bc2a497492c259909909ae0f4c927524b87a603b4925924d248e493e92792519856109c5fd524f885a1084602524da496127424d92530829492e925922b181610b460e524b981610845fb51e18d06124a586c01f079505de2808a3f161a47840bb4b0d961a) (ReplayFast.packedGroup 6 0x12e42ed419b8606066a4b5c4690825212677f8848919316e4499459581d2466a102c50b040916462dc89c48657133426484cf1f750ca625d84b50a510c568bf928d252d08fe2f982b0847b45240c5421395ae2d1c4648a3503ee0c8418a8323063e25bc5b28295150a25ac5bf8bbf164a26e413091cd06520cac10982110e861b9411e823f01a6033c2ca85911fc925be56b8b4724a62b24065896f04be0a345e2858d15ae2d1c4b58bbf164a486c542496fa4a62b2456b8b47064206a40d8896b16fe062c5428267123b05ec46848c9923a23245ae8b46919324745bf925315920c840d481b1064a25ac4648a84923b247456b8b4712d747fc5bf491d96ca0c841918325063e25ac4b782bf12392fee017817b01312f5638087fb0ead23260c5817b11910a061908323050209525dbc62721dd2d5601a926d030e402a59acdf11ee610947cf4b0f82260c8c35d8835056a0b3c178924e87bf155c1ef4ae38b9a455a0f3c4e5052a07ec28b87e91fa61d4c0f3800b0481297689f91ce837b297451f81bd176e3adc212925118552a6e0e980810db129760de8bb717f6439c52e802d17aa2c3c26a8341166a2a6c61381d301021334409878d0db22d540a58ae297f706f45db8eb718560a3c9158ae3084a2fea928d22b17f506f601f81bd15d2491e1cf9356981700fc9ab41bd8a0228fc5528c0b073a491c0de92509d6f10bc2118eb715c5459e8b38812961f127424f8045008e2c3a5eac37b093a127c1c1837f15d24f045ea4eb7a45e2fea5aac0cd01962d5491e8bfa8edf1dbc6cd84231b211dbe21784251d6d066e15e82310c8e16ec0cd875b04ed066e3b0876b033509e611891a901e609e43b753c389062072899c48522651f163e687c4a78313c41b853a38b3e419a0b3c16727454efe08a93bd838e050a9ddcb8f170210ac56253b9850e0bda9dac169222e105c9da53b782d24ed632e82f6a7670b7c7fb53b190661e2419a53af97fe10945e053ad8912431a9d5c4f123a93f1e2f884531f8d4ea65eb860aa74f13442e953a585be08b29d1c16300494e8616e8146a2af1b2c16e86368667455c199511782d2445a32cc6550cb213029cfc03d1fc530262148c08a73b00c49c9901706a54e6e21e8bcaa7331b442f88632a72f12542478a0ca72b10f42095393893212549c943b78932125429983b6a3af126424b91d6a727020c1dc539181be00929c7c04706bd02167f68085041a055436c538d89221a22843c46b083210542fa917c80eb01d4843538b8a660ef28f2c04523c94e2622b9362a273029c89c5387a1e612bc8845385806e014c03e5383864617cc35d538180be4e0228fc51f0a321302738c5f10c69399e7338e71070231ea6a1cd391a860df46a8538189fa0dd29bfc5f9089d4ac689a8256a55b4ac42dc92aca6fb169c2d186baa6f717d435d85a708a14de627981f48a6308c429853778b3a166c35d52f3838a1b1c9798336a20313642ed46758c8a120c33a50c3838a44025b8c0a721852db65b88b6d037d4dd62ab81df09d143d60e290f4a6e73bdc78384231db94dc616e852ea6df0b5c41a45258a4a488287ad0f501814db628e8523206d4dae3658680a6d3142c362809f20521d248135367872a14829b2c6990aed4d8e2f8844e8823104423f53618aaa027c8a3535f89a63f8a9aec5bf0b7226b29adc37125c64d6627c86ba92cb16fc4b25339a35e4ce2978d06503193bbe9788eeea6af136c7f15355883a10a47d3535381fe03e419280ad037e056c8904965936a17044b249318a1224c2967c509259e4a52894d12905694d460d7821ca69f01641b9534d8aaa4a529a5c1c506694ce64fa82fb13c915d62aa85750e92085a94ac6c5252944e62ab91392672085a7d2c48308063e92539c499063a155c5398216a693044c0a053479e323cdc1c18caca68b3ddc2108f68a1d71edc87553438972149a9a0d32d1efd20262a988088a43015403e451b8a36148481b533f839e0cf299ec5cd0d114cee28f8519206d4ce63de874e96172c2c574533785fe22ea998c34b26614cd645e8951060a250248bc2ff122d276e97d89daa66725744b1848711814c9650989ef061623fa97ec50d0ae501e60e6810100f2062a974c6c525d14b7e32692dea233155c88c52bb8bee4aea94bc5fd252d4a3627e928c881b0d1c20640938052024a838d2fd20e141ce97e907293934c944e482c3059626fa4e4c9c9057e27ca933c3e724cd4cc627a84c097bb2f741a9532f840a1cd43c1436786ce45fa239c08b08e605aa69bc4271a6d4cb67d384251bf94c6e98d82bf0596274293bc10124ed4cae47f82fd13c113de27b81f0a653238c17e89baa64f05ec5b05325929225541608938a647091c85f5277a0ca49da276c4ed09aa14aa723c5330a6a3952633cc8303f6319a61ecc4d03f630f2639ce4719ce07ec6394e4783fe07e4723456589aa1592990c535005220da98fcc9321ef383c0fe8ed09013202487b531d98820e0c68f531b93fe0b0c4e05303929624ec1608960988f311c1be8c4c9f1f0e0c1bf8f8e9013202498151df810e477a63fc081010631fa6d1c429083a3362428cfcb218121266cf8dad0846368a423c851108e0b044244effa63610bc2128efea6373b942138edaa63312340b54c8d8b1616346464c5da632316462e842318c9)) (q (ReplayFast.packedGroup 6 0xeee25a801703b6097c1a4804b1eea012c1a48f1b069e3d942c5834d1ebe0ca425a8f73214a4ff42998757084e1fdc6e387fd209a170c76e8ddd0c0e2102025c34d00960eec7cc905310990eee025940281ab03540b8c2e504863f44830404b86920d3c02584cf099a3ecc8298b348097012c4cd853319f6020c018832900c60d4c41b878d0f2e1e447fa87010fea0eec04a8099205e1b040e080a101821c1c3c2910510ca2754427908910f9012e67d808300620d2c7c48f9306a6501c3c6879707b61c0404a8099038202e47fa8c1518220d3c7cf834b1f1233ec041832900c6007400b807d075a3ebc27180c11e823a04381817103a614ec58b86eb00961032a03ccfb00620d4c3c68ff523be3a0280bd01724154ff67b9866f1e35429626784cb1ee5352e0ae82f299f70d3c8528d4b278a414c2128cfaa50735542178cfaa14b0d2469c4f279e4e0df479f4f9386f612d425d834b1f120df47eb8fae9bbb12d41a484bb0c02181c2968f70997b01f41944c81844a432a4cdc37b06520314194801d002e01f2479c99b11e531262b683d707fd21361a6834f1f2610946ee4841875a3dc219fc3ad0a550ca619484b5069212ec1a5833f1fae332219fccbd27d60ca425a84bb067e42944208fd71892213471f81f926ad312642681ff03fa4ff47094841865221349418c6d19ba07ec9fe8c9c867f0ca44268cbd067e21049418cdd099207ec63690cb041e312466f8c81006247e49375283865212d425d8fd690834fac1678c9c867f0ca465e93eb005a2134420833f06960d3ca03928326ae4ff477b8ee91a463c1472b84e30102001c3c68eff14ed4ff625a904d051a4ff2941c349069a07fc0fc8e7f1f2e3ebc71f93151026432c3c6820f250532f69f58329003a0d2425d8cbd109a502476e81ff03f23dc4715940703e9502642684b5069212ec16782dd214a14b471581fd1ee1501e25a84bb0a5614b411190cb160550162668812a8070d241a6834f1ebe108c7c953ff899a151c8118812a5ff1aa434f863687eb1b2c97f432986960d241d8858510ee0d2c1a483b10a0216149ff83f5044e088443788650652432c4278853014e1b2481487ff2082409c581885aa7ff0d2c1a483b10b0a4ffc36493e72803275443253ff90864ffc193884306960d241d885850a020ca4116884f27be21bc91a82b7058a0afc0a3885710b60a1486c53ff86960d241d8850127d221944298555013e213c2bb87ff2082409c80d885a913f13ac44f53fd86920d3c9fdce291eea37cc2128fa0a7f31aa434153f786920d3424883d4a7eb1b14844c0a10aa6142c84453f3855607d29f8c219037d0cf60e782d306794fbe42d919b10e54fb60d19034a7d712d400b81daa7d3087c43253e790fa1b1443b53e583960cf297ec3b107fd3f2697e806b1f914f8e07985c10e3d101e085840708714f861a5834f022a11542254477869a0d3c328848d08ed4f7e2b4834b069a02d41f653dd9f4610946fa53db9e120e0c64f4f9d9f3a3dbc2118faca7b3455c43953d786920d3c7ce8f6f084a37b28bbc15f22ed4f561c08f568d1702d434553d3848e08fa9e8c5a70825463e0e3918e93370c2c46948f391a623cc4cd52b7838e4ada84cc11508ae42629e7c6bb08e22fd23d4c7a907094d966d48ee1084a3bea8fec5cf0c7128164a1819b12ad27ae04583ca86d70d2c1b591fd26c9245e365863a91df281448b88ef061627aa48bc2fd122d046608c9364a79b167c20c53cb8d621a8c31d53c98b8a172c260527fa4fe3eba4efc30d13bd4f1e36792069be337c42178fb2a78b352c2118d54a767136414785daa72313e42f88378a6df129c12153658be211329abd35726ca3ec41468f02a6cb10bc6f7535785163c0a97ac03306a54a8e2c68242a4a300c4927c4c909ca487a8ffc94b058224ea8ddc2e523760832250c0310102025437c87011fda1e5c10584a106a5455e08a85f108ae11324c5c2c3131544ee089854c83cf163413281e6a21f17f49514b5396a6236a877c1cf2691437e146828720413bfe02383470f321b6420591ca9d6f011c2718347005213140e980810a6a1f74392879b0dce101c8e54c2b89aa413260cc61708b5304e1f09380980f27541164bf5a6fa10625e2c4b90966149a5c5c5850a5d2db61f0837496a3135c2ed496584be2592598cf49085e3c72581c5f326dd2bfe12390d895b70bf487c4a938a963f6c83049d58da64eca49fd2f5204123a63678b0291a7234c47988fd11d1233e4678b3120ba084a467c8cf16a224fc5a18ada927f24fc60388cf16a22bfc2108bf4927f2cc41e98212919f07dc0db86af03761a9c0d481b106461ad418f8b8b119e0a3c1458c1916da18dc14a8c130d0619bc4ea89c5059624fa467cadb171606a40d88a93031605ec5e28c19171607dc35786a706460c9460986830cde231c47381df119d2f160d481b7051a05123efc0830fbd2cc66098bc518322cc45998b5096632a4c0188b31178a30646158b8b02f6414c56d4c2b96c22e2a613c71301ed2f16549842317ea2e2c3378aff16a2133459891b71fb647325dfc4d504be076a5bfc2311d112d9624e913a96bb44d412e4b47843207ca223c44706f12c9601a939095931b143c187851036200c9b28610950b06a40db8142946b028488749b98142437c91d496f895e) (ReplayFast.packedGroup 6 0x8ac01084b506920d2c1a787d30c5618c46678847108a331c0ed828b084e316a423c4b50692005c1a78cbb03b60a2c2138c58908b08ac1a7837d0846335a3e9c22b002e007405c807d097619d425a83490696325464b837d1fae3282115c84f04560084031832908b221ac0358842845708ac03183290042116400e8023097607d425a8349069621b4295885d0fa6077c11088548fa74aac71a83811c4d1c7e64b837d1941149633a834b097f0dfc1c18eea804700842f9801d002e0b5c581887700460ca42928c8100f9008e010845910d61c7c0108b032196157c2f982d721b2077433a84bf00460d241a787d304b6211442447d38cea0d241a7828710911c7e0108b0305ae436408987d3069619d40118349002e04d4423810527a60a24777871f0cea0d24211918b1d89211e01082d7026a1c7c0988b032196157c2f990d9022607741a583230cea12fc011801d0692005c9688fbd04b62114777842316d24fc2422c021097e12d43138b0b0c7a176a3e9d3e921951c7e33a834906960d3c7738edb06fe326a33ac7d3004219d41bd871f1606432c9ef822107fd20862f5911e8fa7008411190cb16061c7e386884f057e216a386d401004119d6435804b80421164025460d8d964c020d2c1a5206911de3e9911d09d10eee1c18e7682af0c5c0a991da813717cc159402181360fec01093f702ad0d362df82c725e5055e0108477013621f47c9930f1086211443a8ddd069a054c0e0849502ae216c88f810d0e19055e421802110fa0cf44328157056e0b3c42b85bf25e5055e010833d10ca055c43e84bf004612d41a48017069e17640828857058e21220abc02102ae4c8c42f434da7c221ca04dc86b069a21f41fe93e710ee14246f2887d06960d3c113804b10ca116c740919b1002026c42d434d869a4fdc010434d908a007400b834d08b632f21a6c02110fa12fc25a834b069a0d3c8cd811508a21a8435886a90c1a4f9c1ff83ed077602740d781a70d060bdc2d785d920ae0a0c86d814110ca018c0e1867510b20b0487a88428ceb21f430782c110b518361a5834f022a114435485df23360fc4010822910ca42bc2d7860d10421c24437886b10860284861884e8c1b21f443286c70c1a0b2c42343bb82ae217a010c87f004221f42dc86bf0e3e126425f84b50ba6055c1a5834d069e217c7c9930f222e21d433a8f9110524d2c1ec8f9a8043055c1a6834f0042120c7c44021804221f42dc86bf0e3e12640ab834d069e217c7c9930f222e21d43228677105e20a440d934b257e155c42983bb27d10086333804b0042216c0ab887110ca0c241858c1090e30d3c1a6815710be445c43a887d261e3e4c35f871f09320d2c19381cf27d2214c2ab934b101620643e492bf223e0adc439903527c21a848a8402186960d3c8cd887d0b721c7c1eb84bf096a174c0ab801d00420d3442f887308b6445c08988751f4a100c2498c0502ba071c8c783fb016e062c9f481010612215a38fc15710fa0d341a7886f10be3e4c987887f07e20fbc88b86bf10ee21ac43a8de50a1212543228ff888cb1b3490344639e3a108c79a43bb8596213a0abc1570e3e21120abccfb077645dc43a848302ad0eee240848f02af33ec43e85b91f0621c432384bf096a0eec2e9834906964c3c43a885b092a055c0cd88571f2a118c2328c3510ee0fc4437909b07b23d6c21281011bb5426e35f864706321f9c3f2881b10524afc95a82b7213530d62dc86bf186a4f844354f95a61e1afc32383190f961df4414880b256a3794432822910ed3e0e4388cfb10fa21cc987887510b6447c3e293c290e30d2c1a7919b10e221f467d86bf0c8e12fc25a83bb0ba60c641a685b910e64c3c43a93c308061df47ca8f8310160f646f2886f07e221da67dc3bb10fd1c7e1dd887f09121c7a474c49923a51c7e25f84b50776174c43e83050b720d241a790ab02a2191c43e86bf060a16e433b88310e3a03b438f90c7038221941138842877711dc9e282e30046007401083f107fa0fe447493e910ca02dc18f83bb009605ac22d81cf1fd123a61fc886b07fa210c43e834906960d341a781c507aa33ec17e804b08b6466c42d928b0a1e213a1ddc49106960d3c47493e50d5245441dd53c590ee21d49f3831910fa0d2c1a784950c964c3c6f287e510161ffc3be93d7278a216c8cd8873080644cc9fb8844a78b12549f38de510fa4c3c40587c90fca1ffc88f88731bca4fbc1fd93c4a7df4f841ff511f8806447a9ebcde507de4f1694a886a9fe33fc49014ccb87f2454265fccbf19960df4671485990b2142442e534b869a0d3c3f291b30c8a3e2261ad30f1f2637942848c34a137219436a909aa61f0d2c1a785e30bca4fba438c497092a21c26eec0a1013e37728ecc2f305ea068c34f9034a3a7155c8e9518ba61e211206ac59701a942960e3818b211306b40a24fd1838e435a7cfc6c321e93e4e18b831d27d2214a7c4c875222e217a740c6c90aed37962a985551bbb21bc9ef885299f712444224c11908a215c42f81c70202435a59ac6cb0b9a1a0a4cdd1d92695213632286c30ced21068c591a8881b06cc35d43bb865204cc1a4834f07764f5c210842b1ec90f6e9e28d3887770d241a78dc71bca10746f6404b869e0d240258f65069a3d7c25a801703b6097c1dd82871e363a8c2cb80d51cd9)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c398889f052a05dc5a54a4f896614a20d9c49d09362a0a075c0eb149e40c455240eb81d606e40d5814103662ef493181bc949f03ac85041b383662ba40758a4f20a643ba527c0eb037206ac0a446ad859640620d9c1ab037203ac2808aa5028105de143917081d7448435680eb157e28fc574912100e606ac0d9828d24822c2c0c58a89170605dc52740eb957e28fc075842514ae48ac2178a6a81d72ef40de83cf157e28fc574912100e606ac0d9842501d60a349158b0b1522062c5c4817783fa05ec45b40eb957e2ba40bb8a3f00660d04075922d085e07445f990d3000e020c8744abf957e0a3489086ac958f0ea429746ad835606cc0c58bbd037a1ab4352849b23c12afe26a9121177a06f435686a5035606cc24d81db002200540c582f9157e18a48f04abf957e441c11190b4957f06ac0d9818b177a06f435686a5093647840dc86b3247e0ad417082290a522aee25c85d894930d041a18ba480e701cc55f8a49245648f45af4a4980e6097c5638b4f149241745a54a4994924484039842515752b1e35681b305f22afc12f905d14924484856825f09b23b5a55fc49b093a29248908ac7244e2afa563c073168a09cc55d4abf957e09cc2138b88957f097c524912120ba2b342118ad8949345dc12f8a4916fa2d8c1398abf206228fa524d17700e62d042d0825f0d6606e45248b0b03ba0acc5638256949306e40d58a4921de0512563c6ad03660be2524d17700e62d0435681b305f248da039d17700e609a41338ac71492414c55f4ac795f2462c5524a49947e18a48618a3f037206ac6158c0f028501ce8bb825f037206ac56380ed04d62d8c5cf922b181e2e245248597005645245748b0b0286303c524804503fa0e2c9158b89068e18ac85e837b172e01cc3778a771645452691584d901da1acc31481db002245248b083a922a145866079160a3472ef41e981bca31730ac5be4ac7a2ee2d8c5638c2b147d45de8c5905322ee098c1308ac6a2ef097c8bb84d503b600548c586ad03660be491f9053168a09b455d518b84be45dc8c5827104de40c4563518ba2ee097c8188af904da2e7a8bbcb0b147e09b41388b9f147e098c136825f03ba0adc5a291718d6606e415986ad0366168417c8256a2bf00d40825153a19e07d28a4c49d093e13c41bc512389e614aa890cc2b1549447e284850d11890b361668904a23b161424f83ad24a92ef63568bbd0d4a12043435111a3ca001a5decbbd09360ca488884831225444624d8329121943be0dc81ab0c4e42f41d78140a1a7127424d80c7019a105460250cb8c4e430e1d490bc977b12045de50b9957e28fc3188ade82ef011402381769343162c2c68baf247a2d2a342c4190b3e19343424845895e0dd2166c9a111e90696166884525360ac434f81a4a1371b4c0d2823ea12f173c2e384c09fe3472c0ff8ff0a0ef403c88b5057829a18fc17b4fdda36e3f7458b50519526050a81bc05d24c93f36291851d0981216e163885a9f97071c851818a9f7b077484b84f316153e9605980249f3707a489448658c8e21927cac1c7035a062a7c9d1fb06c13e2627984f100c200927c1c6510d053cd64fb897913820f7c4fc493f927e4e0494b4eeb8d621a8c31a45278982205c2934ee7a50a227a19fc4f3067d3b5e8dc923e9d0313d49ac47c58f8a208200bc017279139de00b9170964b005c5924659802e19620b3c01702cd08f600b823c9c6b005c8a44de5802e4db26eec017267533ee00b93528a37005c28d451f802e147a66cc017262501e600b807890a3005c428429f802e0a7a66bc0172591158600b85608153005c0544cc7802e468a65ec0172241325e00b9076991b005c8af4c81802e434a61ac0172171304600b9050832b005c0ca4b7f802e40da08bc017022d2a4e00b8fca9497005c7e64025802e0092260c01709811d263a4902894570e5c295496b8a162b22415c4cd105510360d8840c91e70c9c479444789f2111a47ec5a712d5104616990ee80eb044403a416382c61042140c0dd050102b600b80ac90ff121c9574769892e1da243ec1d323e521de17d88fc90eb18a42ec4873a6d226d2438c2fb05722dfa437c113056921b629d8a9290d700c48e7486582a24f8a42fc50b0aed217608a938890b707140254859814243d242bc1c526092156165850b0095214e0da821c9013071440447c58f8a207236ac6d52069213e16c9034908f158c10e467b85be0b642eb46798cf61a3433c48458d521a849f682f6908710f487f47d38aa6012a386c6170c461aea33ac4a52385149650988ff090e283225dc42b084a3be225ac6b10d4618ca242c5ef09fd00e601c807c87ef1b0c891833086b307f46b4434f802e195c32d851e86973234648859719b10d260168836865312142448a2a84570c144d1422583860704453404b8d9248ca011cc6b1c360dfc70c40218042329c1c08f1e80430dfc1be8cb2802f012c435822510de008c42b84bb096a012c00b867500420d241a5834f22ae0b7443983591dae292c0628525192d08961f98017809621ac11293df002e1c343648675108621bc0e2911126090896386832722a6005a011c25f27d500761c08ed6802f21dc00b884f0046210c1fb822510b6214c0ef88530cea00841a7886f16e21d343b191a527b1005e025886b002e007405c807d0652) (ReplayFast.packedGroup 6 0x2304363818495072a0c9bf84c0a2c70c840d5498b926e262a462c8c511720b0445e4e0380ba04541bc472b89ca1cac9024ad983fa380a415c047105524b625784b90ba5206640c860a92572a4c01280d902890ae64948949057224e2491c6d10c661ad456c491b925a248c48d83df125528fe6548e71147d2b66368863327322b628b0cf4f1e4210bc6de4e239c4632d40fe8f4a88eb044c19185fd23362a0c0d980e708e92b663548a3e88eb06b422884750831262e56c89b50596262a8a5c0611c6945262fb82b0a26f17dc8895135836a069c5ae83af028944b62fb82b4a24311140d9511d8a82130288dc1a9036e050232dc65b0cae3f3285dd0bb234d43be4a2864712c543a63628610a1cb1afc51746378d621a8c31b4f57864206cc0df8f5695d31aa45744eed9dc6328c1bf8eec95d315042fb46d38da62ba2869ca6b2115432e09e81370319416e524905aa18f00141bb50c3803e02da856c05b03dd351622a93be988f42b462383831a8942f61679112a1733ef40fa50ad9a6634f41c08c44a1430aac0d9507b885610bc742505988562c2a81bcb0b085e3dea7abc65709812d965b285f9098138ae7ba8edd1d463dc40f38e2a9ea70e0c1c08f531eb6107c7ab4017802e3baa7f8c6071fe140ae6fd8dcd0706318a80fccff18760e0c67a4d4d884a10bc6a6501594d6402e30a908a99f333d4681842319f1401e803842b085a3b92803cedf085e3c32801c4291b4d375e217842d1edd318656a837498b7316c6e58c6106fe375a62dd00307060df462d500398b20e046e04dd59baa37241bf8c5e8bef17ec2fb84c08a7f14fc0d94f8d9be23dca30cc6190c4a06ca792c6a512793b5e30f862f036530166968c051a513a060d381b516960502733cc931d8a0dfc7634d219882347c1bf8d209c373b3479f86071e8537ae79e842b1b6d33367c68c7da502330c1be8ccc8777399c6f583bb18f937ae1be837f190530460928131035500860108c111e292cd698e8d2683cf181c26381e68c1b2cd4354860c9bcf0d0c1a28f248a371b3428d86829b8b13ec9f94cfb8d961a0a654c6a90d3e18d2646c24d004930762728e1a98233ca41c18ca8980b0e0c6214bf7949213025fac4c9243d2fce09c812703552f8600a8b9e97a304a409d81aa979b38d40d54bc9a0f647a21e4c3c901192f0e549902a977b02340124bb384be096237ec7770df92ebe525844a9753022c0448816974b16346d24b9f8d4a09625cbc835160613bc2964b898afa4b2a5c1c53f07952df623a840c96d74cbc19b447d8cb211f25b4c65102d52d8e0b383c701192d7e0b0802496bb069c88d4b558646044c0d54b4fa44603a25a5c0fb020602b25a2c2cf25a1069612381a4968302b410e4b2987c2433202dc05b00ae06aa591c3d31e412c6e85b9297082d2c3e135927496172c2c5878deb08523712587c41d083e373a585cde71bf12c1e0508553228d2be60e590d695d317c4229863a95c70e541d5844e8b37174c56f859b0b3a1aca56fd3430ba52b6649b8923136a0b044934005800a40da56ac0051d01149e00285268e1b00143864ad1800a4ac2566c005279d2afe0028bf4955f00148c7461b800a186a555c00524212a960028b5c952f00145874a91800a2d52544c005260d2a0e002937a94f700149264a71800a33ea535c00526f929260029376947f00149ad49a7800a43924d2c00527052686002926c902f001480546bb800a49aa359c00520b118f6002863c8d4b001489a4615800a465224fc0051919127600291368937001480f438b800a205a199c005182109060028614837f001480a41bd800a401a0dcc0052005036600280d88367001435d41ab800a06fa075c1c305fa0ccc86340cd800a4df493e4095800a40dc1ba4073801a000c04a4005835601cc24f849d01d600141bd9225019a1a943598a3f15d20df485e813f0c6a48ac2128bcc835700141bd80eb093e161492a4073800a0dec0668351093e1274075922517a229ec88e8ae8800b0334075807303560eb40d98bf7084a001454b41b3835648bc0de8ade835701cc1d580ea80e701cc0d9849d08b606ac0dc912d152e00141cc80ea836703ac12081b302662b7a120c13f01d506ce06680eb027e06cc066922b084a2fda0dec0cd245606ce2178c1c80e701cc0d982dd135106ce06680eb0d4a1acc0de8637026a06cc21280cd08462be20d9c0eb0d661a940de8637026a18d424f849d244a03341a080730372126c1c5923d082a104c15880c7003e162425e90a70796090457c90b915a206cc5578ad503aa0a540268a71209600c44d04241893e12740759225019a0d040398033085e2f845be8b5f16362fcc0ea8295009a2aac12089a18106452a1c5c0cd180a10bc56c41bd8c02033491581bd15d22c2c1c584c9147e00cc2128b6b03f6458a0ded22b00e6127424d862717ee06f44d28403134d0e662c29192837b2ef40de81b903561acc24d8ae305ba124c0808144819b468c07580c5176603ac1d58399174a29240668bc913422ef40de849f07fe4e141e7856d160e2ea45e181d109d6132c29987290fe640ba52bc4b9096614aa0bbc4eb0e5103368d18a8923462ecc8d181772196001401780cc82ef020459440cda456468c5d780cd01d60e645d290cb1616013409f8b6915d207ec0e881dd068e)) (q (ReplayFast.packedGroup 6 0x38125facc411a3e00b468284e517e94f7e3528a4905212fd66938bf51a3d4f6e7888e1703fa329277ecee308463bf29ebc26904e6361a84eced119263b14707802d249d19d61a9867517e940667898e5d27ae3b92646c487145131b684e8c8d05e9093684e82f5049a0be401281ad035e01824d2d3db18da16141118229062a4a344d28cd3a03233244e48955028e03ec95d908b12a64aec0a38fc30b0a07641429053186a44dc88984b715d24eac1e783c519a614940ff8fa8a03331b4111928d0b0a15b49769018934b1b449e5906b134a47ca9edcc6d0b0a0ec49ecc223251949467818c9d07063b72636c58518da18e4829814698db08a4928858507f231b40a383f127b242dc9988cc9050a25529ecc229260549462c2856d24a14f5e77f8ca4a79f13a40fc80c0a787328c70a81fd1e1d4eae5bf90aea74744ec0a44f339e863c6c2118f3292ab4f0c4a48929058e255266dc1471f864f3a669ccd319b6107c67050199dba32747828eff1cad23ee80c88faa6634e049d54579822a2d942bc86b127464cc29e9ce0307611b560e786d48bdb1aa42f689bea79f04044c553c98d4640d29e2c95512720af615e8928a09f069c82753c3a44e27cc164899c879300941e484c0a77f2df40d553aba52e0dc493484f905650176157805d055931b69df93ab18d94d2e2b4934aa77f07ec0fc8cdca75707fc0fc8e3ea4a332747818edd070632747098f031a463b740fe9250a69702d410e512fa25e1302687d34b187b30f40ff81f91a1d4e267088ee0a70717dc157537d805a01ba9bdc4c9099a3c3a9bbc02d006631529b6cc9303fa383a9afcda926b73b842178f10a6b3086c27b454da63a15329a9ce5918ee07f4700534b9a4e31040fe8d04a687038412e533b873e4ce601e935e87eb0fd436585cd27f115364e1854d26c5112687f90091386112422584fb0a994cbe2f89220862b0c540f7928d03e204749bf526589e214aa503c0e104b505660ac900f276d27b6180830d13d925de932897691df4924477932f0a1623ea4eed305066e4ba45164997932e0bfc4db48fb91f627741828a06a66b4cd44fa830d11e937ae6f58f1aa66f1c2441f49f193e6142c4f8519fa33e258299ac309060e24128d7c9d9060628024d6d1af267226b2997d24911de142c80c4f1988423c62991cc9704394c76229917ea62727044fd89f90f8a276267acdc91a7605fc67a48fba03223ea6e4c18102f63722987c16708fd4a0635a86a70c6549363588ae8a0b3096c9638a7a81c303849404f678ab613fa502c939140a2552585cf67161610b482c51638be618ca4a7c6b50d4e18d24a6c94f12992e0e33e865117060f525becb7d249926ae07280e122c6095a498c9b5126224a428589aa9263143c49852b58d9618d2943d287261e4ad25e4c037204a43cc26c86388a7f4b1c524453d8a7a14fa541c4670829280e29a8bc88393072486b45798af22a0a4a7c50f129e280a4a6c94f12994c3e943926108563eda6a7cd4f02f637b2983d08b27f54c062f98cc68bf717ec88452f1896e12c429552e7a12e18da968cae5085e30c2964cf711bde10bc7d852bf8cde450288fc6a90d3e18ca527c4b9149d3e8620e8fa09f0b0bfc4a249d78616275a7b7c1a9031524567d48f6f06fa3e12461d11f122a143c461494f8a1a14244a752b59efe10b47bb51959e8636dc2168f3ca1cb20147f08b1690cb0c0c43241578386055a13cc5c104f129c60e38a709fdf13e47f74ab580762ad2127c657049d426e36290e4980316846004b4582262d1216ac2d52135111e2d4919487370e6c9d5405d80ba111a0b1c65502c53ef60ee8fbca56313ec0d95173892e45ca4cdc1c113350dae1b59362a2cf00b48b348e9863a23a20abc49502ad3bfe29a93fe895712ac77f408583a6021213cc30504f1438636290e0a10f039c84352af838e4bc2955cd7d085e3a0a6e3cf6f1eea10b46e35285a50a4a2e94583090616235a85dd0bb0a594a6e97388faa0b3108482c8f6ca517267c18688f6a50b244c5008307136d16ae2d5929910794a0607281aa849f093c17a4be197c2076a93ec8bf12ae0c2c4a452758da218d246fc8fb0586237a936c0fb0289492693a926c91db23b4924899f06022762924d249060e265a476c8f7249223b293ad33506160bf44a3526d918e4cdc45e526b9276258c4978961033625124efc309060e244a2ddc6bf0b76182a4c9c92f12c60c34460422b8456264a43bc87713bd4996166830b223b0bf44f249bf986a44724bbc94912ee077c4df50379bba42ba539c0a714e53dee2f186109ecf3dec81b8f671615498e46a899d061626b292aca4b087a0182926c615157d2386470830b137d486642e811508ae48640a4523da7b63b7a5b2cb65036548ce3668686a45f3d5c12e522d80b607ca539c64714e548ae1ab9118a44f0b1416589b4a44b489465981f91c4148960ff81fb18d5487e21784271e3148463638330a40f040c07d8024a3f715642ad90971dd547ce0ee81f11f7b07dc7de51e1a4d247828f2cad5218d478694691a706e1476e78f8dbb085e3d328e9cf1f2387329c0fe8e189c2338440fe8c94a37306b40468116a347105c9fd519585e2039412e518f85f205845cf82f4a317029c5394c178992305c2885177a022124a8b8c247217906164a58961128a) (ReplayFast.packedGroup 6 0x111c7de447381ce11ca4a3c975128e077c4de46b58d521ac435a8b6492cb26ac12c4925a696270c34548e9883e3d9231ecb4f15f9173e4e889852496409a1a5c1e906950e2e12391710d520bd21a5c11314e24252199cd1f0a8d06160f88fbd0ca606120dfc4af096e12e492b9136830b07740fb81f103de42b47de801900362da200bc1850b0a06fc9f1863d0b0a06144d28459037e005c2e5861708ae1c341c583330ca219f41a584848ab3249445b82fd124d06fe2bf81be86970fc45fa41bf8b0a06144d284590452173c0df834b0ab223a44c88a3f12ca33345bc866f04de24ca51fc585134a0614368894f08b22f824c8c18516060d2c2c281bf0b9e08a44d2845911d24894639896516f219bc1378991057e268a4b2c6d1129e2592474c953135a48922acc1850da206fc2ac863da0a6446a2e7c585030a173c00b84650c7a185c4d245cf8afe0c840df8585030a1b4458185cf1952463a2e7c1850da20c840df8558849b4d048628de90846372a0dfc22915d206fc1fe93e70b0a06143068b03134a088c22b845912a60fc44b1895b128a24ec44790ef1e6a256449088c102a217ac08681c50d8623a20dfc1850b0a269419091fb0da2173c0818b0308b218349f383f1037e32a451f824c837f1b441f886171f8a40440df81650926461a2e7c1850b0a269422c860d08ae47ec9f390a30b9e32a417c45cf8da20fc430b85cf202206fc7ab8493090a2fd61b98019230d2f864b2802096f3333c7c78f5b07023dfa574c58527ce08a40c2834b0ada31cc3068d0f18ce48945748ca927d2276a574ce2d051e0a1c040902d0fe61fe47f686ff239a2fec6b181fb1b2d25560fd81ff18dd1a16509848911fd0d2e36a8585030a1b442b689a508ae11644aa90530262253c65493e315d2254c00e9291189628fc8f28685030e4a741a54ae9830a1614368895520a6253c4d284590ada2ba400e896587e228fa4aac585030a15fc4d2911b12aa18349f185cb03b61c3400983f1170525562c28185134a116436a86d10ada2c0c22b857f223625547e58685189525566c38417109213641438be08d0b254c924922309264ccc91e4185830a08a49f389551316336c94b868492ab25540c29053271a06149f38955029612c44d2812501fe071c4b281911f82056c0af8e35166b43740304965830a25540c3856d0b0a05b48298b35030a4f9c2c28955029612bc82989a5024a03fc07c81c70ada0fe4497901912ca00745bc8094966b343c9c493c327b62ba4018854914ba4f82464c965119226d24aacfcb03091c7e67c8d4d1a6e3502342c3f908b5110e07c80ff030e02b4608434b87ae2cd400e929107c215243f987f91fea1e549058c991de6001c76c41858b0a25545fa834b04520fc438f83d5134a1b3434391430d121abc328864f0ca62e0c41a89eb003e02244628c1121661a140c28443030237241c193dc830b2314602818502fe407a38fc6cd0cc215b459a9291247a15243fc86ff0d0e312c3448b830302414c03f8bfb01324ddc6cf434b97ea26941bd871f0695237e8298f82918b237c462434b8b0a25541148bf5134a0dec22d834b108b4c6c9814443a44a4c0a0c2cd0f03090d2e4d2801d088610f459a92910ada19842a487f90f2a31d4625801d07e226941bd857f0c7a30641a5867d109220ec422814a98eb084c5b9800714890d2e2b68661252215243f98fed003a26941bd81d918ea19f45bf84dd10922ad41a58e53239a3a2a1a5c34126f64f8484691cd06960e0c7474c75a15e47d460c4c4ba63e31d25fac6d517ea0fe44d2871f13912fd65fa83f912a52fd62c289551a1e4e2401886610ada4f0c9bd83530f221fd42a448e58912230246fc8df05960afc4724ae99a1e4f0c8dc938892ab08a44aa8bf515d20dec4d2871f26052ba62c2822912aa2fd4625856d18e64894633853515d238b626684c5198207e47164c4b8b0a0dec61e8c4707e24cc49814bf58b0a2554114856d17ea4a446258c752492488c95e83cf247a060433988c698974e249a9931f099a14d4574d02d0fe63fb483a82e313b525562c282290ada42742bf83f912a627244aa8c73216e20d40ec8285048e2ba49128c67059a0f3c67a8eff189542762c282290ada0fe4992909c97eb343c59a8bf49cbf14d42998e5e98331b3485781b30886306284ed31f213909c68a5819084c7098c13882651b11098e6df82631d354fb6019802d18ad025600281ab012a02bc01253eb952601829f4c2f905ea0a14851460f8b7e183a2c8d24911f60b2c16185909f13059417981af1f114f9e0808fcaa7cb2a4c84a512f9d02087224ec49d225d1c7e94b845a897f0ddc863801902d5007600e84bf0e3d486e065921aa0334ab480c4acd887e2b328a5cfc122953f6e7ed902c8ab7422c42445599492440200bc5590ab6005a9f1cca9215d30762718c1c9e174a7478986711e154f6e9ed93c30cde4c7a6c3d3c327124c7c6879353099a020481687f30ff23fb437f91cd17f6361a2f6c5ef0bd92bd657a80f698eb3b447628c93070642721b7cce903f631d208ec11d06dd498e5238a670cde29821b7c0b306dd401e99a9262a007401c6cf90031b592fd65fa8d26803b3b8400e8c94a7c339641c18c76a3734d4c811c4cd006238168168d1fa0460d4a682c1b52371319e63381ff03f2))) (q (q (ReplayFast.packedGroup 6 0x39529e8c26f04c23aaa94dcc5b188e00bc94d45958b2a40829e1c53f1805391630a8e449e3310ac78c53bf9d963b542118ec4a6db488c9e38492a1434284344535589ae4e7a771cedf0976369a717cefb1dc1321e0a0911b1616043c72241e79d523e047be8e2f03ce3b8a635cc6b196e324c0f38c86a6a7189c2974efb9e22108c77d5351a52e2c0c22d4e45a0164b1c869495592aa338c0fc8e44957712bc55d534198b609b4010506f8ca241ba98cc3fd2421428685f93188d6b086c85044518d6a114298fc3fd017200845cd882aa60709ac7a6530185a620d43509034a5df0cac9778f7f09963df2977c4c5098e3e02975d2ef1b9923d697588f49ffb3ff4127416182c2418c2ea52ef84e63e02814c1472062052c2579028a4ab48949b641578042055a904d209141d2e6e4a992551421055e4f78a0912f623fc5068157142525de0fb832112ee2e6a971c4291e99387e7a28cb103fa387a95ec05f09fa0fec1f9837493d70ff41fd83f307aa4bc44f552b1a1fe08749a592e295b32b6463c52af9a7a33fc2178d5e9057008441543df87be254a94ec02114060b8c1155299877600846668a0325320b8c17284cd098a096c753482b9e963c7c659882b1e51280e6238c5b005e280a94dcccd16f2132c94c4a038776311c5018ccca5333334623914107754a463378ccca503493485e4157814e055a8fbc967133e26cc8fb88d6a4ef253418388c2a42325844a5895f2422495e2848ac887bf24844ad893b07be2562127c24f098127c64a689f0913b495444e8a2ca4ab143c2858a0e9237246c494523d9e7e32bc0fe8e1c9f1f3e3c49e520991fe25ec4f791f78aaa43b244ec50d142122567918e9304d636ba448c89d112a077c44851f59a0e34b25cdcb9b085e2b0a720ccdf1c8207f47d74c3b806230ea4d5c1c71355404632289fa973f40445cf4e099aca09ac70451eb84d209cc6b14d07988607f4683435998ba0d641264f5186820d0c7a851e588423b6a50bc4970932285a472c8e512c5394e03b9050998f11642eb4b5f8d42394a0f6c1ed198d197e179816516bd13de0f884f70cbe4ac28f0d065241d355e6dc8d571e91312e0d984ff0cb130666258c18a373069c0da8b4b028946be16189baa35b06bc17c518f875a051a03cc07924ed110e1928442a30f0b4498049a58b0a26928b9c01124a93e4e1a18f928b3713442cd514b863645ca1b5c45306d544860c0890c991b153c2a8872890a73234488424b849617dc1598c9710a54476424824d03f635a2862cd05030205fc67850c398ba07fc126506d8102473c836820aa15f38d40c84d059b3a3b3c0be8d1c8bbb03742ee4a079f7e3b922eec5dd140e095220dcd050561095e227841a81cb096412b80e52101427603b823ca12301ec03b802499ab3f2c1d590a48d6b1a8435a4c05980a33523aecca5192a108c64d426384c61d7283bce1b13694116056822ca0534f4c0a448a9853e0522452c03b13412216070825485fb22a444288a505fa2232469c8d31369409e82290cd0439173e2e78a2c9eb7270c3458f5a9eef3ddc170501f86464a041704f279e4e3c6a80cc01523ee12e490449f5885a27d2220c441087e4efa808c32104a93e9602a839524cd322e1be8c8a9f47443c8f04fa19e463cac1bf8cb69f3b41dc12b4f8f84aa16a417c4f8980b202da7c2d3eb00493a560be81811b7527b674a8f431be6099c75e48f193da246418188f0991b323451849ab93564aba74acf8504e609ac74a4f859b2609a46db4e9788264fea6abc26b1d2d271641d89a1218604124deca6b1aad0826172820891cf26f44e282fd11cd26760b48492932b14fc2ec48d5932a267417e88d49177424478e42fb85f622ea7bbc5f710dd3db68499229097211f27b4c45905c13d9621584291ffd285611585a7161527d62148dae93cb36fc2158f2293af23d4975899c881b169c11542a787d20ec2152c2a5054e0bc420681aa920b46b44eb92ef1209275e186830113c90b3616689f513ae0b8c18282cc91e70d5c91d48d3a5ba4a6a43bca15061a240a115c22b11a623cc43b4f5ba51a07bc27b805707d93d5e07588c0845723cc11588d29de707bc84190ce835b0bcc0d68f889db302bc7d248eb85f623aa0b0d0bf210205846004e538d4613fa437c86f05c138b68a88cc8923f15542a9891e9b4706240a1416382c609520c4c189030e06aa6c3d10f132240226abd09f08d2448463a4d4d85fe0fda69bc9e713fe0bf44884bbd9eda3d8c75580d51ce90da61b483e907c22ef25becb7d1e79281e2d4918c85e306ac1788a06822f045c15a4d1f8ca24f4267cc17b1aad336e9a5822c999f2d041164c7594d6424a625d355189531be4748f9c98973da420f8f7e93eb44744fa4c199f6e3ddc2118fa288c7118c7a44c059b4632ec20f8cc497eb249411648e997ea10a44744bf59f423dd24cbc99717c346bc18482fb13d12df67a184291e352da68ab900905c1265e4cb899e96cb258c7c2894a8b4f488c07482f505e6169c94c4b31966236e23e2c8a1113622bc3e288ac969f142c814490d9226120c4864ae9849e0bcc64b935092eb47ac4ba4a3f8ca62b424e8d28d03e242b427b84fb035a06bc5be8450935706440ad8cbc927b24f412c810f028526464c880e8934b0ea49494991a44620f24bac1f1215a) (ReplayFast.packedGroup 6 0x5400d807c8ebb013c05b407980f238cc7c346f3855607c234ac41f268d168e6028f53183111162868a3287f74a347d14271996e3c8c1c18f4c8393155496740c3818646746a740c39b6e34ac0be8f3c81531b2c9628a3f19f5025e0bd8d3e80f3138c2758e3e80db111427c85a30bfd008e01190530151008e03c80a9004604d44674023804602a407f8101204a008c054810100f207dc191831f2392471c4c58a4516e607f403c81f7148a0114011816d017229f4014806d0de61bec04b40a980f206c4907802280f303140e48023015201e406181cda062051a061c1c901520734061802304e206ac0a18da302be4cec4f540a981860ff40e483fb0a5e008c3188fcb01fe03e499d8125182202a40af89ea8bf7293c8ac42718046048c7ca41c9818a1d741389053039109c61388023039203fc08081cd018617ec7e1903d0c72089c4c5937314ca424a2fdc02301fe03e40e68123015206ac0af904d0966427c63742718046072407f810107f603e409b83f3018609c40928aaf127e115c05483fd044e262c4158ee11e2210a478442718046072407f80f9024a02a41f9810107f6116c0618aaf13a2008c07f81cd04e2008c0808221156a436486a40a9815206220e4c023039a17ec34a845707f6008c0e681c904423f2c0c9920f23620b5c317862b02be2a241f9849107a60f7c27b83588d2b008c0e685fb07f60734984802307fa1a5416c819310a2124436b8023241e057c0e690d7168a088427b899d07f60ff4011882b08b6483c0ad91b1039a075c11e91730499214601183d3032520ae44e86b79202254a34ac2270046064c24883fb08b6483c0e6919723620ff417086d70442008c1f9815d02be07341fe9059221e4af423a919b258e1ada2fdcf950285176e087926c836f1a543054075855a17ec8894023818a073403a81b7004605249298a8480eb031403a41698c72245c2ed40758eba05a40118075039a20ac0a38103029240f4827905319b20a7c5b183cf151231ba415c1690046413c0e688a5028d05a60b4875d87f6302a316d007211e0ae22adcad506ed110647780f3126106b688791a706f105a606283fb035a0ff49b882d905ba008c0e681d7051a09fc14581692356050c00f8165053e45742208a8327f511063448440835b07340d680c3114914fe47a830711d506b601181cd0286044c886822705c246ac1fd83fd035a295c314900b27f506b601181cd028604448d583fb07fa419408782270226088485682e11f1e0fcc1b982f3017206b43128a530a7e004c0139101170619843439299079e254c15c882b1c46397c41b91c285734cac4eb41ada23e33ec115915c82d30a2c828402387f6008a055c2951269008e06180c5015607340b4802306464d2486c803b050a2682083d2490041008e0b484571816088411380c507e602ac1fe81070076414c15c850114ae4bc49e090832062135484984c101f60a140d683df00464c7c9044023844e088406280b90046276c330933d079e156c79a82bf2651008e7d080231cce07e46568423194d156e7768e470eb90ae60839053007603b40b484571816088411380c507e6030c05581cd07fa253c65489a119f60a1417a83df057223fc5078a130d8212244f789e102ae03aa15cc3f313b6008495e83710972424c91293be82af27bc15f89c6820f05a422b8c0b0442089c06283f3018602ac0e683fd01724304851911b020e044493490ad0572075c428829f16c60f3c99e81570c4e18b4643415782ae156c4bb8c3d224225522add24924fa0b8c50142b9844202ac85181cd223642b41f98457218249a4087822707fa156c15c850114ae189c4b282f311da348215cc2b9187a489448d90072102235416288f492370ff405c8c5b253a00bc33086cb253614fc94c42b992364d0415c455b8156428c0e6911b215a115c8609269021e0ff405c83df12ee295c313855a9a43098c8fb4977803a4e24687937726f60d4c3cb870123d2025c6b9817b1ca105a660583f3018602ac0e6845b12ee4cc42ca8b55233605a4239846b07a925de11380c50156073498483fd18160fcc0618977051e21141fe852f0172348444e8ee11a4e3c447878ed11cb200c419592be9a43116c2978953003a240421e8e2e92ef14bc41d898b12ee227401d8b73134125de22d852f12a60074480843d06ea3b8455d8efa8157302c09f80c3044202ac16f82dd0c560b5c317863108ae04ac09b81cd01720fcc1ef90d513a234840d586af04261a0c94e89769a4307341fe8d2106b127461b98e3106e102ae055899d8442089c1468a531806136455d8011097a16840f98f76920322748cf48ef918622fc481850b120102ae605822701560ff42978137056e030c555832104263bbc98c92d0888323bc94340ab981604dc15b8227015609fc2d583fd0a5e11041268931113a49dc4a944418a5e476c44e921112a502ae0d7813f039a0884113845b07e6302c0d8812b026e0adc1fe8e45059e075c77793d30dae267421e8441258e1adc0b389d1015526761fe852f049a23bc4ce8b0aa7a70ff429780b90cc242fc98c824d087a4a6c98fd32b13dd4c6644e93169ddf0ff429791db113a4c644a94e4587fa14bc170910f251a466c98f85a711d934860d881af1c891d767778d211dda132c2a587f90dfe1d7401491412426)) (q (ReplayFast.packedGroup 6 0x15d44098673086103460aa864906320e0402384a3010e138c24c84ab01a2102c2c786ef0eea1fa48e587a10e8e201428b840503420ba48c5832d06261afc3608510880b1d3c5b842e9863212642c942358702011c251808709c6074c1a186e7001e1b643a287ef0f421bbc830880523960c6432485e70a2a1c0c3ad851723162dc43a8823505ca0ba42888605080a1662174c343010e074c02386e70e8a418417282e9100a2dc43a7874d001e1e848e585e70c92462c36c86ef0f6a1de41c0853b0d821b2420484050b6e1f8a204c77d0c920c6402384990626102421a8593834207040374409a2660ef211ac343010e074c02386e70e8a20142518b710e961db43a7877d001e1e848e585e720c219248c587b50fde0e0427185970a2215c411a81510b2625ba11ac343010e074c02386e70fde128c90181ff0e8a418411a834303a6021c02386d9001e1e848e584330e1e1ed42c4853b01ee102479c90931b7910268e584090779165e1a1808703a6011c3738745100a2dc43a7877d0e9a003c3d091cb0bce4184324918b0db21bbc1c0860500de0d0c04381d3008e1b9c3e385e70e8a418432486d90df2003c3da893d0b2e10e40cb80bf239e25be8998b16927b179c32484050fc508d611a85b704ed145e0fe89888a2b0e04271849920821f945b881fd0a2e1b1428a45a5891e064a1a7c321034606bc0ae88a485ef008c9d2418d838e483c8cb909120c902be7e8834f015e063409180ff01f2057455780ad0b4a462417b86572766447a30ed02f010647422d2c2d705be04cc08081c7004624f47e285a50c661b44116434f831a048c55780ff01f202b416f832100461874116834f0d650636080818d04a305742ee82f2831b03fc07c80af02ba071c5818fc316aa02b4885906b231902de605801681673dac7c084271b9902be0c680b7269606341f8815d0642008c0578c1115f208b2057c18d016602bc65e8fd0816f063422c80b702ba071c7ad90d916aa094476c80ff21ad063622c815d0642071c01183ff0da23f4409a813701f2040407f8c1112de005c6409145031925be1e9907e831b25bc86840b782ba0c840e38023079a0f3c865818d026a03e407f8c11015a3b6404480b707fe015c00b4e0d812e3732152c6a50549366e0b384189a3714d4819902c8bef47c42fb4c918b0a2ca626a912295db0024020820b041e07ca379c6a90d423ef4379489f913e183251bc5cd1202183244fc5cd206d06d60d381b502891cb627981f3002213548129259216919561c89380837b13c406f91c1087a1054259865527820f9c0de4039874200e2168c38115d908fe168823e857b346c74d8e9719220af405c8b2921ce3b0401b905d21e63b0c75584c30062399c39644a186a61d043c842bd96523a5c64890e71d8200dc6cd8e91057a07ec82e8e0d1d564e1c029820f203a393c1bd84a0857b2ca474b8c9121ce3b0401b905d21e63aac2618031113e407415e80550f1e28dc758489f9652417475580311d2e324476190f309863a6c1bd872d9dde0d4a15ec6dd0e5a2ca482e8eab21ce3b0401b8d9b1d22407402980551c1a3ac41be889f057a41e274bce4f00523a6c7618eed1d5613343a08791000e0d4c76084d50b0a3cd2594ce9716523aac1ce8ebc9d2f3ddc594cb291d62346c74b8c9100523b0c266837f10261e4477d8e9a9d6b13549324b299d2e32446cd8e911652383475a8f6f1d8244447bbcc0b1d553dbe0ec8eb51ea713c47eb4eb59d2e32446cd8e91165238341c483931d5644447604b299d2e324468d8ec31b36017c4e184fd20420de41eb90ff06f62ca41c48eb51d56405ca024f3586f60dfc29584f11d613bbe77d87909d2f366c14881351d7939161fc8c0a9b3739146488e971b363bbc760905d1d560dfc75883971d793bbe6cd8e971c8a32441c18eee9b373a5c7778ec31b3630ac76084c51c8a324401688130f223a6c68d8efb8e82393a6cdcd9b1d353bbe82e8eaa9b37366c7618d1b02f63bbc75584cd108202047274eefa0ba3a5e74b8eab1ddb490c75e4ebf86f6302a74bc28b1b363a6c68d817b1d8639146488ebd1d2e0e0c1bf8ec1072e3ac274bc4cd1b362104041842b1d6a0f3c75f439789aa13c41cb921c9ccf0dec1be85211d61391609f8ebc9c7f07bc16793868e8302043a086fb1c7d1fb604087e90fde1fb47f686ff1c7f1fd446d8099060a46da719c5350a6639e2493cce11eea0e0c7d848b7916e0c341858926916f22dc18488bc9c630b848cd8e2f907a443a6f2d1cd05ca1d0c3bb831098770d4c4098c3a9b4700cc0188d02832b06cc386915b0329353e9eb92e11b5934861f083b0990f193c2a04c3d802e08b25fbc1c715112dce35093f896db071c03d909c968b06c47b74b098d8e182a56fd29f1d2d2a161d589a695072aec26c8bf694cb134c8914a3f8d121a1c55d84d916fd28ce76c8c108d0332a43404a03810621024f5c62b0505275e8e7913f236d147e28f911e933b422c63742a5854a25924bbc4b3095e2c2249fc0c5123700dc290491792be1b144b049019bca33ea47ac535041923ae6a0866f1a512106018925e90232104882475589a22b7a2a2c4cb0eaa1b943a987f5095a20442a285030b852356278839316d9038e845909301c605122cdc6270752166a44ec585158d2146248819280fb) (ReplayFast.packedGroup 6 0x16340ea866f099614cc5d085451b4a1fcc3fb84df09c23fd43fe85c30846181428385030a0a16d400080031ff60ef4951831b05ce4b0430942438cde132c29a91b70fe601ce7f6875300e507966cb8ddf1b0205de172886c817710a404940738b1a46ea006c28b001a04fc6db40718742302a024c055071e4072006c28b19e60a34049827f1b1216340ea84cb1aea14d40068daf009202e403985351fda49bc10780bb1b7601c46b284e50e520d141e68db281770e7c2c281e517150126145800d1b5e33cc6ba80810a6a315c014828d012609fc6c4858d03aa132c0248dbb01763fb4937820f048635940bb8db1071a302a0bbc34302ed090e7f684db05162b0c13f8d8909e64014576834721061cb494686f3220e49646da90bb0b0615f4359801b074629ac32c8256817714d4039c7f30dc201ca024cebf005216340ea84cb0092359403886f923d101c67f6926f041e4a346d8834309c629da024c5350052011427281fd00e21bbc394834310960e246d8400d851633cc6ba8c57051a024c13f8d890852003417682eb0102132c5608ac5017601248b340bb8706090a024c0bd0176020426583410a6a00a42c681d5102620dc42083330f1a19a40c18c8d1fda1c5c93790410dd61f9489384e900920a72121cdbb134a36da039c3d31b7100361458cf318ae0a34049827f1b1216345608ac50996097c1a88429001a001c61d8dbb22ba0dfc1cb8db0801b1e343cb87530e02090c00680cf00e6034c89880bb017a1c6237ac24d272a4d5a378cc6319d610bc66146eda0821d8441246c780422de435fc27318b51a3e2aa82168ceb1b1442f427b84fa09ec15b916a836f1a340db416f96fe1a1a064c081099a0d0429a817302de00a441b83331026459c360878d01763fb493785550aee201c0d080c900862a6a0b8c273019616340b8440b84fe20f2140c2811e490d1e1a3840a8cab13348174649839e4c02178c6af05e100e6062803880af015c5a345e180a638fa2dbc3451ea116d626286748b532b348694333899a0cca2ccc01916c5165e18f901e85e316a4178454d88a615322c9d33122fd163e0e390ae8aeb2814494453b88323bda28ac02112a5113645b895112660c1c463439ba18a3414692817b1b4d0d86226844b09f20dd216dd1fd1fc5079616d822c81a3284436389ee812737cc1b081e518ca03446e78dff099a024c6c2839b1ade14ec6fe84d50a56340c2788ddb06fe14546df453b808a13341c1843983fa479a1cdc1e518ca03446e7809306c22ca46fe80070f1a3fd40ee839b1bb610e432a439b81a2373c6ff84cd06fe204c3c887f50f1a1e647f685350682138c90691cb14ee179c681839b24de41d42b88a73236d0d860f28c6501a2373c6ff84cd06820dec1d48391102637f46ed878d0f22138c0238fed0f321fd41b183610a7607f46818d851dfe29dc93785710bce462c32091b68a7737fc0688dcf0a2f13348f344ab94ee02143208fe48947011c8f3400987061324004443987ae0f848ef8de281a30344168c39f1815034606881e518c903466ff8dfd1a06034403182d11bb63f540a342d19b7e0e046f9839d07a637e40c98689183d034601482b720ba03447ff8d85239a1d1437f83cd1bc60f4c3ef8df880131bc40049166812736146ff81e518ca024c6e7856d1dfe0e0c25540939b0a340c6ff85851bfa131421c81e518ca15b40148dbf079a378c04987ed27b20b446ed4439895637fc0f28c650ada07fc0fe84c51b5a35bc9ec8d031b0a376c1c084391b9e128c7ed88da895716146fe44a381a20b946df446180a640720f2c1e51bfa37fc2628dbf1b0a340c25584a308c214566d184a089570eac6f944a3806e407402a8ddb03ca37f41be84619816373a21ccd850737368c70241e583ca0e9c6e741e58b0a03148c98df303ca301a11cc3ad127d07961d685852326295c062807d06a2115c845839b07fe1a2c084c3cf1615035e1e7868a812735bc0fe84e50a66020c04991850e621cbc37f86e90fea0f4c04c938b0872152a049cebf1ade128c04983d31bf1024e0418ebf1ade07f402284e515ee2bcc04980d70ff640043398dbe81af020c9c584610a66117c905834503a21bb4380800f03ca026408480a7090e1c8c6d2823901ad128e0fe804523c61ed221cc4871bf1058e8078f9d222e058a21ad0ff26964d3c958443194961142157d2a521fe0aba205c1d523dd102686682ae880b12bc0f9434f869e281c786434f869e3be42118ede869f3efc20f8eda865b0d3c17942e98ac6321a11dcb73045508d69269112832b1a8435486b10329082e011822c832f189c3aa41559e163b54767866d1da5034682e924104fe0af2037c2350702011c251853b010e138c24c83190c9208ec0aa80d1032e0ba410587450e861cfc3cf86f50eee1b748e5810b0bce1f84405866b0c0a1444364831301de035c03781c10e450ba6174851708090ba63b386ef0f323f4c8e59175240a10120cbc23501a21f240cb879905d1065e3e4823501a214ec043819704161d143cf82e9a396042c2f38438832f1be4377877d0e1208d40688381008e0ba40cb810b00de472c05f879d0fbe1ec43098b1685d31fa43c687750dde1f040aa823b0c920c641c080470946138c24c81a105d21eb403781fd09d207143a883130b6a166434785e10a22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c7498f1f1a520d1429981d50196163425387b50e4e482c27284e307ae3864270d3811e29137e1e7828d04fe00040378c0b06220c3c26f8d171d3e020c2998bd50131137e146827f000201bc6058311061e097c1e780cb1fce1d5c1d1c4a70ff50c3e15e8f231f023314015830f1a810c4612f828d000201bc0f282fd062209fc15e80cb18160e8c270803309be3d24282cd5b0a072d8474244df84be0a34000806f03ca0bf4188827f057a032c60583a309c200cc1e785031abe137c6274503800209fc14682bd01960754019834103ca4bbc037828b0a06334404191311082317437c892716f23fd436c843d241601041eb83728a07000413f828d057a032c01981e525de01bc14582b70a063cc45b08e788a0700cc12f8083094e1e5c3da8813084a001c905938b124e2de47d383d708ba1bd421e925a89c300cc7dd8ceb09bf001c3cb84a78e2a03da1d1c3a31e9e05ec6b043a3857a032c0ea803306824bbc1a383cf071e09c46988cb71e624bd4041878d0f2e003c7fa8045008e482c7128f2b07ae4e021c7c17b1a92357c62780070f1a1e447f687f514da344a1a3c0731e910c46217800085fb0a34605806f000209fc17e842b04ae10b415e8f231a823e04187cb611ce90bf61468c0b00020a2c15b817f05fa3d9479142fd885a0002176cf451f6e19bc7da42eb85ca3a1a173c2e702fe05f469642e799f23d1212bc02f04ad033e0678d2a853b32bc670866f19bd095e01580331889082690f90aa83cb161416e806f05160b6401184d5216a1594563910d0397087411641718396062a067cd550cde354a037c28b000204fc03880cf051a09fc1e7806e81a7008c2909087134d033e145828d000204fc03880a79b8e375c2158fac80e705fc0bd8d5a80df45740378033085e37c494192ab264e0af2037cea31eea3d7c0b88e6c80930dec2908f268017492403582fc8007083c0f840018516000c0008c631a0200a46de827f1b320a34049825f0016360c172804907a637da024c671030249c437e8310801700041458d0100460a2c001800d000240ac631828d1bf609fc12f8093098e373401483530126131c6e68d83010236f46cc82e515de2bac3c687970f1e3fb43a980730dee1b7410492a3094a14e429b820f0016033c0698049045a15b4288937d0c0a180c92e40499b7a36646c182e50f1a3fb48308de10f2e1dec193830f03020f3c6fb400380060a2c000828d012609fc6cc858d001a37ec2638d83006e01246ec84e31b7a0b9443e83cd1bc1000e09f8001051a0a2c001400d85ba2e2c000828b051a26941cf80039be23732000c28d0516024c12f84cb001a19bc000800300de0d440538031085207942a487f90fee1e543fe83530b860dec300829d09aa14b457d84ef09e2095c09f83cf1ba90a76146828b012601bc006866f03ca15243fc87950852000414e813f079e49840038c5e853b0a34145809300de10a414e800083cb0a34145809300de10a400081e5053b0f3c6f641e5853a0794037828d0516024c006866f0852000409f8391079e0f849c0868924c2317c6b6838303fa255a14ec1e500de0a34145809304be00343378003014e00c41a884cb027e316c41b83530a6a1e5c3c986f70ffa170c6bc8d8118a2142c3d641e58ada0a34145809300de097c006866f0006029c018842906a2000426584d503ca0d4c3c987fd0b861804527852909de13c45638257812638a46f6846715bd07961bd9370814f01bc000828d0516024c1e7842919f901be145806f04be0a34049800d04fe33bc1218cec80df00041e6828b014e372c13f8d8b00de000c000828d0126003433784cb027e31640f28dc10686138c6bb81d50a6a411c8e641e5879e0f841c8938103261a246e48d6703fa231a053c9a500df01bc145828d1b8e0f3c000406f879a0002001c28d0516024c13f858d0002000c1e68d8a8007129c146828b0126132c006866f04fe1634677854b0ff21e542c58d910b120004018842906a636546c9806f23d90006146828b0126003433784cb04fe000c00084a70b1216342c5854b19de363c6c58d910fe61fe404180311fea1e541de835308ba104c6c9806f887a04fc6c6837f18a5000600192f905160034146809304fe097c00080a71b1d0006000828b001a0a34049827f04be04fc6c982431af900061458003051a024c265800d0cde14cc2a587f90f2a09fc0008d8b18a6001c6c989a51b2d000612f84cb0cde14cc2a587f70ffa170c30087f90f2a0d140ea82431b4a137433784cb1aee000461d81e506f64532001c28d0516024c006866f0996097c001806f0486095c2998c5119da00a42a587f90dfe1f7c1e98d7e84af097c146828b0126003400180a7848635ea037c28d0516024c001858d03aa00fc00684cb04fe097c02483a700de33dc6ef8d7b1ba214d48e6834309c6411a037c58d03aa19bc26583450a66090c6d281e509c635e2001c28b04fe00346778d8f051a024c265866f0a66152c3fc86ff00061fcc7f68fdf068a097c15b8d7110da49bc1078557014e079412b8d630bc24a346298d8d0052138c0378a7684af0034171828b04fe33bc1468093099619bc2a587f31fda49bc3fd877b04be0f4c0c986891b2a060418988c7064e077c16788e680070e9c62980290fbe0f4c6ca4001956635c46bd8d770682) (ReplayFast.packedGroup 6 0x62c01b84c904fe00c411b828d041a2e52146c1f706420c7c1468ab716b22cfc0bd81fb13ae1984924428d85ca02ac5ba9327157902ae0fb8321064607ec055427f83ee0c841918a7f14f229d453e829505ca07ec49a423783ee0c8c5908b1d15622c7c14a817b03f622e2005c00b15ae1a9c357868303ee0c84191832514fe29e45508aa714ea19bc172894680170794109832b0d4e1abc34181f706420c8c18f800b046e30b45ca827f129e2dd40fd898b249204045a2427f800204fc2cb4237806e09fc59b823718622e4c3ab87f3085e3fb457291cd16862d5a13fc031064a0c7c1068b21167619bc062822d0ada15243fc879506a60dec1be852116550836062853503ee1394018834103a20c841918325063e08b42b685471a360ccc3f9858906f60df47f6807d0a4209fa005c2130062079419586a70d5e1a0c1a081f703a20834146800b14be2904533926309ca14d421788371b4a28ec4678a510b12162c8e08a54801700c4190831f03762cdc11b8c31172619bc4eb883702da002a0ddc03103ee077435c81bb063e0f642b681ca851b0cac35386af0d0607dc190831f185a29845ca8b39070607f4040924902da2102106c32b0d4e1abc34181f706420c7c05c820d051a30b45ca81fd16c90a3601881f700122cdc61892bf172500260fe80088517008c0e5427f84ba2e148e68b4c841b00c45208a6124c613348a041e5864a0c7c01191c482ff19f433f8fbc82ef1aec31d4097887a4802037c00120b900be0bb806f1fa200040bb802f03ca3aa2017c17f1e4239cc172806f02da05dc6e680cb1a7e020401780f70e1e3fb43a9936f041901be0bb8dcd1ce63c84000806f02fe09fc75482e5012e234213fc06f02ee00040f2c83d01660586000816082ff05dc6e68f210002099c9758ea902c3294c00a923e80df05dc000817f1f024aa48de8a5320c6005403782d70baa420485f89eb20c901be0b08c010c5601ba0bfc1770b5e169c0594177826e3dca0b9c03b0209028e1d48bb0810f0c6c2f28c2280df4194179404389aa3d4a000c06f000210bc021406f8086000421681e50002021c03782e701460f4c78f40a380020794173804304fe05ec69e8d1902e63572037c08705fa0a2c03780a3073a0f4c06140a3808605dc337800102f6131c13f828b04be33d468b81d50b1a0f3c69a83450a660c442a284e509c62c3c68487eb1a6501be043817700de000405182571e3a34a4021827f1d26163400080cb03aa01bc65384c705fa0f3c78b83450a66020c8098e190a6e1c9c2718f1b07223c520bbc00102fe2c8c000817f05160f4c706408780860bf4146828b010e028c1ce83d30d12064c7d5866f122505ce265866f07a2351c0bb8d1081470bf4146828b09c1021e02182fd03ca01bc000827f051a097c9778257010e3a4c7908f1f1e3a0754065858d1e360f3c1c88f171bce3c5429980a2810f00040378257051a0794977804305fa09fc12f80871a2e34f469d83cf1a7e34e42c680cb03aa34d41c883450a6634cc051c4e3184e12b2043c00100de095c17e827f051a0a2c12f80870de23de475481d501960f3c7b0834501063dcc1c88f59008e2bd2043c001008601cc14681e525de01bc12b866f13ae09fc28883cf1cd101ce29980830eae44fc5fd404380de000413f828d00e6010c7918d4102f60c3a021c001085600041c7802b04fe0a3415e80431ab63ee41a385031e91010e12f828d0002079413f82bd03aa032c1c7807325de0bf41bd92f50f2e1e347fa8fed068200ac0438b991e9e2e7469883cf1e62020c90586d92716129c0518043008e054c0b987210f7e44649378e64810f097c146800103ca09fc15e80cb071e01cc97782fd06f64bd43c68fed079e0e8c6b08d49010e344a1d1c37b25ea1e5c015817b094d01ce146807305fa0e747d9407380020a341d1850507a601ca282c28d07460004698817d07a63d221d1c28d05fa0a2c1d184e1873a0f4c8ca43a3874600041c7802b04fe0a3415e83d30a090e8e14682fd00020e3c13f82bd0196079412f867300560e741e68fb11f3213141d19000871f0a3417e837b03ca01bc0008cb719d60e3c662839d19c10e3e67484c525ea1e5c380842b19ca0f3c627838f19a2020c89844df98163c7a043c2e5010e23d21ecc38303fa493a0bfc3d902fe05ec6ac43d99a5e05f47a3431183aa369217ec1e500de000413f828d18164bbc17e831104ae0f6426f852902f63c747498f211e463c7c1e781d50196163478b8345010614cc8098e190a6e1ed4393920b09c60f5c2704537819607543ac800f161e011c14989c31e2914a660582fd062234ec0008c0b06220a340f292ef04fe097c1e78d411a7e34f468b8d3511d607542c683450a66151458782931b4a13942718d090a6e34ca26fcca702f631121ecc28d04fe000403781e518160bf4188830f25de0a2c12f84df1e423de47be8cc31d520f3c0658d3f1ec2020c25387a10fe220547b985290cca19ac1ec45379eb64e021ecc25f056e02cc2dc83d9087a0b7422d43d9868a07546618f5918fa011c90184e306c61f641ec86e303fa1da4372904a8a533dcc2c684270b863dac300845b086610f48e58f5889bf09fc60582fd0622137c288cea51e3a34ec5b08e6e89bf0a3413f800100de07946058311061e4bbc12f83cf09be)) (q (ReplayFast.packedGroup 6 0x129437086f48dfb1bdc37e8a4d07562ec237ec0290086132c1bd8499092e1bf45d1834323ae138c7f880470f422d9c3a3800117022c9c8e681d30a6a020446d8b491f26003c1718589018e096a37ec39117610e9e1d380b88def1bc41bd8043099e4e7437b8bed08520f3c61246f7899e4e7401880b90f1a1e648eb8bcb079e10a45e946f186f6010c267939d07221bc237ac3cf18411bc60218c09079e2f9a24dc49b0baa427c21f846903651bbe09a8a4c8dc704d452d46df83022e0236dc02311550e9e36d91d684bb10a42178ae0808730dc12e80430722306a021c25d074e2fc41f080430932282235dc055072a2cba1d3c043074e2f1c266939d15510e9e12e835f8712302a021c25d06f6010c619837b06be29a41c183a686bf0dec49f825d97be09741bd835f18660df41d3435f95522f7c12e837b06be29a41bf83a798162f1a1afcbdf04ba0dec24c8497006e0e9c062901d178e4e140208b19183613ac09a83650f3a1ec49058bf101760f3c614425d8d7629a41af87990f1a09741d38bc715521b7601880b884bb1aec53486df163230cc12e81fb16f604fc60d425d8d7629a41af86df163213ac61984c50dba006c0e887a10e8e1e6c1a184971dce0a4c5ce8aa9167a473429a88db057a1f74171858904b91b7635d8a69006e1b7236fc6bb14d200dc02986dda03a0eac60d435f806e126424b835f23ae010461983ad20391aee5548499092e011c1af87990f1a1e743d8802924162fc405c83cd178d1ae624c8497008e0dfc1af46b5843e4352119c2330c8245e203dc07b00ee32f45e146b3a1e24ef2357c0110032394a353ce75198a00a45b046a5a41e056c0c646838202478227fc00506e505be8a184ff02dd034e2d38472801300240694177801205da338c00917e519ae0049342832b00240ca466580122ea20dec009037919660048a828cab00245fb459b8012166a054c0090151156e004855a854b0024152463b8012265230dc0092785186600488a48c2b002435a460580122212301c0092459179e0048c4a89ef002427b45d5801231d22e1c0091379062600481888b6b00244e245a9801216a225fc009097d025600480948b2f00249ef4579801215e2070c00901c1162e004900a8a7b002429e4571801224aa2b7c009218d158e004905a8aaf0024608454b80122f422a4c00918c1151600490b88a73002430c453780123b5a294c0092159016e004805a819b0024066400580120012293c00915a9145e00485268a230024386450580122b42281c009157d13ee004861a89c3002455544d380122a92255c0091521129e0048a88893f002453d449b801229aa243c009149110e600489a6886f00244d043d980123fa21e8c009102d0e9600486ba874700243524397801218521c7c009093d0e36004849a8483002412040d9801203620d9c009036506ae00481aa86c7002480a4347877e1a2a194c0090d9a194435d432595f64e9a191c329121902ee21580ba864300249638a6a863f004c5c140e581ca42fa188c0131fd50c3e01a87b285fb0404852428d8cde2de213fcb792522008211ec56325cd07b627d81ec847308dc15e82731b16314c1c18d96846f099c1348092842f002407c80ff030e28ca109c9f1129a2522108c009038e2f32106c3a50c7107de004802302762a120f2c16b077e0fb20f1c1c7047906ee2cf8c02837300240dc41b1800225dc0ed410b80020a42055c00121e50136026800d1b5e0e746db404d801a302c6d7400d801a315c011804d270a0eac6db404d801a315c6de84cd1aca013411c8cf31b6200c405581b106a502ae0068c57009a135401b802306f601f45c48db7168222742c28c06809b003462b8037004636ec026837b06fa02aa026cdbb19e6008c0068c57006e4d9c6d88dbd099a00c41a987910fea1e5c380878d0f3235942728ac1158a01341b18d751fda00c427284cd068214d4816926f10d647a453b8a9b236e15bc2b882110382179c08584aa83631e343cc8bfd07ae008c1d6858507fd02e62668352801b0d44031800d06f60dfc1c18db11b6e36ec1cb8c91002e02e2006cdbd099a33cc40987910fea1e5c380878d1fea1e640168ac1158a00346d985330106482c909865517420ef442080a10aa602f4360848702a619140c187170e361edc3e586eb0fca200c91d9085086e472c2bb400d9b7a133467988130f221fd43cb87010f1a1e647f6802d076600346b28d7524de40b48f491b7041e027c2aa91390d824a3410b8db120824834556400d9b7a133467988130f221fd43c687991fda0d045608ac503a206c46dd81bb03f2367400690251aea004429a926f205a236c8db88d503c6155432386c11b621ca47fc85e7104d06ee02285171b7906c60228dbd099a10e20d4c4d309e20e3429540b986f60e0c1bf8dbb1d6a36c2055c5211b6100260558c0b001102ae192831f0046002e1fc822c80130794109834103ee074400581a900122e4c6168a5f099a00b40228b33153a2cdc5ab808116c21d040b6817b0dbe2b94063803b051e0412004c1a90016084c191831f09b22ccc0048001209a2c42004c27f03ee02ac52281bb01720022055c1f72222290452380ab148506a600581e50426414c5998c0f035102ae17280aa835306a459b8a9d172630b45728b5700624c9a0d4c1a90362) (ReplayFast.packedGroup 6 0x15fc0d94421a7b2005a20fc04f07d90d0e1a083431ea90ca673a8e6b084e35da192c3af07fa189c5db807d064a13bc278832907e74f348a842fb8ab20bec45e830112810bee18382fa86e30f9c1b843b9800a4e42119c12314e100360068232810f003404340c9801a03221dbc00d1fc90e9e0068ff8874b00349614361801a46ca1afc00d0fcd068600681a086bb00343754355801a1a7212ec00d1019067e00687e4833303fc108419793ea27920c0cdc7014e02ec6f6417386c20dca05cc9ad1a96401a051c1cf2355010e313889c801b003424a8043141a126450c83f3115e06640cf869b0d260fc42164043892a003424c83ef143100360c0848d079e05cc05c8043001a2bbc2108add0b362b9c12e8383159e1aec51e400d832e003405c80a302f610945c34197801a06041e780a3017200c41db835d084a2f8a006c181091a0f3c1af80430932125c20083a7001a242c4838355074a0fc41dc8197083d00360c080430b3e12341e781730172028c2338ad315de4e4c3da874722020a1c0068ab9239a2aca233c3a7008606042468481014616bc34b84990d2605ec2338a1d0cee008c41983ff0f1208a488289f688cf028c0bd818108d2010c2cf848d008613642e985610a222e3221fc03708710e9e0c083cf06be028c1bd83ef06aa0e9c210817b171910860b980b901462b4c57784cd27390e9e22a8a168303028c05c835f02e60d4424c83d5077e241c9dd817b03022b821afc35f07de05b405c83510086125424b83a7079e123c2489397143e0edc21283b90b36107c61793af06fa10f45ed441f814602e4018835d17d62f8c12e939a8773028c05c803106ba2f9a1dbc173014602e4018835d15a50e9e1af83f307e20fbc05c83510d3612540cc819f0d260f541df846714190e960b980b906a2010c57793af081e305404b859b17b60df4617435f892a126450c81730b49097605180b900620df41d341bd91fa156a05cc1bd1d7e02e20dec0b901460d7c1d28bbb176a161402184d106f6448c5828b81178206f43ea879904ba3ad45d143a586be2ed40518bc1098a2e0433981bd0fae1fdc8db8b2686bf0d7c5e04389874a14b21afc04301460f3c5d3835f20a62b2a1afc49924161ed4380808317f62e0205cc35f07de028c0b980b906be0e2424c84950b4a28621c4cacb09320fbc1c4890686bf0d7c05c81731596028c47f838982f62e021afc173092a169450640b982e60f4c0c980b886bb4e4c3108b128173028c1e980b906aa05f40bd8b8e86ab126447f83ef120d02e61aa83cd15a64e4c3d7879b01720d7c567435580860d741aa8a3c86bb0f4c021835514b605f447f839d14b106f624a81810ce6122a051c0a314de05ce82980428147028c54c8a95037a2a7c1d4842b02e506f60518a99037a2a2c1ae842b150d0d76021849906aa28e41e6920d15462a343ce87b1076d06f654a80a31532010c1c8842108562a3c543859f087a4124892417398162a1a051c0a307a62a1a051c043084a00cc5478a950b3e028c54f83a909a2166c313867d0cfe116c1d2843f0a2d028e02184c9079e2a8c54683b71fea1e341a9800706f60df451c8a8b1f4a10f447e851108b5010e02180a318160e7454a40b98932125c9c740438172028c54380a3008610a454c40b981460f3c5518a8d0a660edc7fa87f301462a8c02187571501028e051804306ba05cc05c8c0918162ed205cc1730172010c2658499079e2f9c7ef866f171905ce02180b9099612641dc841f037a05cc1e78fdf174d05ce20f81bd008602e42658499084610bc1c483cf02e63f7c569438989320f3c7ef8be284bb126424b889882e7028c20f81bd0772037c12e8495026a04dc10b817302063b642ab846b141a48a4249909f087a115c1f890db25762f1451489fb139a0b0400e417384ba037c10b817284bb126424a8a1d091a28620dec3b906ba010c05c84cb01462ed412e842317f21b8c0de8031273a0d4c5f4878d07121e6435c8bd2837b0dfc1c18bd3184216140de441f8146107c0214467915e10b6513914712b9107e20f85b90d3612640cc819f0d26008c22b8a111166286c1f88a2d228e258220fc69b0332067c34984971416285c01183f1115a28848a3895a8773028c605435d8086028c214841f085a0ee41ae8c0b17590ee62148c0b17610d7605c80430902028c1ae8c0b17460e241ea435d8cda126424a8c0b15961b7c24587d50f323fd41ae920b174d0d7606f86ef008e126424b920d06ca2eec2758b05165215ec2c085a88173028c0218499092a125c05c8bc1182a0f4c612841f085a2ffc577939f079a4ce42598bed185e470404183b917b61ebc3cd91cb026a298a05ccc150086028c05c8bdb06ba2ffc21e842f08522bbc8498c25245212e423581310add0e2621e83e1142d0d762118042817302e41bf8a63008610bc1ae40b98086133c051939d08462fb45ff80b9085230921aec13515dd02e624a84671419028e05180b9178230541d486f7185d02e6021849707120e7c1d08bdb185e298c2638ff100de2dda051c04301460e241cf839d0742132c24b8bcf181a29647f8806f16dd028e1ae80a306ba0e4c1d48bcf06f600c405c878d0f320d741d683a90d7229621aec04309960dec24c84970dfa2eec01886f101724e745ec878d0f222fac3cc87f506ba))) (q (q (ReplayFast.packedGroup 6 0x4840998101038e087c81a818b270e1a8403d807f15c60dec07f810103b612cc818905320ba4bbc0ae8ab502da424c1ed88411c55018607f8101038e06a40308149031610fc3134061820206a410f901b21aa071c114832701fe076c257903120a64174977802302ba2ad407c80ed02da048c19d80611c6a32f40cc89ab00fe022476c856b25fa170c04a837b0466232404c884107b502660178fe723a619bc3ab87f90ff61bfc3bd831304d2345c04c8029191108ce97785dd046600bc6a086a71e4508ce4208d5480c30404818905d01f203fc01180611db2016497e40618032048c07f810103b612c482e81b9031213fc03041a982ba2ad407c80ff0202094405681a902460b847cd8232835303fc08081db095e414c0ae8ab5206241740e38149207a044414f81a910720dda128c0ff0202076c257905d038e008c11682512746005a128c0ff0202076c25884af20a6057455a903120ba03e40e382e1035209440c3815b09ff057c86e42518246180c0dc8ed9000a06b20d4ccc907624ab405c8f4282bb03e407f8101038e008c0ae80af0d2e06a409b813303723b6412882e120ba40c40ed9053095e12cc3018d87212608b42b6913d07f213fc6648a13255a4c4414e8e831dfe3dd2128c10103520b4c12841a983521a5e0ae80f901fe04040e380ad231a0bcc5aa865712c906a60ae80f901fe04040e381db065a12bc12881a90c0620d223ed183106911e623c8e3b08f90cae1958840848709a4121469380460ffc10b83e107a917be93f8006814f03b405341778bde05da2ccc0c71a9d0ebe009859885fb0ebc17e437189ea0dc2340c4d5216912a61fe84a88cdb3c6445d4665a71a4282313d05d20510abe19389dc848f091c15744858d961a0203ac11300e90dce1b984848c47188c6fa8dcb083a37a2311d34508564f72310d1d521fe005a2eec2bd2302024a2b0c6c5169d15760e793088a7726d44f98307120514be0a8899a8a434b642da45198b0a031227dc5ef0a323d9a267c665240d131e1ba845306f112a62af855d254d129636193b11099106e25c84b303e644b21f6d24d08350e3e9e58484864b121c5a842fd864a4d4a136c6230cfe2c02130d2470c7101b6358806d07d9062e0e782610346062c1c742618daa008c1ff81cf206a1a8c1368149006a098420f901c84c3073c81a86a113aa1b54297826100460ffc99f83cd07c20f3c1df917d071e0bf448a85d7245223a2136c6d500460ffc136843f887e2a4a136c26d071d107e02a841e88c300dc01d814684db03fc852426184da0984852438f871e051c01d81cf071e052436a802319b20ffc21fc3c3053d0e3e0e7903513aa1b54297826d0d464cfc011900d00fa10fc01a838f0a4206bc01183ff07da0f3c1df83cd08c110fe01181cf034610fa230c323122909b636a89d504da14bc5cd8f3e84db073c81a86a113aa09b499f80071422254c47f8a1305860c144e3917113c109b64ea933f04da4cfc4d4846109430c3447f446192ae0b24003426d90ee26d2130c9d5267e040495685d704c23d0a08ac115094a113a130c1cf206a1a8407f826d020217744ea8101267e175c95682bd13520984003445f9252252449c88711285108682991bd028d0bae142903084df037c2cf84ce82ff05fc496426da036118441a41d1844a23da0d4c6a10d521ac48c6849e82fb0bac7a640c784de09b4049400782fa001c64e80c7075a0312063cf05000e327435d8d2303523b7497680c682fb001c64e80710b0a05f469141a9800e01c464e40c7899a00c4063417d9dba00c478184c9000e327435d8f0525da031e72b84a11d9900b603e915e800f3c146918029000e3c0c031817d018e395c76685611db9001e03185011e0a001c69180291cae3b340d4905d20a60a1c29593271d19001e76e8f05098a00b400387911a46395c3a08ecc835332747838f031a46131c01483d3079a3c047788f050cda40043fc86ff0fbe3b32063c17d193a16140d48ee9008e0e7c1e68a650a5e295c69183d31de2384c0148f011e0a14cc0e880c71e0e4bfc336936b142505f675f8420818f020c1a293550a5605f404c86f91fea1b641de845f018e117429d442186f6327476e837f0952108477444a989520dfc1c18ee924ca3c0a25dcee3097647921a3c34707fd063e0c79094871313ec1c4417387d205ca073c0e72571169619d86d688f33db423c459b8002409227bc52902be13da2c0c45721150cfe01b812d0cca15c2062c0c509aa00dc19f457b94ba40b2295c59b0a560f4c6cf452b99e200c42958c550ade16046d4456f818a00dc26a8585075a0cfe19f92cb232601f44ea8cce8a5700c41a880630af616946d484d50b0a14ac2788da106fe15ba2d2c0310b0316042b7459b99e216946cf80311b5613342cd45a59b560b446d484c519e201c462a80290b3733c46d38d9d073619cc4eb8d728b030e0c1be8c550d7636822bdc37b1b3e4ddc2b7cdab1b3a33c46b98561899a128227cc4f114551026810837909f210222acd03716e64ad2296c67d0cfe06ca28bc1cf022a0b7c7e392190da5068e0d1908889df073c0898b14899f00ec14793b3227a041206bc0d707fd12960118115207a419c0a28055201a2c9224cc58b27f5125e0f49186892b18d4654848b8be647ca233cc35245d0dce22b8372885b) (ReplayFast.packedGroup 6 0x350204cd283255605ec04c4025839e009401b81db096641740c5802f043e089c0be8187034606d40a283d9021e4c1a0c3c077067e0f94290417d804a062c0e78227043e00bc01b829f028a0fbc2da4025839e40d43508835031601dc34f803703b2176c63681870242133c14282bd02fa0e84351869f0a8200dc012807f06f601541ca84c50a020af40ea8e330d3e1a845af844f0b6e13042c485ad245211740cc87250dd206449c58d4883230754394878d03221b7473a419989ca138c71b419183aa1ca4393878d0e8e1b748e68f2282fb0eb47888e4902fa0a544dd4187839e06d40c581a307b20a441d091a280ab061c5f28e4b03223eec7d9813f1e2607ec01b901d00aa3e444a9837d18163e020c8c037030e2f947d9859b21ce135409a901d172e04ec1c68b89018a0a442c18447071106360d583971b35061e0c381351f65061e0c3835107563e320c4c2e51239061e1d08f8082e318e44b0415d88a618e20adc455082d037606e80050209040600081b10022406207fc6471a9903e65b9916c81ef07fc0fe82a081cf166413140d581e614aa05cc2cb0a16215419b8699275102560028fca811302244cf8001000a3e5484a8b6d017227fc002920f214a3e54044899f212a025417e91bf02be071c8cb93cd129627bc22d850f26ca437c42240b9800a483c044899f012a057c0c98481038e435c84c9313050e436204ac0051f2a46c4044899f1296483c0af81c721ae042c0748095214a425401b81e300ee014c6059351223a19ac2238a570afa160c26a8388812b0224000899e811300140c98491000a483c0af81930902071c8cb90d717c20224852906500e2303c8ae4089940217045f0825f13f62764002808908ae4c4c4fc841521b2100c91f8f3a811328042e0825f0c9627fc2eb819b20fa2704418877d103a184c4fc840123363f54855407b84324a32039c50f00d6081a02cc059000a01cc16c802f237a002c0c98491198d00be03982d920ba0b4c02c837b000a071c85889d5064e05b40c991b1091e0f3c24890d7031a181409f84550caa0ea4977807b011226d404a871f25de02e40268093005e00c41a988410f2e020c3bd8de10cde0c4a017c02f18b2372c6e180290a16187205cc257019603dc38887130df61e4c58992f51eba109c7b140958e3e0af406a876f084e3a82044c095017202241398cef01ab362c5018d8e8113025405c80891a2902e611b826b0099025615e82371a6202260268895084a21040418f2c80f70014464892f01260af411b8895084a3cea039c05900c3001466a4059838e016481a86a3004600147e5822907fe064c1e7841f165d016689e8059027e08a494782d305b200144ea81930bae00140e390d7236218141e789ed0bae24c47d88faf1bde3e5c6a880731e7d01661698005038e435c19d821f0326124427b800b13aa116c16c85d7236218140b88229251e05b482e805912620934073843d0b124abc0308d97057a10bc75340618bae01840498fbb1d0e05f490d4061936a4ab42dc8021199a37941dd40598bae0164022c045012601341348d9680b3175c02c82bd255a23242df85c10889016611b804d04d609c47128cb703fa15d2022c0451d3209cc15e404584ce4c0a005d1e1000b414c9c6800b091e071c030800b00f608a407f810103b612bc22181870c06008c10b81250312001409b8135096640c4829905d25de057455a816d213e016465e807f01120ffc1bd8391017202546858047008a210471340b9a5de02e202cc00b01fe04040ed84b3213e071c030813700f640d435084af0886061c3018217024a06240028135096240c4829905d25de057455a816d0082006402c83cb22a20dec04a80b9817231ac0ad80f9192a32e46448c7b19764f4406a415b9882343c4978c4f04ca30fa07ccc7f108102e66608c83189a0266040832a812b41749778095013223248f3873281334bbc68780290132020442081e723a62d84753409998ce396204ac0951192343c0fe81ff1c2221040408e00812b02548f38f231dca4f445de409583fa07fc70b400b80c204dc092813501fe04040ed84b102ba2ad482e81c71f8206442c7815b02be002c81a86a122261ad459a400b81fe04040ed84b3038e0644073858f000a018409b812520a6057455a905d01f20d3c011898b08fa40840f4800b08b500160308137026a03fc08081db0966414c0ae8ab52062417407c89d521b2160422c800500f6301460c81ff012a117c231869504e1025603089d500f603e407f810103b612cc2c0905d20a605748188135026e115c22c84af135a168c310869280f704dc09a80ff0202076c257905d038e008c0c384430c0630f2002c06108b203e407f810103b612cc2c089d5026e04d42579053206241740ae81c7277e26b41a7801d030e085c00284c680c303fc08081db095e414c0ae8ab52062417407c81c7004601844ea90d90c7204cc03d81af015a3b6402b822d0da24e6431983b919920ec405c923d07bd01ee080903120a6018431c812301fe076c259905d037206240738c6e80c303fc08081db0966414c82e80f9038e018403d8099212602542558c6e812b008c04a409980f6018407f810103b612cc07c81c70046026404ac0ad012a08b204cc12101fe0f4410880e700aa112a04ac023035e0fe421c407b80c2)) (q (ReplayFast.packedGroup 6 0x74c0078041165e32cc03380c8814f13343cb87b50ff61b741bd80a6852710ac78f428988563d120c1d24300e2021415b8146817b0dec6098020810b0a4c65982b720a63d34144829506f602140b8839d07223c7c2518f28810b0a541bd90531e9a0a241498cb31a5a00a47a580ed1cc6020429a83291e3e0d0421486dd1dfe0f2c42088370f1a02f403286691fda02140c1912724dd0ca61ce8f3e852b137c1498f4b052a48946968e630a6a074c8298f4d051232cc5c8834106a2108c79b85a7156a3a6479f858d10863ca401086dd1dfe0d243c68c8d0cd2198c39484e7074d0a568298f4d05120a4c65983291e3e0a54794802109450a5615b905302e20ca478f8f4d052a12cc8e084231e6d0a5678f82b720a63d3401d81db050a3a642148f45079e0fb44e18e21052a24ea194c4db273d0836106804c852704d479f420d80e20832144c4cb1e9508362178f1e83cf01bc76841719c3605c2094c42f009904260f38585028a026e114813b17ca00dc1fe80630446246c04d85af09b22fbc60591bd216e042436884fb10ba18348fd90970c2e0fc47fe853d0bce0f541bb848107be04a404487c51302071406090f51f3e1c0c3488a13143a43ac512412981120afc4e9889b137627340e282ff0949042604d85870afe042426c86a9090e116c2e985f924660f3c4df4109890e13641fe891b17ca3d9c0d984c116fe2eaa04dc22917ca042482e90f30966026c09a935107fa01f44c582590a56039c4da892f1352143c9ad409b87fa01f409a81290da2026c77583db173e039c88e892e821300dc80e804f07fa246c09a813b03b20a24368885d1dd649d41068363021217b2144cc0b03b204d414883fd123601f45f2828905263d9c2c3857f0b2e119a149c3fd00fa08a409a86a10d62134c9118503108a2122144cbe526a109e6246906e84cb262c976424584ca06de8ad865881ff0aec13c40f1859e4d740e282b717721e04407878310361d7c149886910ce254c4d48309051241f433c80ff036e190c32084c50a0e12b4372827d04ee03c4122428989021a1405984831419098614485d10719096e4f78a110596254a0f2c1e50a95063e91d90ed0122150c41640f5800a063a059c005256d00f665f8f8b07064f5201cc039025e04c4059905d051e00e4098812f073e18e201cc06f1816116401e81470d5e00e201ecc0b073e03d401e8c0b00c2116431c828f086d03d660584590742413a059d355007a0982054c45b000d029e011920b189240ba049c0f527f604fc049892f134a0d62049c1a904b608246b4822927f604fc62e856d049a4bbc1ac80b309ca024c28986d10fd23f4c9028293015204f422690d7014d096e4d293fa8353106c10440f5841208a49fd81a908364fec20289b50166269412640b3a7f604fc3008093044614041ac86f327b2332a049c92f12c208a4170829327f604f409f8c5d0ada16fc04980f301ea109c15e82a31ad2082438f825b049a4bbc3958383016615ec194425b8b36160c2be801507460a9412d91b108ca1132213c2372155101616b8404883708dc3b78312880b088c86a41a98446453c368813d03510826104804c8807161494943db80fa16021ecc459231d0f2e0188bdc87930dfc5cd43b98dba204c62043b7851e4bba1bfc5090a1a2582065c1af015a14a2023c04701960dfa1cbcb171fc249121c6c2b1229208fc8a18baa87133bac73885d486ff02048b2926e86fb030438190410b9d09260f5824907910b9e24983cf261d014e1738df4806b00b40118035203a014c86d837d00fa4b14667437d804600d4016807d203a014c2e885c921b6008c1168c9716810dde03e8439201a05aa19fc98b05c2001a189c895046e0c4a195c96903be263a189c2bd04e6362a17ec49d09a50b96133804320a615bc0a342a18902174c580859d08f60c8a135cb0917ae2ee2133c26b000218a413382e10226294c00885d70d9a0a8425e85a1090e157c20d42a189a2000443a426b808630ac00091bd221a18a413384d1004642d42b281ca84cf000431482290bf5099633f85d684c712ec29541c3838a070c44542558aa6095212ec0a10aa640ec88142558d8a15da128c043000d08864ce8c6f01be06020c8c221032109066ee8240846720f44374227845e415a10bc65b20d5084600d84be83ef001435241e7875605120f1c005212906e69568092836318bc2d241a9854625d20cdc9c10bd627e20ccc5a908e22c320c8ccfb0d124bfc06b84d509f106260028d4482e720ec21b810501be05ca0c3c1cf115105f60be8c8b191d05f61bf83831d5d051600290a4818b13641439238814f029c28240bb800a064a053c25509521812016c005004600b204cc075236901563238835216e177c11792f704b900be0a88647076d009610f802500a62f942f09109270e10148da84b7226e0a141d584ee804b275401781cf006e009409a813f267e40d43508835014e024c02a8b5b1a8205ec1d580c511de3dfa02ac093006e01541a88da3017605f40a2871f0132356a0bec42520f6026473d4145812605ec266808116c22d4c42082bd05c60dec4618afd018a4cb2053c0711e4642ac05d8f490133124c23581f6804b00bc0e7802500de04cc169915d0266024c00080370b3601bc05393fb0012403c2d3837b057a099c04c8e750312) (ReplayFast.packedGroup 6 0xcce4af88c1129643e43c38959266e026a194c2c90a1619d434c85ba8437086c1054327838a01b20b7d30d02dd0bf630a85448047008c66d42db80460df20e1c02303850ace0118f88855b008c29041d18046074214ac023254d035e01180d68527008c1a342898046333a137c0230eb909b6011889084cb008c5fa42258046089212cc0231105093e01192d8845b008c92541e580460ffa0e5c023112d06f601188a282fb008c450413b80462202069c023112502f601188b2814b008c458409b8046223a041c023113501f6011888a80db008c44440518046229a027c0231119012601188b4806b003c0ff8032801300d401b81db0966008c03e8be5203a013c004864904b20164016813f0452403448d813b206a476435181e507fd002601b803503b612cc82e91bd203a013c011807d0ade00b409f800917ca026c0e586b11dd620d44c5825901ce24c49af4035805a15bc09f809b014a00b409d8023006e01f4806901d123615bc09f800917ca0ffc9e4804f027604fc20f83c1079e40d40c98b5f03ca0764127402d806e4074027802d0ce201240ed84b320ba46f4028802300fa403448d800917ca00d404182d305be01641ff9307089e2ebc069806c806b00dc80e802d0092076c259905d237a0144011807d1236002401a9363260d00d6114802300fa0b848bf9306805b00dc02481db096641748de90e7203a0144011807d123600245f28bc90316429405280bd006a00b45b982b2817b062c0d180d104b2039c3169076814b2f9404bc023010501260118be50002062c024808399b60ffa024c0090002068c0c590a501062f9404b8bef216e302c2b780010046246c01b804904b6001a024c02300924bb46a188c502f6374a04bc0090002068c605857f0b0e00042cb810b006e4074028802300fa246c0ec809722fe4dfc17e4097804601f498340838a3200041fa8023123600dc80e804f17ca47f416d906b279618e41c793b90396425c2e389bf078a0f3c1918915059a37aa01ad0e70046246c82e8264805b18e4011804925da113446992270592143c2f789a30cde3ec2004c02d0ade04cc5f2802302420a14156891b18160a3c01a8135031600dc31c8845026a04cc0c5812d000a048497680a90d0a112c2d38009059a3b3a01ac005006e05f45f28023051e076448d8035275616145b98f66806700cc6539243195d00ce0418caf0526020c2178033196d020e6578095017a06f4116800f09920d44621826f009a10bc2128cb7195a13641368097079e32d497a8cab01060292137c03b1f9e32b42119053196d06f665881bd196e10ac20e804d04de32b20dec429196102f605e8285050e0a2205ec1d903ae0254649822d001e008c14a8cad064e32ac194828f01be32dc303842919620ccc05e860d13aa1b44249904508d6155a05ecc430106324c018822d001e13244b09225017a0dfc0de83528667324c116800f196e181c1c4849b12c21ac491290bd26b10ca662183271956020c14a8cad045a003c2648351009a042c2158cb104da025c0de92f4864f0ca4026842b064d0ca61478cb708520c9e1e78cb0852b108c2128cb7051e01320dec0a51969037601d80dc812f0dec0108097087a006c0de40a58a661e343c88ff50fea0ef45d0845d0149037614280dc85130a240264293826e0132116c22d2062013482e8ca705ca0a262178cb6845b000426a80230b0a0a2465783a9113a2e244ea912f04590a262c284d522460ea465740bd804632d405e8e45196a02f40078289079a32aa144cc43196a131481787f31fea482c1eb83ff073a32ba05ecc79188614d40078ca7099200c481683330fe60dec05e80211fea32ac90a938083cf1b44910906b0446122a074c3f908ca2dcc3668f830512005c9ec822325be08a4074810b213e454418a8cd281d303a40f38e2d01a10a26144801709e60b9426a93aa85130b9428d8c0a83cf49cc0f7418387e24cc20bec83b203904a616282c712c103c611482e081ab05f47538e9d07023222068c22913de0fc401188ab01aa0b5c50880d10cc203c2068c32701a2284c0c1812881ab0c9c06a860104b60a240118835115607740e28bb90efe41041f88a0916e2079a06ac20d0512444c1178a1112a623fc14a89a9058a23fc14980d4852b2bfc4f08811113e284a149c6d10b0a414c31a420d82260832144c3270be6096c2fe80a8841b04240f141e7844625ea0c1c1c5064e096c19b877f20821e1c3de8a0912a6088c4bd911926ea2dc41ab89c703ba466c94b82cf1c62443c2d5908082530714193825b066e1e0c40d87630152254c5088a0914163dec1a68859135207f416791a5138d04560e784570be20452077c69904d5032606f8f3280cf124c191895480830be41798287195100ce2128cad037632ba007c00f1da200cc09b8f3e8067019c6598d2d1cc6003c768800100823d140198f1f1e962e4402681291e9a294c008808506f64b94010862b24ce0912042c081099a03244204067801e3b4400091bd026608347a6404180663c7c9718041009a003c61c8ed080830a4c019c1e7001f3cfc0c18f1f010a01341448085009a060c78f8d2d079e3cbc0418f4b0066029c3808b13242603bc6968f4b03063c7c042804d1722398c007837b07560324659400f9a5a3d2c042804d03063c7c01983411722)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc4db401b810203441f8905d00120104114809116e6119404981db095e088c05b801b03e60dd400b82331c5902de04880930d9a088c23292c5271a020406883f120ba002424f810507f602da049c09108ca1b347c192c50102034482e80090082005401d8503093e08e44da892f0a1e0932048c6cd010203441f8905d0012010426c8ff30022004c00a8b83246615242468cc9032a0fca040c04101e20024111834c808308a402080f5019a01062c2809100120fc49c0856d012e088c020905d21aa034466683bb0042311c29a808104560b8c46d87451fda1bfc3f98bfb0a8e316c261814a8083161411180970da2024400483f1270200040eb8495224a414c14390a3008202dc1668092816f33341dd8021188e316c06a8257264d024e04b8091018a161436880d11426088c24a91f30b5e18fc34289ef02ae0fda048c5850afe041c04880c5001202dc82e80170c5614dc4d48097026e1a1422b9335012623f470f40b7801202da083c009020e02de00080b6820f002404880c50b0a15fc368905d002e187c04b810702d60424019416ba2ee08aa083c585018a002482e8091002e18ac04b81068213474c1c1800e820f4174004928504e2474c2148e1e81231614083800906c61b442bf809100020dca048c0970b0a18e400086d1020e00241f889231992458c88f92ef018a18042b690070446003c8f98ad911fe341c60e91c30796024460b410780de16142bf83cd0da218e4835848709ae05dc4df40c59816031207ac1090129031604b80c505ba00242c28223018a15fc1f886d1002e4e040f384950a224f9c4a988e5007a124c32e8106818b0024062822301ea43241a640c5801216143688223012e03d400b80c5092903d604b816b01ea16144a98cc9004218ac146896282d70fc44e8858508ae4e64997803f12a60334226800925c903d6004858507e20cc407a801727020e2207ac3310b0a15fc1e9816b06fa1b4407a8963125e0c9447292888663025c1be8953019a11344a582b7012e0b5c4b183f10d860cc44ac893b0f061e1c3e387bd222a088c4ad8921245621721bec2dd06f90e26666895286fb00241f8837d270202da1bec58512a600246058ccc86e7121c0db809722010dc66a8813719fd0d4e762856d1ca234748118ed28213033408442fd85fa08721a8ce2f20110cb62df8237057903d606680f4863f022447b41e3819a078a16ac46907010ae620489c28197032c64084b7226d058e1e7816284c70df40e84261814e094600483ab000d029e0538c952486001a053cca306a2310464a84cd18ee09846528251014e109421580071936327c13183b906f6007421e80a911fa0dc42884263806213343c887410065029e64a8c4118ee133413186f90fe621ac8db84890572327c3a383cf014e3262131c52b04c232946208c7701023fb413142b98a5609846528c7718820204131c8f505c648dc64291cd0065098663b826304c214aa131c42f1929098606e8c85048600ca08ac5170229090626585b31b490646130868882df1a64025416b807e12120b4c1e5079a1a2a04bc03f012e05a42ac8a370c1a27540c8820a82d30b7404bc097007e24045b98459242d025e01f868919f60f4c04b84571a3e05a42ac8137012505a601f8cfb012e275434492c5041605a465482d703ca0f3c05a8f5b051505a601f86310321025e01f8cfb0c9e193488f851f1652275404b403f85ca172c2e681db065a00fc01d80150b8a1b2c34386510832188c00982b90c56098c89e865302d61734986849f0b9609040b483d517060f841f7816f05aa0c7c01a8514863f2364316850d05f50b5616a86b4857305a419685cd227a1b2c34386531bd60f545c183e107de33244ea82b884830cb42e285cb0d9630d4120835307e21a1c835806f063e294a1b1c1e7002d0d4e2e6905d0b8a172c61a83f10a2217345c1801303b505a60b483ab001105a61728c0f0b9a0cb42e285cb228605a2196c9d50b8a172c1968c3506c50cb62e6867d0a7214442e5846103b50ab60e39308834f069c15640cb834e032a08ac2df02290946133825086070014907426588b20dca006c5e90019092e125938281df037419640b3800a4f92005c0b3001603bc1d4868281df0eb4059400b81660eb4059800500160ea4359400b816611641d6800a81670334949856f001500b61bd80b3000a00b48f040bb86f615a40f240b3800a214405d80b306f6033416b81e5079e0992059c37b134a02cc00081c7000a435c4cb40b3816603340778353145903be287800e8167000406682b7016644f435b895f12c20224464809b125e216c0e280ee816744f400082b7015e258c49789450606191c2e0808907ee120424180b312b9033605d8005038e033416e83d3241e46c40af800920ca115c253862b0125033600080bb000a124424785d70712483c8d883d3038e00142c3857f012603c423a80cc87130024002920f0176419422d843d07a602ec24880050bae024a11cc2390626003c1c180328703161c216437d800a051a072d06301c9074611281d0864f275422d41d1864e07421bbc1cf2146050487d8a92869f400c849834e832f065c598411981be046211ec567047903ae15f80ea86c7325c105435386fe003a141c4d905050d3686a905d002d0d2e0a3803907610d1e03080090695) (ReplayFast.packedGroup 6 0x51400f860109b20f3c15080c3004a230203cc01f0c022112038d1bd0035014e5f7801a803f006c5f7801e804b38f40fd8fa8803f006c01b801f181e0eac82981b500ee051499f81cf13aa15c401283af10a50096012801b20a60eac607801f13aa25840a2821f01320b944888d0d03f6014a012c01f0036303c0e790530756068c01b81b500ee15c4046933f028a0f1c249401f803600dc7f984d9181e007c86c92bb22260fb42e983cf2285007e00d90530756303c0a28071003e429c8a98025118a05fc06140258036414c1d58c0f034601c477982f3041e051404b807107560dec4ed8e611a563c6c7a0926f0e7a1b7200fc3ab003600dc6079053036a3fcc00f80d1047a08ca00fc01b181e0eac0a2803720a606d47f9896109b20344172823315d239dc47d800f03f6387200dc01b00e200dc1d5818127f645742d380790156000425784b300ee07dc0938139031a06bc02b809d004a104c20c8d87003e0cfc10f849301f2024a012c01b075601c48ae93fb0b4e01e40008037015612cc0fb809d095e01dc0938139031a015c2058025003e103c04882d30476045a04ec601012e08aa048c3ab27f6060423481af067e17fc10f833b01260fac0d9402580e202ac25780571ad600dc9fd84b30b364b242d3840b0002457498380ad1b0e034412b802506763e0c46480b70a160cb4144407980360eac03c807122ba018c13080c727f618f408590e717924b244da82f1131501e61d581f700ee006c01b81b500e24fec2d3915d00f207644c882f7222501e627780d127f62c6c0d181db05224aec124401b826604b4002807701ba01c401b83ab00360c44879843717922c942578057216e0274048821f00f1024621b80910209027606e8133216e001401b810501b601dc1888b2507562f240968071013a4cfc81a869f062a11fc249409d875601e64c59372803704cc03b80dd07560764267928100f203448dc801b0c6e02049bc8232803701dc01b8133075601e406891b907a2059c26780dd03b24a040388395003621149b9407980ee481c03f84cf075603740ec9281006e197c099812d02420014038806306f6087c99f802513aa213c04c86a10d3e0c5424983af02ce11fc1ca83ad15c6027407185b70b1201e40b88e1b051609b470e4079a5de033c2f7866f000e01e4303908d1cfd033e4b092ef1c5606f448c8841019d06f6518828b03790c5603883d4845708ac4ea80b685170a2c0e0891085ef1a845b98ff7045506f618281bc85e3181c01242e38b720e9216dc2f90cd50abe0a3810319b1063e10780d080c3018404b896280c30184460806103a2180413f809b12960c2c87c82db0f0e0f5c2a98a3510121ef40c782ae85b70fbc4ac42d59296256c979809a81530dfc13f403f868601e401f84d90bb2162433080a920a602ec7209315211a39fc1598d7c8177250c45f83011251005e00b80ba8567005c220421b802e086a157c017066505a600b81688527005c5074023802e008a146c01707910a2e00b82da8387005c0e14289802e0caa0d8c017036109fe00b895e804b005c0124271802e169206bc01701ad09be00b829284af005c17b424d802e0c8211cc0170d0108ce00b828a8453005c1444223802e245a109c0170c75083600b861a8417005c5cd41f3802e20aa0f7c01711dd07b600b821283cf005c15741e5802e295a0f1c01725b5066600b8a4e832b005c84d4191802e13b20c1c0170ac905de00b88d882d7005c9744157802e07920a5c0171441047e00b890e8237005c5134109802e273a052c017014901f600b807c820f005c4d940f5802e27f2078c017130503a600b8a2c81ab005c51740d1802e082a066d3c70d9e0b4c28240c588b2051a05bc8f1136902ce26c90630ba602a604b84d901520a1c85f40a9a0c61762048c3e50529020616e8638802f0fe400b40418432045a00dd229213e17d496a40178b0a002404080910036302c00b822303ae07bc00c80b30122006c0208c0b0152005c040822303e205fc07482291386124c91180b713920b341a940b7803a2de42c88020815302a4040804104522112054c091008202a404082230012302c2bf858707e202441ea8017182607c40f7831523e612bc25b8011003206642184081812202dc9a893d9010200240688c0b003902de0408091008202a41f8859281030024062804104520fc4048933104b6020405b80c50082116c0898091003606440a340c5816e0fc404893310bfa0e043288594816f02441068009018a010405b80cd0452096c020808187a60202066c0b70122060c04885fd0b2a0b548cd40b7801202da062c091030502de05b83231816024400d801707aa0f1c1e292bb03ae07640f684c0816f02440c180410452096c605803c812709bc33840918002006a040c45b1991006e2c2905d00120204068801b0122009c01d8093199a311c0108c5b02f602dc114822b07760b8c5a940b79f2a078a049c587012200441f883750102274408f9381035a4cc400d80d120ba00241118527049e0bc411481e3027a4a1497240918b0e088c04083f10122006408d809313a24e0415993310bfa361c270857f152d024e00d808101a2417400480411992008422d822903c610348cd409183b612bc7f9801b010203441f8905d001207cc1ba801719922de4010827f026e)) (q (ReplayFast.packedGroup 6 0x25c50084891296089407a86c126c225e4286806b01ae041a031c0650b5e0c7c028800d13de025c5008489129603d411286c126c225e403180d702d20b9448a4063863e0194028800d13de025c5008489129603d411286c126c225e458389f700d614340b6835700c627644ed86470cee44ac4174063a696169c224402f80ca0c7c11280f5012e2804360816d00624a2c43285c101e6276443f922313f50036032806907de0c7c032800d00620b7407a86c100a227dc22c8553005e03e47ec8357100e1ffc42e80890efa27e40cd90e306c227ec91189d8805f0b74330805108b2089407a85010c72171c01783571372018c9d993a0805f140416e845900360d2a006c06508b20fbc18f894b00ee00bc4e082bb001900be03b802f063e0c341f789f7044a0144032894b0be6001c41a8113219a022428081ff0c7220fc2d787050ebe03cc13d40898be620d40ee9113045e03d43608553044a014412e8fd90766201c3ff870920821dac41f8b712352018c4bc89d90696085c12980e680ef00bc18f830d07de27dc11280f500a201944a58077263a40841ab822f01f248ec4dc850103fe1eec0ae875f0b5e09da03bc02f1296270415d8006805f097c07a86c107de27dc18f822500a201944a582b705ae00348ab885d0802403c1ab923b0f721f348ee89fb276e21944ec400d93820c6c02880f50d8227dc0508553044a218c43089f903360434017800d13b201dc04487670eca1d8c3de81a110060d7c0a9814f234215dc321854307b90226086831b01ea1b044fb855322ea03dc11783a7276e404203bc10d063601444fb80a101ea154c41f87050e061d8c1ae819f044e45d2034c09714010196028806503820c7a032c31f01ea252c4ff807713f2042c2f1816b0a16218c430805113ee022405090e104ba01a40328801100e1f1c40d87090f7a101c30480bf247616bc2dc85bd0b62023c1ad8a010dce1a24392848d076a27ea03bc9ff00a203d4071894b08aa045c400880710361ef403b89c106ce45fc47989f6822f038c4ff894b01ea43841f789f682170fbc071408980a202244fb81d127e9038e0f6894b00a2038c01889ff02d60b2407a886110c60c7c4f7822500d62c1c4fb802303ba081439b8735103e20042b982c90aee0ca434c854f0aa2090430540e393fe27bc04481d100a207b44a5806b01c60d5c08582cf01ea01ac1c287a30f561e9c3e1873b0e1620040609295033a1a6421d89f9252e0774101410b86ae03d40f6894b13821ea403b40e3929602240e8805102d603d458389f726c225e405a81ed0d160f0407189c1263601ac03b88230e76081a071d2bb01c5041e0048ce281fb00249f340f98aa648ec81c8fd881cf148c7e68c970a81038e0ec84c103d64c8a067c00f01fa383a063c1a70c31030e22c8a30816f0294074811b029604240e282c110424b340f340ad801231ca012c601004902a607380a881574d2c0ab40a9821600c204cc92d175644dc0fa4091877e055a046d06b05ca4bfa03bc5e50586142c8744031839601dc4cf81c5020e1b24018892f244e026419a87870e1202440ff850d107e02344d4409180ee267c0e581c5020e1b24018892f244e026419a8785100602442bb4099812e4a1405789968123041c2a989af07de00c403b899f125e489c0e582bf131a2c0c0ee809111ae26a40358097136e4414049c7830e6a080a048c1cb020e00c403b899f244e0afc4c68b0303ba02444b382b7068d0246364855508ee13a40ff874880ef275408381cb125e01dc01889b5043e259c2aa809f0ac2201c3ff870920824f3a03bc1cb0382016446b404b8c8e054418c804b05360a640d087708097191c18c835500ee1dcc14b91a8806324bc0188093009500c608381cb0062267c42b87870f7a02440e58107133e1b2401880a90396041c497899f10ae1e0c3b181c50062026402581070a1607f44da82d710ba02ac4c640a990b20232018c0090061024e08381cb043e0b7c16980b712cd00c64d48107125e14340e580930062267c06886c9038a21645b589af03ba4d2a018c0931352041c497850d0396087c0388967001e339c2aa809f015241741038cc119061ce439a84cd00621c2440080c11fb205d44eb40a9820e26a4497850d1899024e4d480a90395012e08381cb04a2029c05689670aaa024c4cf81c510ae012c3bf904109d207f44974093815a259c0498251014e041c0e5892f00d626a420880c5016f21cc4c640ad843e094404980a7020e072c4cf8857125e01ac4b589a9018a26d2055d1a51361024e0e58107015a267c42b87851006024c4da80ab125e438404640ad820e024c4da86c5015609440e7930b1362178c497850b0c22207c4018255011902ae0e58251014e02a44d440938126001c4d481cb026a029c054c06b125d024e0e5800511ae070408380930a0227544cf80998fa60232049c09313aa267a049c01b020e072c42b87870f7a11641a5809186ae48ec046c3ef135d01e600d80a680ef0704017407193aa2e2a004c01b0011014e1f388f8806f003c159804c804b143c054401f8a4e08442ad401b803e006c6078250803f006c26c8c0f00a601c400f8113222649341e7838c803f006c1728071075600dc607828f036a014c03b81a300f2087c99f81cf013215c4046801b00e20a3c1d58c0f0346) (ReplayFast.packedGroup 6 0x1e0c3c387350efa080405b850b1446279c40e8a2880b7013c22c804901f604c40ec80dd20a600ec02b8137000a019409a803500e6016c85b80770926488c03e405b8032116402d86650926488c236823500fb01f448882c311c501f603e830513a60b0c061407da35e279a039c04f08b2012407d813103b2037401d8057026e001409a8cd700e6032c1d785570926022c86d8235263501ce02480fb20a600ec0398077a1b64b14114407380ae013c09b813500ca31cc633803b01ba197c098804919ae00d422c845501f6414c00284930d5a11740b383c7001a43ec81a869f256612e42c48379073a0edc2db80730cde090c7ee908d1d5a138c7594073857a0dbc1cb81f91c7101a605390f700d207f47888f0f1d1e090c72c40699c2a381c70082431c2d015e027845908aa01240818137000a03b406e81d912c2088c24083ef079e0fb402b90bf21b600344a28223108a3d5a02bc27f0902124c9da8057043e247c4b188c1128a272c17140658752013a028c19119220872027c00500a20344024804f004a025c2498157016a0efc9a583af124a00ec24b4057801a09fc924809b0d922304297894480a3013c0128115064d013e02780710526012400290db13aa124c50988ff051a003c182922313c1013e14980d1001a001402781d1012e096c982828d15922842027c2930d92120402480ed000a2d2c24985572446053416688ff13361b6a024c05700a2001441d804f009213d427e84f100ca0fa4132406588b60db40ab40578722013a028c131000a1862027c031000a04dc0988135009e0dec22a84591076015c028803b20620374829865f216e4bbc1f780c7041e087c03189372712029c4768813165a033a031c961001a04a42df82d480af0e74027c04f00a304c409b8005107600ec06e86190cbe086402b81bf21a9013e027805101560342028c9d50049013e06e903100a204dc09a8005216e034499f89d523b22414027857480a340c409a8137043e42dc002803b00a20bcc0b281af01b63e12028c0310a7e117c027d255001d01261f492d680870a3c01840258086012403181d1004a00341658bb9009e25ac052404f801a07441658bb90f061cd403940258092018c021804f001a00940e8827f06f6014416380311716003c8ff838b262d01460b7826a809f013c1bd8049001a018c02180251716003c4b1830b1181013e2d7837b0092003403181d1008600945c5804f001e2dcc00682c700620adc8ff92d3262d013e0288bb8809301241118063008600941bd8b8b001e013c19d82d305b2264c034806d0b5e0192036c031008a4b149e3850480d30dec5c5804300c60124012800f009e0b4c16c899300620cec09b80690b5e09a496282811d7501a602180490446013c1698064809f0dec5c58043004a003c024822300c601a2024c00906f62e2c0218025001e013c018807700c6012403580a705a601b4471811f043e4da4466406d80ee0dec021802500c6013c0188b8b001e012403580a705a60cec0e7830d00da042406a821f030a31c4078406d86f6010c012806300ee013c0188b8b001e01240e0830d0d8a4d84036821f130d01b65c5800f00620c0410f897301664f1a024c0a500da087c362830d0602034c024817d278e0cf42d780830bca1bb440c404f80ee018c021802506f62e2c86d82d9032a3c3c650806b043e003c02780a501a601242aa8667060a021c0be81a50105013e027813b00fa19bc0e4407786f60adc0c5804300ee0b240188081020603ec86d8009056e073c1bd812508b6022414290208113018c1bd8b8b043e019e0ab8ed90356019c0f88f5b096e12e44e184af01220f0c84f843080cf04740b380668103010c03b82c90062002415b837b03ae0ddc0ab407784460dec15b8063008600945c5800f00d34cfc4c989630b7223040328305034a2512032c27f004a24ec10f85e51242182493d934c80c701641bd8005005a0024156404392c20dec5c5804301d20dfc031891100ca2584074837f06f608b44c280bd10f221ec2aa806b0382451c0608fc90d1a1b04382870314621e9c82087cb070e0e143478215099a13ac0f0853502ae0f5c6d291b70b121fcc3cc8ff506ca477c21987db1452024413c4065801e03a4488848102f208b44c280bd1f924d8433986bd14621a1c32890a880c7010c02c80d0808703a41bd806500c6087c0558961001a489c021837f03ba211405e8911071601ac4f3809315b5019610f800d038a02f2031c37f12c2018c10f806480c71b2419b87d30f0602f450d873500d645a49a5405184fe495c4b040018cc20254002802d0016003c0378001060646c42eb820b02be062432a8208808700340948031056e03f2017c00100610036032831f001a252c07a89ef0a1a01440358225012e28043608b0713ee4d844bc8063008600bc14e856f0101018e02889ef012e280407a822500c60d5c345826f076627ec87e87cf0fa21f1c383880301823f640ce869910ba4a844fc406380a2025c500822501ea0e143d187ab0f4e1f0c385880101823f640ce86990876115c4fc4043805e0c7c0328051001a27bc04b8a010912252c11280f50d822c1c4fb936112f215a4035850d02da16bc03185110c56185c31f804306ae0e143d2880f20d2276c9a582471385010e031804300ca0c7c028800d13de))) (q (q (ReplayFast.packedGroup 6 0x9cc8f5806583fa314a019c03303fa3824712402380f60344037802307620224829904d007612bc03284b501422d02032c08920a603b403783b100f6008c068800d005e097c15b82e100ca048c04f408980de0ec403d802f04be022401180d1221a08cc4238567096a380c7f984d900220dac1bc408980de0344017825f05c244348328113225202d41a881612345019615b802f00f60344055825f258a23b4329806480a700bc12f805306720224039c21f00e50226017805306760ce4037825f05be028c3579073147e097c2b1818080a7014c068807b005e048c037802320a6413401d83b1095e022425a822901430464813408981da0344006825f056e0b84044809f813e021c11782748113034415b80ab0d124c342d78089014102ae006825f06120c1c96e81e304b21134285934b246a2422029c0d100f600bc12f910d108e02ac058862500de08cc7f984d907621aac008857900a502d617c86ab046502c62d79065005e097c2eb80a1856e00340e881e70f061d7c12f9143210221bc117827702ee266405082fa815701bc0c0407b805e097c055807b016a04f412f821b01a23da410c82a305560aa40f481ab0162097c024806f062603441bd80b70cc242fc47693ed22c202e423981a88173397c41b40b78362124c23782fc816314b4663407b80de02dc017825f076201ec05840b780de0ec44e1901b00de0ec48678dc51c860404017825f0156003405b80b90c4a0dca05cc09713be457205bc06f005e097c83282f311da457429682710ac502ae055802f04be02d616986b4815701bc017825f01560124049862b012e02d2049c25f00de012405b81bb016623b404940b784be1a2405aca15032d02ae03783b11386406c03783b113860b5c03783b1219e01ec27e802f04be02ac058c03b025e10da055c06f0762060412f91550b3e2da43c540a5a19e0ae2050c6c50171027e89480b10359026e73b852d079e0ba42fb40938cda0132047c19900be0792046c2df004902260d78232810f0cbc91881c280ef009412d4055843e004a025c0d1007f00fc009896300960b4c030811305a609fc360809b013e01644608555039e0c740d29035128a1a8402a82b103ba08bc347916f2351012e04d827f12c6016446086c10382027c2aa81cf1276012c16c808712ba488c4a290ef02a201da043c27f0d82026c0e0809f0aaa19140a98077a296006c985895a809724ec04d827f12c60164460809f0aaa00c44c9804b13aa258403b864512ba4edc0b1815880ef179413f89630d82155418e819f105241f49119332809700c449d827f12c61b0404d81c1128a43bc935804b22f604544ad403f80b24cfc86d82d3118200fc4ae8651091a415201fc09b038224ec0188531128a03949e34019800e0124295401381a201640e7801304ae0b640128019007e04cc09b897b00e701bc06382a70c3100fe068801300e6095c16c803100b22334079804d060202cc4b9401f8cf60b6455d80250676073c02c800914a60dcc0598a3f01460044355848d20e2007c01f923c80e7034400982d900620b4c0398077201e27b203bc06f27f501ce009806f1242004c09f801901a20b640188257004a0cec16981cf00b21ad41ac863d0b4e011403b845500e60fbc126407792fa142c14940738826422c2c58f83052a0fbc043401980262694004801304ae066417282d101a2073c00c910d0146126200cc01301a20b64818401381a2073c02c933f00e60b44172807713aa066481a869f011200241578147207e004c00c909305ce31ba044c0d100e6275444e408385ca02a489a90a305b501de03982e501a2073c0308077009202a4004814124f227540cc407781a201cc03b89d5073101de0e6807380e601dc04180d1039e062c00d81470292417401d86271a420a7a041c0d113aa020a043c96d12fe232c07f89708107020c012897a81070124068933f039e24841d58cc7214602a4294900f20ba447203bc00900ee034499f80591242075c687808323222d7454983af119a124c859839b12aa07fc74a4083a0a60a1403480ad18ce00d429a926f1fda1fcc3ab808186de07fc0fc8e4880ef03440e789d5004a01cc99f8921236a07c429484b920be428c02b892d12f601d69859093073a301460c81ff069d01ce06881cf0226018481a86a105620024142841080c30184004841080c3012480d807500b20c3a02fc07305a20eb41d483d90a3a44ec02f903105d6006411f904280bf27541d683a90a3a01cc131808d01a2417c17c8061072615340ee82e50c6e017c006809707b203b428090310076125c97d80770d860cd43c187870e6a1c7410082bf11c64eb44dd4077a5f60b4448980ed16fa3ccc24085d50d7a274c07589e880e70b941d4863713aa0eb4827823280cb46b4119405f800a0f6202dceb91e7a3eb47d582431cf900e601c802480af019402781350092001409b80570076414c06e81d901f6115422c805b014e01a40ee80cb0aae01cc249845d2446059c235846d00be08d403b821f03e2137404080831cba396c72a8e4d1cb2391c262866f068a07545d2408381060af41cb8ef481070dec1ce8efd1c8e19bc12183491d150206769800f1a3a394476a8e891d963b1c2c68eb680ef034410789db1ca2439476440738902123486d8b73217e00340e890bd03ce) (ReplayFast.packedGroup 6 0x4038818f080630ac8868012800300041d6800105ca002c00180630001000e00380010006002c00f83a9039e4c2c04782d1030e0f3c110400b800600040478007000600040e78411206a1a7c041400780020eb4000800300be08e400380630306063c5ae8032800f000c000805f0472060c119818f0061000e00189d500020ea40008003005e2efc1338c2b03060cec19c805507de010403d89ec800700041d68001185600040058001005e2efc008800304ce18c416882d7221a419403380b501164572001c0010752443411c81830465000600480010006006c00381cf0092413c06c905f15e200ec03983690761000e00d8043000e000400d81cf006e015401f90350d42000c41a802b00d200d404080ad18ce19bc12189d303be382c0ff8c688007001c00081cf206a1a8402a803f003600ac0268003009612e482f805700e9006e0038059003600e40038055000201840e7814721462d7499f814100da043c0548bb300de195c17c40398012001c02a800113aa073c0a390a3006e4d2401c803f206a012c088869f0046343c02d8a9300fe0e7403c807d006901e61bd80790a564e2487b937b02f6210202ec05d082e430a003c00708b2001431c9053000e001400480c480cf2bc4821403f841e00fa030c25f041e0182028c20f00cd004e02880128093097c024408b84be0272018c0131d0200c2044c25f0899021e21a801280f7097c152407384be189a037c25f0c0901b612f8cc680cb0e2c018406384be40c202ec2910061016e636803080a7097c9e2404da17a00c2025c20f0a51011e9d08030808b097c12c4041841e093a01cd191006100de86d803080670874009402d850e00c2015c2850061009e07d80308047075c018401f820600c200ccd1d00523474728800f1da63b1493784c523f1001e0038019002e00c200cc00500320eac00381d901a23a0400f812501ba155c4228f9b2502022c903401f800a00641d580d11d020764003801f108e092c422401f80320eac00290a301a23a040eb81d9000e211408992bb03d2092405480270131006600c80090762001482f814708c2001c00b8031050a03ec1b480a500ba211200cc0050012417c0a3814520ba0a1482984db07a60f3434484790646016a003c0070062001400d8095003e115400c800d03a2079c03180f3023e25ac488401f800e001400d8095028e007c2308421020a037c9b9401fa0ba001e003800500360254006801f03a2079c011905300ae0554344896301aa25ac518402781360e32011c0050036029c295802b000e007c22a80d1041e02541c880230b5e02cc14380271a3a39447698ec51d8e3a240e98341008d009e00681d103ce1e0c40d8d3702d646640a5896b262d008e054815b1091007e0eb8005003603447408095028e417c1d880fb20a60a141b482f3014a007a003c39d000a001a00fc23300d24b149248170802f04a400640058012005c0468004802f005c02c8004802f00bc12f800505a61ad400b80970676000410f801f009204ac013802308b600b40dd84d9048a456c10683e708a100b6169809704be4b149e3806d046e033405d82b300ca358a00fc005005e097c16986b5002e025c330800100de0a4c19d801f01da414c82688df278e12cc84f8f330176390401681ef0a160c044f1402d86e23dc466e93211cfd007e002802f04be0b4c35a8017012e01bc000833920ca44348408053004602ec00f89ec804f025c51f4023812e00da00bc00505be00bc000800506720cec037825f002e009c02485d700464db41598905001d009e002867b005e0004037825f004e00ec0778105120a0322013ca130942457200bca1304be005c024867b04be0f540ab809107ca0f8c29282a505da355c18681ee802f097c2eb825f03020f540ab83e50c31001600b8001005e097c15b802d0526001489e82d7015e003450989ad24621e0c3af85c104ee278411889c6800b005c0168001005e001400681f3001e0c244288a128047175c0dc4017800200bc12f80170092048c09780230072332401d817280470004017825f056e00cc00b812f005e097c18880ed0002008c829803b01ba186406882e116e60102011c25f200e0adc956827d0ebe00343c18086802f00040178c0b004e009412b82d7002e115c31584350d8d005e8868cc9002e008a013c001005e097c15b800d008a025c0134045801a074412f81f3001e183c29d4033812e0034013d007010e1e0c3af8a130b820bbc47f4023938608ca000c00900460164017825f00661154011830302be01240e39197082a42c47ca91b1155e11640c9806f06f60e44031804504663e141e78887004e2f84000804a808b01bc12f80490436040412281a8806707dc011c0450676008c017825f08b200cc26c821f07de084a025ce230172474a019c02f00460114025806f04be012403d803302b60d62025c21f00950116017802300f601bc068845904be11540248063008a056c1418358808b116412f845500c604ac1078f6900920ad435086a90d620bd40db809311da0c4c02283cf009a458472f91f527da2b64079906c80a703847c7402380460ce4029802f04be01ca029c02305be008c029807b005e01bc1d8833b0672097c88682d30146050c3579073054a087c02580330ac6121c7f7852c806701140198237057a)) (q (ReplayFast.packedGroup 4 0x552005c001000a00945c580090006001c053818f181600641058f0f1a4e003c72c40058012000c04a8007014e000404b89d5031e001450980110062302c0099325003100164ea818f001a025c0048003012a001c0538001002a2bc40058005011201ac022401593aa063c0038009000600040188c0b00260074043845724a100465788009014e00340c78317061234747698e5100323b142808063010a14aa007c009014e00a493787450dfe1e5436e8ee107a649c478440078012000c0008095000e2bc40058011004a005c99f805500c2003c02982c910ed004604b89d5001a063c1628089000a254a005c4d505ca07946488bbf00c62e5c05480151765001e0048003012a0004011800700162e2c03b933f031601540e790350d42254c008855d064e009c092805080230024208802b0099003e105800e8017001c0048003012a00044ea8097001a063c018801312a6284c15f803511c2019416640078002002401289d5031e302c0018031002600140068097012a002c15f80110036488c2d38323000d006e473830b05fe2372008c001001200944ea818f1816000c018801321b200ac016804708ae0172005c001001200940c78c0b000a025c00180952492239491185a7000f124c8ab808700790016972802108ae021a001c009000a) (ReplayFast.packedGroup 0 0xa009400080090006001c005933f0316284c2ae9053009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29333 : (runProg 6 (evenMask 217) (s29333,get4 s29333 0) p29333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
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
  intro h42 h44 h48 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5749 u48 48) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2083,(R Z6668 u118 118),Z2083,Z2083⟩,⟨Z3071,(R Z7295 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z200 1),Z4753,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,(R (R Z6059 u70 70) u94 94),Z1317,Z1317⟩,⟨Z2348,(R (R Z6788 u44 44) u85 85),Z2348,Z2348⟩,⟨(R Z3224 u118 118),(R (R (R Z7481 u44 44) u85 85) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z497 76),Z5154,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1506,(R Z6250 u94 94),Z1506,Z1506⟩,⟨Z2647,(R (R Z6899 u70 70) u118 118),Z2647,Z2647⟩,⟨Z3380,(R Z7678 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z691,(R (R Z5484 u48 48) u112 112),Z691,Z691⟩,⟨Z1828,(R Z6495 u94 94),Z1828,Z1828⟩,⟨(R u104 Z2902 104),(R Z7079 u85 85),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3615,(R Z7768 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5857 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2143 42),Z6691,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3108,(R Z7350 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4845 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R (R Z6094 u70 70) u118 118),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z6826,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z7591,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6306 u85 85) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2685,(R Z6973 u70 70),Z2685,Z2685⟩,⟨Z3460,(R (R Z7695 u94 94) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z5539,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1857 104),Z6534,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2947 113),Z7109,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3651,(R Z7836 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3934,Z88,Z88⟩,⟨Z1259,(R Z5970 u85 85),Z1259,Z1259⟩,⟨Z2219,(R Z6719 u70 70),Z2219,Z2219⟩,⟨(R u63 Z3125 63),(R (R Z7390 u44 44) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5069 u48 48) u84 84) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R Z6125 u94 94),Z1401,Z1401⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6845,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3266 63),Z7631,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5247 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6404,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7000 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3521,(R (R (R Z7725 u44 44) u94 94) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5604 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),(R Z6563 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u42 Z2984 42),Z7128,(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3713⟩⟩,⟨⟨⟨Z139,(R (R Z4537 u48 48) u112 112),Z139,Z139⟩,⟨Z1289,(R Z6022 u118 118),Z1289,Z1289⟩,⟨Z2304,Z6745,Z2304,Z2304⟩,⟨Z3177,(R (R (R Z7439 u44 44) u85 85) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z5117,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1442 u84 84),Z6155,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2596 49),(R Z6877 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3322,Z7649,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,(R Z6450 u94 94),Z1788,Z1788⟩,⟨(R u127 Z2846 127),(R (R Z7036 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3572,(R Z7746 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z923,(R (R Z5668 u48 48) u112 112),Z923,Z923⟩,⟨(R u104 Z2004 104),Z6600,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3019 63),(R Z7150 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1044 u22 22),(R (R Z5764 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2095,(R Z6675 u44 44),Z2095,Z2095⟩,⟨(R Z3092 u44 44),(R Z7321 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4764 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,(R Z6064 u70 70),Z1324,Z1324⟩,⟨(R u42 Z2367 42),Z6808,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7567 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z5171,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1513,Z6260,Z1513,Z1513⟩,⟨Z2664,(R Z6922 u70 70),Z2664,Z2664⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩,⟨⟨Z710,Z5509,Z710,Z710⟩,⟨(R u104 Z1845 104),(R Z6512 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2912,(R Z7096 u94 94),Z2912,Z2912⟩,⟨Z3619,(R (R Z7789 u44 44) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5864 u48 48) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2153 42),Z6699,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3112,Z7356,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),Z4858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R Z6099 u70 70),Z1375,Z1375⟩,⟨(R u49 Z2521 49),(R Z6830 u94 94),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),(R Z7595 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z5225 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1618,(R Z6312 u85 85),Z1618,Z1618⟩,⟨(R Z2695 u84 84),(R (R Z6982 u70 70) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3467,(R Z7702 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5547 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1861 104),Z6540,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2956 113),Z7115,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3656,(R Z7843 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4212 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1264,(R Z5988 u94 94),Z1264,Z1264⟩,⟨Z2236,(R (R Z6726 u44 44) u70 70),Z2236,Z2236⟩,⟨(R u63 Z3137 63),Z7396,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z408 1),Z5090,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,⟨(R u49 Z2544 49),(R Z6851 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R Z7635 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z5258 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6411,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7015 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3536,(R Z7729 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),Z5615,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1907 102),Z6568,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2998,Z7133,Z2998,Z2998⟩,Z3722⟩⟩,⟨⟨⟨Z153,(R (R Z4575 u48 48) u112 112),Z153,Z153⟩,⟨Z1295,Z6027,Z1295,Z1295⟩,⟨Z2327,Z6766,Z2327,Z2327⟩,⟨Z3188,(R Z7445 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z452 65),Z5127,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,Z6160,Z1455,Z1455⟩,⟨(R u49 Z2609 49),Z6882,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R Z7655 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z5428,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,Z6456,Z1798,Z1798⟩,⟨(R u127 Z2852 127),Z7062,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,Z7756,Z3579,Z3579⟩⟩,⟨⟨Z960,(R (R Z5704 u48 48) u112 112),Z960,Z960⟩,⟨(R u104 Z2010 104),Z6615,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3031 63),Z7160,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R (R Z5784 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2128,(R (R Z6681 u44 44) u118 118),Z2128,Z2128⟩,⟨(R Z3096 u44 44),Z7333,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z258,(R Z4782 u84 84),Z258,Z258⟩,⟨(R Z1337 u94 94),(R Z6080 u70 70),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 Z2394 102),Z6817,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5188 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1525 u22 22),Z6282,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2668,(R (R Z6943 u70 70) u85 85),Z2668,Z2668⟩,⟨Z3415,Z7686,Z3415,Z3415⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5520,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z1849 104),(R Z6521 u94 94),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2927 49),Z7101,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3635,(R Z7796 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R (R Z5871 u48 48) u112 112),Z1236,Z1236⟩,⟨(R (R u42 Z2157 42) u44 44),Z6706,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3117,Z7361,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4898 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R Z6110 u85 85),Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z6835 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7604,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z5232 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1628 u24 24),(R (R Z6330 u44 44) u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2699 u84 84),(R (R Z6991 u70 70) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3505,(R Z7711 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5573 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1868,(R Z6551 u44 44),Z1868,Z1868⟩,⟨(R u42 Z2968 42),(R Z7119 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3665,(R Z7847 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4248 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,Z5994,Z1273,Z1273⟩,⟨Z2241,(R Z6733 u85 85),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z7423 u85 85) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),Z5103,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,Z6136,Z1424,Z1424⟩,⟨(R u113 Z2569 113),Z6862,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R Z7640 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5267 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6430 u44 44),Z1712,Z1712⟩,⟨(R u63 Z2811 63),(R (R Z7028 u44 44) u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3543,Z7733,Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5648 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1955 102),(R Z6584 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3009,Z7137,Z3009,Z3009⟩,Z3738⟩⟩,⟨⟨⟨Z164,Z4676,Z164,Z164⟩,⟨Z1304,(R Z6032 u70 70),Z1304,Z1304⟩,⟨Z2338,Z6776,Z2338,Z2338⟩,⟨Z3196,(R Z7450 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u42 Z469 42),Z5136,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1492,(R Z6164 u118 118),Z1492,Z1492⟩,⟨(R u113 Z2623 113),(R Z6889 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z7662 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z679,Z5444,Z679,Z679⟩,⟨Z1812,(R Z6476 u44 44),Z1812,Z1812⟩,⟨Z2870,(R Z7069 u85 85),Z2870,Z2870⟩,⟨Z3595,(R Z7760 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5714,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6627,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3050 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),(R (R Z5828 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R Z6686 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3101,(R Z7343 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4825,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1345,(R Z6087 u70 70),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6821,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7585 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5192,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6291,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R Z6968 u70 70),Z2678,Z2678⟩,⟨Z3452,(R Z7691 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),Z5529,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1853,(R Z6529 u94 94),Z1853,Z1853⟩,⟨Z2935,(R Z7105 u118 118),Z2935,Z2935⟩,⟨Z3642,(R Z7811 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1251,(R Z5955 u70 70),Z1251,Z1251⟩,⟨(R Z2212 u44 44),(R Z6712 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3121,Z7376,Z3121,Z3121⟩⟩,⟨⟨Z353,(R Z5060 u84 84),Z353,Z353⟩,⟨Z1395,Z6119,Z1395,Z1395⟩,⟨(R u113 Z2531 113),Z6840,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z7623 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5237 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u88 Z1649 88),(R (R Z6342 u85 85) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2718 49),(R (R Z6996 u44 44) u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3514,(R (R Z7721 u94 94) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z753 79),Z5587,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z6558,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u42 Z2977 42),(R Z7124 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3682,(R Z7851 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1285 u81 81),(R Z6011 u44 44),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u76 Z2288 76),Z6738,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3164 127),(R Z7431 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1432 76),Z6148,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6873,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,(R Z6442 u118 118),Z1770,Z1770⟩,⟨(R u127 Z2834 127),(R (R Z7032 u70 70) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3561,(R Z7739 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z5659 u48 48) u112 112),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1989,Z6591,Z1989,Z1989⟩,⟨(R Z3015 u106 106),(R Z7143 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4713 u48 48) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1311,(R Z6050 u70 70),Z1311,Z1311⟩,⟨Z2343,(R (R Z6782 u85 85) u94 94),Z2343,Z2343⟩,⟨Z3202,(R Z7467 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z486 76),Z5145,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6168,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2634 113),(R Z6895 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z7674,Z3372,Z3372⟩⟩,⟨⟨Z687,(R (R Z5460 u48 48) u112 112),Z687,Z687⟩,⟨Z1817,Z6490,Z1817,Z1817⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7073 u85 85),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3603,(R Z7764 u118 118),Z3603,Z3603⟩⟩,⟨⟨Z978,(R (R Z5739 u48 48) u112 112),Z978,Z978⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6659,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3061 127),Z7169,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z993 u18 18) u24 24),Z5750,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u42 Z2084 42),Z6670,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3073,(R (R Z7296 u85 85) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z201 1),Z4754,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R (R Z6060 u70 70) u94 94),Z1318,Z1318⟩,⟨(R u42 Z2354 42),(R Z6790 u85 85),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7482 u44 44) u85 85),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z499 76),Z5155,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1507,Z6254,Z1507,Z1507⟩,⟨Z2652,(R Z6900 u70 70),Z2652,Z2652⟩,⟨Z3392,(R Z7679 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z694,(R (R Z5503 u48 48) u112 112),Z694,Z694⟩,⟨Z1834,(R Z6496 u94 94),Z1834,Z1834⟩,⟨(R u88 Z2903 88),(R (R Z7080 u85 85) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3616,Z7786,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5858 u48 48) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2144 42),Z6692,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3109,(R (R Z7351 u94 94) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z315 15),Z4847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1369,(R (R Z6095 u70 70) u118 118),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6827 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z7592 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5222 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6308 u85 85) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R (R Z6977 u44 44) u70 70),Z2687,Z2687⟩,⟨Z3462,(R Z7696 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),Z5541,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1858,Z6535,Z1858,Z1858⟩,⟨(R u113 Z2952 113),Z7112,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3652,Z7837,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4036 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1260,Z5978,Z1260,Z1260⟩,⟨Z2223,(R (R Z6720 u70 70) u94 94),Z2223,Z2223⟩,⟨(R u63 Z3126 63),(R Z7391 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5070 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1403,(R Z6126 u94 94),Z1403,Z1403⟩,⟨Z2541,(R Z6846 u118 118),Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R Z7632 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z5248 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6406 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,(R (R Z7004 u44 44) u70 70),Z2764,Z2764⟩,⟨Z3522,(R (R Z7726 u44 44) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z761 15),Z5606,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),(R Z6564 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2987,Z7129,Z2987,Z2987⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R (R Z4539 u48 48) u112 112),Z141,Z141⟩,⟨Z1291,(R Z6023 u118 118),Z1291,Z1291⟩,⟨Z2318,(R Z6746 u118 118),Z2318,Z2318⟩,⟨Z3182,(R (R Z7441 u85 85) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5123 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6156,Z1447,Z1447⟩,⟨(R u49 Z2597 49),Z6878,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z7650 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,(R Z6452 u94 94),Z1789,Z1789⟩,⟨(R u127 Z2847 127),Z7055,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,Z7747,Z3575,Z3575⟩⟩,⟨⟨Z924,Z5670,Z924,Z924⟩,⟨(R u104 Z2006 104),Z6607,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),Z7151,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),(R (R Z5775 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,(R Z6676 u44 44),Z2099,Z2099⟩,⟨Z3093,Z7329,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z238 65),Z4765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1328 82),(R Z6067 u70 70),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6809,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7568,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5179 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,Z6272,Z1516,Z1516⟩,⟨Z2665,(R Z6923 u70 70),Z2665,Z2665⟩,⟨Z3399,(R Z7683 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5510,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1846,(R (R Z6514 u44 44) u94 94),Z1846,Z1846⟩,⟨(R u49 Z2920 49),Z7097,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3620,Z7791,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5865 u48 48) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2154 42),Z6700,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3113,(R Z7357 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4864 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z6100 u70 70),Z1376,Z1376⟩,⟨(R u49 Z2522 49),(R Z6831 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),Z7596,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z5227 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1619,(R Z6314 u85 85),Z1619,Z1619⟩,⟨(R Z2696 u84 84),(R (R (R Z6987 u44 44) u70 70) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3498,(R Z7704 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),Z5548,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1862 104),Z6546,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2958 113),(R Z7116 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3660,(R (R Z7844 u44 44) u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4215 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1265,Z5990,Z1265,Z1265⟩,⟨Z2237,(R Z6727 u70 70),Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R Z7397 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z5092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z6131,Z1412,Z1412⟩,⟨(R u49 Z2546 49),Z6852,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z7637 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7022 u44 44) u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3538,(R (R Z7730 u94 94) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5639 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z6571,Z1923,Z1923⟩,⟨Z3002,Z7134,Z3002,Z3002⟩,Z3733⟩⟩,⟨⟨⟨Z160,(R (R Z4576 u48 48) u112 112),Z160,Z160⟩,⟨Z1298,Z6028,Z1298,Z1298⟩,⟨Z2328,(R Z6768 u94 94),Z2328,Z2328⟩,⟨Z3190,(R Z7447 u85 85),Z3190,Z3190⟩⟩,⟨⟨Z455,Z5128,Z455,Z455⟩,⟨Z1464,(R Z6161 u118 118),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R Z6883 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩,⟨⟨Z669,Z5431,Z669,Z669⟩,⟨Z1799,Z6472,Z1799,Z1799⟩,⟨Z2855,(R Z7063 u44 44),Z2855,Z2855⟩,⟨Z3589,(R Z7757 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z961,Z5706,Z961,Z961⟩,⟨(R u104 Z2013 104),Z6619,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R (R Z5785 u48 48) u112 112),Z1142,Z1142⟩,⟨(R Z2130 u106 106),(R (R Z6682 u44 44) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),(R Z7338 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4809 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1341,(R (R Z6082 u44 44) u70 70),Z1341,Z1341⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6818 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z7578 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5189 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1526 u22 22),(R Z6286 u118 118),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2669,(R (R Z6945 u70 70) u85 85),Z2669,Z2669⟩,⟨Z3417,(R Z7687 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5521,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1850 104),(R Z6522 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2929 49),(R Z7102 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3637,(R Z7803 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1239,Z5872,Z1239,Z1239⟩,⟨Z2189,Z6707,Z2189,Z2189⟩,⟨Z3118,(R Z7365 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4899 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R Z6111 u85 85),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z6836 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7609,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5234 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1629,(R Z6334 u85 85),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z6992 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R (R Z7718 u44 44) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5581 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z6552 u44 44),Z1871,Z1871⟩,⟨Z2969,(R Z7120 u94 94),Z2969,Z2969⟩,⟨Z3668,(R (R Z7848 u44 44) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4356 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,Z6000,Z1274,Z1274⟩,⟨Z2276,Z6735,Z2276,Z2276⟩,⟨(R u127 Z3154 127),(R Z7424 u85 85),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),Z5104,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1426 76),Z6139,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2570 113),(R Z6869 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5273 u48 48) u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u38 38),Z6434,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,Z7735,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5649 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6587,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3012 u106 106),(R Z7140 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3739⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4680 u48 48) u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1307,(R Z6038 u70 70),Z1307,Z1307⟩,⟨Z2339,(R Z6777 u118 118),Z2339,Z2339⟩,⟨Z3197,(R (R Z7451 u85 85) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u42 Z478 42),Z5137,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6165,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2624 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z7664,Z3353,Z3353⟩⟩,⟨⟨Z682,(R (R Z5450 u48 48) u112 112),Z682,Z682⟩,⟨Z1813,Z6482,Z1813,Z1813⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7070 u85 85),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3596,(R (R Z7761 u44 44) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5715,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6628,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7166 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),(R (R Z5833 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z6687 u44 44),Z2135,Z2135⟩,⟨Z3105,(R Z7344 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4834 u48 48) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1351,(R Z6088 u70 70),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6823,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7587 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5208 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2679,(R Z6970 u70 70),Z2679,Z2679⟩,⟨Z3455,(R (R Z7692 u44 44) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z731 15),Z5531,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1854,(R Z6530 u94 94),Z1854,Z1854⟩,⟨(R u113 Z2940 113),Z7106,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3644,(R Z7817 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3883,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1254,Z5958,Z1254,Z1254⟩,⟨(R Z2214 u44 44),(R Z6713 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3122,Z7387,Z3122,Z3122⟩⟩,⟨⟨Z354,(R Z5061 u84 84),Z354,Z354⟩,⟨Z1396,Z6120,Z1396,Z1396⟩,⟨(R u113 Z2532 113),Z6842,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z7624 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u88 Z1650 88),(R Z6346 u85 85),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),(R Z6997 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3515,(R Z7722 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5594 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6559,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2978,(R Z7125 u94 94),Z2978,Z2978⟩,⟨Z3683,(R Z7852 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4456 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1286 u81 81),Z6015,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6739,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z7432 u85 85) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,(R Z6150 u44 44),Z1433,Z1433⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6874 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,Z7646,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,(R Z6444 u118 118),Z1782,Z1782⟩,⟨(R u127 Z2837 127),(R Z7033 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3563,Z7740,Z3563,Z3563⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5660,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1990,(R Z6595 u118 118),Z1990,Z1990⟩,⟨(R Z3016 u106 106),Z7144,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4715 u48 48) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1313 u18 18),(R Z6052 u70 70),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2344,(R Z6783 u85 85),Z2344,Z2344⟩,⟨Z3203,(R Z7478 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z488 76),Z5146,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1501,(R Z6234 u85 85),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R (R Z6896 u44 44) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z7675,Z3375,Z3375⟩⟩,⟨⟨Z688,(R (R Z5469 u48 48) u112 112),Z688,Z688⟩,⟨Z1818,Z6491,Z1818,Z1818⟩,⟨(R u104 Z2891 104),(R Z7074 u85 85),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3604,Z7765,Z3604,Z3604⟩⟩,⟨⟨Z979,(R (R Z5743 u48 48) u112 112),Z979,Z979⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6660,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7170 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z995 u24 24),Z5751,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u42 Z2086 42),Z6672,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3082,(R Z7304 u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z211 1),Z4756,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1322 82),(R Z6062 u70 70),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u42 Z2355 42),Z6806,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3226 u94 94),(R Z7485 u85 85),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z5156,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1510,Z6255,Z1510,Z1510⟩,⟨Z2655,(R Z6920 u70 70),Z2655,Z2655⟩,⟨Z3394,(R (R Z7680 u44 44) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z695,(R (R Z5504 u48 48) u112 112),Z695,Z695⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6498 u94 94),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7081 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3617,(R Z7787 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3866,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1218 88),(R (R Z5859 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2145 42),(R Z6695 u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3110,(R Z7352 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z318 15),Z4848,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,(R (R Z6096 u70 70) u118 118),Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z7593,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5223 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6310 u85 85),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2690,(R Z6978 u70 70),Z2690,Z2690⟩,⟨Z3463,(R Z7697 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),Z5545,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1859,Z6536,Z1859,Z1859⟩,⟨(R u113 Z2953 113),(R Z7113 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3653,Z7839,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1261,Z5982,Z1261,Z1261⟩,⟨Z2229,(R Z6721 u70 70),Z2229,Z2229⟩,⟨(R u63 Z3127 63),Z7392,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5071 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1405,(R Z6127 u94 94),Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z6847,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z7633 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6408 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2774 u38 38),(R Z7006 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,(R Z7727 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),Z5607,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z6566,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2992,Z7131,Z2992,Z2992⟩,Z3718⟩⟩,⟨⟨⟨Z147,(R (R Z4540 u48 48) u112 112),Z147,Z147⟩,⟨Z1292,(R Z6024 u118 118),Z1292,Z1292⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,⟨Z3184,(R (R Z7443 u85 85) u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6158,Z1452,Z1452⟩,⟨(R u49 Z2598 49),Z6880,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z7651,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),(R Z5312 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,Z6454,Z1791,Z1791⟩,⟨(R u127 Z2849 127),(R Z7057 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3577,(R Z7754 u44 44),Z3577,Z3577⟩⟩,⟨⟨Z940,Z5671,Z940,Z940⟩,⟨(R u104 Z2007 104),Z6608,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),(R Z7158 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R (R Z5779 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2102,(R Z6679 u44 44),Z2102,Z2102⟩,⟨(R Z3094 u44 44),Z7331,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4767,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1329 82),(R Z6071 u70 70),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u102 Z2382 102),Z6812,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R Z7573 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5183 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R Z6276 u44 44),Z1519,Z1519⟩,⟨Z2666,(R Z6928 u70 70),Z2666,Z2666⟩,⟨Z3403,Z7684,Z3403,Z3403⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5517 u48 48) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1847,(R (R Z6515 u44 44) u94 94),Z1847,Z1847⟩,⟨(R u49 Z2921 49),Z7098,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3632,(R Z7794 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5869 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2155 42),(R Z6702 u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3114,Z7359,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4890 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z6106,Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z6833 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7597,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5229 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1622,(R Z6318 u85 85),Z1622,Z1622⟩,⟨(R Z2697 u84 84),(R (R Z6989 u70 70) u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3500,(R Z7706 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),Z5550,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1863 104),Z6547,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2961,Z7117,Z2961,Z2961⟩,⟨Z3661,(R Z7845 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4216 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,Z5991,Z1267,Z1267⟩,⟨Z2238,(R Z6728 u70 70),Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R Z7411 u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5098 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1421,Z6132,Z1421,Z1421⟩,⟨(R u49 Z2547 49),(R Z6854 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R (R Z7638 u44 44) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R Z5265 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7026 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3539,(R Z7731 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5643 u48 48) u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6580,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3004,(R Z7135 u118 118),Z3004,Z3004⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4580,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1300,(R Z6030 u70 70),Z1300,Z1300⟩,⟨Z2330,(R Z6774 u44 44),Z2330,Z2330⟩,⟨Z3194,(R (R Z7448 u44 44) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z459,(R (R Z5134 u48 48) u112 112),Z459,Z459⟩,⟨Z1465,(R Z6162 u118 118),Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R (R Z6886 u70 70) u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7658 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z671,Z5433,Z671,Z671⟩,⟨Z1808,(R Z6474 u44 44),Z1808,Z1808⟩,⟨Z2859,Z7064,Z2859,Z2859⟩,⟨Z3591,Z7758,Z3591,Z3591⟩⟩,⟨⟨Z963,Z5707,Z963,Z963⟩,⟨Z2029,(R Z6623 u118 118),Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R Z7163 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5788,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z6683 u44 44) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3099,(R Z7341 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4811,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,(R (R Z6083 u44 44) u70 70),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6819,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7583 u44 44) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5190,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1553,(R Z6288 u118 118),Z1553,Z1553⟩,⟨Z2670,(R (R Z6960 u70 70) u94 94),Z2670,Z2670⟩,⟨Z3420,(R Z7688 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5522,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1851 104),(R (R Z6526 u94 94) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2930 49),Z7103,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3639,Z7807,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1242,Z5915,Z1242,Z1242⟩,⟨Z2204,Z6708,Z2204,Z2204⟩,⟨Z3119,Z7367,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4900 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R Z6112 u85 85),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7611,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z5235 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1630 u24 24),(R Z6336 u85 85),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6993 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z7719 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5582 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z6555,Z1885,Z1885⟩,⟨(R u42 Z2971 42),(R Z7122 u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3670,(R Z7849 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1282 u81 81),Z6006,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u76 Z2277 76),Z6736,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3162 127),(R Z7426 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5105,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,Z6140,Z1427,Z1427⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6870,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3299 127),(R Z7642 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5275 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1762 u106 106),Z6436,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2815 63),(R (R Z7030 u44 44) u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3557,(R Z7736 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5652,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6588,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z3013,Z7141,Z3013,Z3013⟩,Z3742⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4696 u48 48) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1309 u18 18),(R (R Z6042 u70 70) u85 85),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2340,Z6778,Z2340,Z2340⟩,⟨Z3198,(R Z7452 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u42 Z479 42),Z5138,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6166,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2632 113),(R Z6891 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7666,Z3357,Z3357⟩⟩,⟨⟨Z685,Z5453,Z685,Z685⟩,⟨Z1814,(R Z6486 u118 118),Z1814,Z1814⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7071 u85 85) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3598,(R Z7762 u44 44),Z3598,Z3598⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5716,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2063 104),(R Z6654 u44 44),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3056 127),Z7167,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1181 u85 85),(R (R Z5834 u48 48) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u42 Z2141 42),(R Z6688 u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3106,(R (R Z7348 u44 44) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z300,Z4836,Z300,Z300⟩,⟨Z1356,(R Z6090 u70 70),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6824 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7588,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5210 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6298 u85 85),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R (R Z6971 u70 70) u94 94),Z2681,Z2681⟩,⟨Z3456,(R Z7693 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z5532,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1855 104),(R Z6531 u94 94),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2943 113),(R Z7107 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3645,(R Z7833 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1256,Z5959,Z1256,Z1256⟩,⟨Z2217,(R Z6715 u70 70),Z2217,Z2217⟩,⟨Z3123,(R Z7388 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z364,(R Z5062 u84 84),Z364,Z364⟩,⟨Z1398,Z6122,Z1398,Z1398⟩,⟨(R u113 Z2534 113),(R Z6843 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z7626 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z610 76),(R Z5245 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1655 u94 94),(R Z6347 u85 85),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6998 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R Z7723 u44 44) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),Z5597,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z6560,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u42 Z2979 42),(R (R Z7126 u94 94) u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4460,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1287 u81 81),Z6016,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7433 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5115,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1436 76),(R Z6151 u44 44),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2594,(R Z6875 u44 44),Z2594,Z2594⟩,⟨Z3320,(R Z7647 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,Z6446,Z1786,Z1786⟩,⟨(R u127 Z2840 127),(R (R Z7034 u70 70) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3564,Z7742,Z3564,Z3564⟩⟩,⟨⟨Z917,Z5661,Z917,Z917⟩,⟨(R Z2001 u40 40),(R Z6596 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3017 u106 106),(R Z7147 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3765⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4716 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1314 u18 18),(R Z6054 u70 70),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2345,(R Z6784 u85 85),Z2345,Z2345⟩,⟨Z3209,(R (R Z7479 u44 44) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z491,Z5147,Z491,Z491⟩,⟨Z1503,Z6242,Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R Z6897 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z7676 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z689,Z5471,Z689,Z689⟩,⟨Z1821,Z6492,Z1821,Z1821⟩,⟨(R u88 Z2892 88),(R (R Z7077 u44 44) u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3613,(R Z7766 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z980,(R (R Z5747 u48 48) u112 112),Z980,Z980⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6664,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3063 127),Z7171,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5752,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u42 Z2087 42),(R Z6674 u44 44),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3086,Z7320,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z213 1),Z4757,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1323 82),(R Z6063 u70 70),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2358,(R Z6807 u94 94),Z2358,Z2358⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7487 u85 85),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z512,(R (R Z5168 u48 48) u112 112),Z512,Z512⟩,⟨Z1512,Z6256,Z1512,Z1512⟩,⟨Z2656,(R (R Z6921 u70 70) u94 94),Z2656,Z2656⟩,⟨Z3395,(R Z7681 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z704,(R (R Z5505 u48 48) u112 112),Z704,Z704⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6511 u94 94),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7095,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3618,(R Z7788 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5863 u48 48) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2146 42),(R Z6696 u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3111,Z7353,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4855 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z6098 u70 70),Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R Z6829 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z7594,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5224 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1606,(R Z6311 u85 85),Z1606,Z1606⟩,⟨Z2694,(R Z6979 u70 70),Z2694,Z2694⟩,⟨Z3465,(R (R Z7700 u44 44) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z5546,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1860,Z6539,Z1860,Z1860⟩,⟨(R u113 Z2955 113),Z7114,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3654,Z7841,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4204 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,(R Z5986 u94 94),Z1262,Z1262⟩,⟨Z2235,(R Z6722 u70 70),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z7395 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R Z5072 u84 84),Z406,Z406⟩,⟨Z1407,(R Z6128 u94 94),Z1407,Z1407⟩,⟨(R u49 Z2543 49),Z6850,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R Z7634 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z5257 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7013 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3525,(R (R Z7728 u94 94) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5613 u48 48) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1906 102),Z6567,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2995,(R Z7132 u44 44),Z2995,Z2995⟩,Z3719⟩⟩,⟨⟨⟨Z148,(R (R Z4573 u48 48) u112 112),Z148,Z148⟩,⟨Z1294,Z6026,Z1294,Z1294⟩,⟨Z2326,(R Z6764 u85 85),Z2326,Z2326⟩,⟨Z3186,(R Z7444 u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),Z5126,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,Z6159,Z1454,Z1454⟩,⟨(R u49 Z2608 49),(R Z6881 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5427 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,Z6455,Z1796,Z1796⟩,⟨(R u127 Z2850 127),Z7058,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3578,Z7755,Z3578,Z3578⟩⟩,⟨⟨Z941,(R (R Z5703 u48 48) u112 112),Z941,Z941⟩,⟨(R u104 Z2009 104),(R Z6611 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3030 63),Z7159,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z5783 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2122,(R Z6680 u44 44),Z2122,Z2122⟩,⟨(R Z3095 u44 44),(R Z7332 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z249,(R (R (R Z4780 u48 48) u84 84) u112 112),Z249,Z249⟩,⟨(R u82 Z1334 82),(R Z6079 u70 70),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u102 Z2383 102),Z6815,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),Z7575,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5187 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1521 u22 22),Z6280,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2667,(R Z6929 u70 70),Z2667,Z2667⟩,⟨Z3412,(R Z7685 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z720 u94 94),Z5518,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1848,(R Z6519 u94 94),Z1848,Z1848⟩,⟨(R u49 Z2926 49),Z7099,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3633,Z7795,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5870 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u42 Z2156 42),(R Z6703 u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3116,(R Z7360 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4894 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z6108,Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7602,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1627 u24 24),(R Z6328 u85 85),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2698 u84 84),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3501,(R Z7709 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5562 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1864,Z6548,Z1864,Z1864⟩,⟨Z2965,(R Z7118 u94 94),Z2965,Z2965⟩,⟨Z3663,(R (R Z7846 u44 44) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1268,Z5992,Z1268,Z1268⟩,⟨Z2240,(R Z6730 u70 70),Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z7422 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z420 1),Z5101,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1423 76),Z6135,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2549 49),Z6855,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R Z7639 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5266 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2808 63),(R (R Z7027 u44 44) u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3542,(R (R Z7732 u94 94) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5647 u48 48) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6583 u44 44),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3006,Z7136,Z3006,Z3006⟩,Z3737⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4636 u48 48) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1301,(R Z6031 u70 70),Z1301,Z1301⟩,⟨Z2331,Z6775,Z2331,Z2331⟩,⟨Z3195,(R Z7449 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u42 Z466 42),Z5135,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1470,(R Z6163 u118 118),Z1470,Z1470⟩,⟨(R u113 Z2622 113),(R Z6888 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z7659,Z3351,Z3351⟩⟩,⟨⟨Z676,Z5443,Z676,Z676⟩,⟨Z1809,(R Z6475 u44 44),Z1809,Z1809⟩,⟨Z2860,Z7067,Z2860,Z2860⟩,⟨Z3593,(R Z7759 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5713 u48 48) u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6624 u118 118),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7164 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R (R Z5824 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z6684 u44 44) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,Z7342,Z3100,Z3100⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4822 u48 48) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1344,(R (R Z6084 u44 44) u70 70),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6820,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7584 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5191,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6290,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2671,(R Z6961 u70 70),Z2671,Z2671⟩,⟨Z3451,(R Z7689 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5528 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1852,(R (R Z6528 u94 94) u118 118),Z1852,Z1852⟩,⟨(R u49 Z2932 49),Z7104,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3641,(R Z7809 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3881,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1248,(R Z5954 u70 70),Z1248,Z1248⟩,⟨Z2205,(R Z6711 u118 118),Z2205,Z2205⟩,⟨Z3120,Z7369,Z3120,Z3120⟩⟩,⟨⟨Z349,(R Z5059 u84 84),Z349,Z349⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R Z6838 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7622,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5236 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1631 u24 24),(R Z6338 u85 85),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),(R Z6995 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3512,(R Z7720 u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5583 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),Z6556,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u42 Z2975 42),(R (R Z7123 u44 44) u94 94),(R u42 Z2975 42),(R u42 Z2975 42)⟩,⟨Z3680,Z7850,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4408 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1283 u81 81),Z6008,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u76 Z2278 76),(R Z6737 u94 94),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3163 127),(R (R Z7429 u44 44) u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z429,(R (R Z5111 u48 48) u112 112),Z429,Z429⟩,⟨(R u76 Z1430 76),Z6146,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2575 113),Z6871,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u112 112),Z7643,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5276 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z6438,Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z7031 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3559,Z7737,Z3559,Z3559⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5653,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1977,Z6590,Z1977,Z1977⟩,⟨(R Z3014 u106 106),Z7142,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3746⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4712 u48 48) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1310 u18 18),(R (R Z6044 u70 70) u85 85),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2342,(R Z6781 u85 85),Z2342,Z2342⟩,⟨Z3200,(R Z7458 u85 85),Z3200,Z3200⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5144 u48 48) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1496 u94 94),Z6167,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6893 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z7673 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z686,Z5454,Z686,Z686⟩,⟨Z1815,(R Z6487 u118 118),Z1815,Z1815⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7072 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3602,Z7763,Z3602,Z3602⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5728 u48 48) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2066 104),(R Z6656 u44 44),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3057 127),(R Z7168 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5853 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2142 42),Z6690,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3107,(R Z7349 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z308 15),Z4838,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z6091 u70 70),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6825,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7589,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5214 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6302 u85 85),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,(R Z6972 u70 70),Z2684,Z2684⟩,⟨Z3458,(R Z7694 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5538 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1856 104),(R Z6532 u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2946 113),Z7108,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3649,(R (R Z7835 u44 44) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3886,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1257,Z5960,Z1257,Z1257⟩,⟨Z2218,(R Z6718 u70 70),Z2218,Z2218⟩,⟨Z3124,(R Z7389 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5063 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,Z6124,Z1399,Z1399⟩,⟨(R u113 Z2537 113),Z6844,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z7629,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5246 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1659,Z6402,Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,(R (R Z7724 u44 44) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),Z5598,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R Z6562 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u42 Z2981 42),(R Z7127 u94 94),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4500 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1288,Z6018,Z1288,Z1288⟩,⟨Z2300,Z6744,Z2300,Z2300⟩,⟨Z3175,(R (R Z7436 u85 85) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),Z5116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1439 76),(R Z6152 u44 44),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2595 49),(R (R Z6876 u44 44) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3321,Z7648,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z6448,Z1787,Z1787⟩,⟨(R u127 Z2841 127),(R Z7035 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3566,(R Z7743 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z922,Z5662,Z922,Z922⟩,⟨(R Z2002 u40 40),Z6599,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,Z7149,Z3018,Z3018⟩,Z3767⟩⟩,⟨⟨⟨Z194,(R (R Z4720 u48 48) u112 112),Z194,Z194⟩,⟨(R u82 Z1316 82),(R (R Z6058 u70 70) u94 94),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2347,(R Z6785 u85 85),Z2347,Z2347⟩,⟨Z3215,(R (R Z7480 u44 44) u85 85),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5153 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1504,Z6246,Z1504,Z1504⟩,⟨Z2645,(R Z6898 u70 70),Z2645,Z2645⟩,⟨Z3378,Z7677,Z3378,Z3378⟩⟩,⟨⟨Z690,Z5472,Z690,Z690⟩,⟨Z1822,(R Z6494 u94 94),Z1822,Z1822⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7078 u85 85),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3614,Z7767,Z3614,Z3614⟩⟩,⟨⟨Z990,(R (R Z5748 u48 48) u112 112),Z990,Z990⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6667 u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3068,(R Z7172 u118 118),Z3068,Z3068⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29333 ok29333)
