import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s20203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860536) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169870) (lf 15033368672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070629994644) (lf 9002839851673342902292) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 141304224653501)) (node (node (lf 11745222795) (lf 95667980976156) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1044916484390510612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958062240) (lf 108857020432420) (lf 123709958062240) (lf 123709958062240)) (lf 3326247)) (node (node (lf 14698127515) (lf 138549740404776) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1062968266563772504) (lf 532543) (lf 532543)) (node (lf 131957033566376) (lf 97861903990832) (lf 131957033566376) (lf 131957033566376)) (lf 3195229)) (node (node (lf 127005338443943) (lf 12214796342) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 846777889042399244) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 9002983986652628320312) (lf 16577880243) (lf 16577880243)) (lf 878301993364799516))) (node (node (node (lf 1335435) (lf 11677319192) (lf 1335435) (lf 1335435)) (node (lf 11216124835161333678120) (lf 981897976518230094) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332287348761) (lf 93461709930532) (lf 53332287348761) (lf 53332287348761)) (lf 2056431)) (node (node (lf 10134659219) (lf 7600923335263932383260) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 6376095780) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 129749620490276) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 85837127663781805736230924) (lf 9298239969427482083368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 765693303332175884) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788193594314408036) (lf 103359462211632) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309929)) (node (node (lf 57727112241161) (lf 8855446063959214129210) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756686) (lf 1062952873400696844) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 134706416615636) (lf 1080956280485314600))) (node (node (node (lf 2617319431) (lf 14227767320) (lf 2617319431) (lf 2617319431)) (node (lf 3422855189) (lf 8855446081551400173658) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278219) (lf 115454224236580) (lf 51133398278219) (lf 51133398278219)) (lf 17249050865)) (node (node (lf 117108525670533) (lf 8043744272225569259548) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 6376095792) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 846767993437683750) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 1564833) (lf 8265006131814288850990) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 108856349065228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194287) (lf 129749620490288) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 1400875) (lf 8043744292016778559552) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 765693303332306964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955258445950812216) (lf 12215148598))) (node (node (node (lf 92368171745412) (lf 1135026961187029016) (lf 92368171745412) (lf 92368171745412)) (node (lf 11363716799950965997588) (lf 108858027065356) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12839366271999406669852) (lf 945857082320945188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178765)) (node (node (lf 14429905047) (lf 819747499211669544) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 1062958370959122502) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 1062942977795948586) (lf 16040911015) (lf 16040911015)) (lf 3260753)) (node (node (lf 1581217) (lf 8855419035764380090414) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 891806189405683724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 7969840217733447778360) (lf 132507192107241) (lf 132507192107241)) (lf 100066497314840)) (node (node (lf 7315218445) (lf 138552290541646) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045637) (lf 9002776801278559600660) (lf 64327672045637) (lf 64327672045637)) (lf 16846119099) (lf 1135012670153392192)))) (node (node (node (node (lf 286739) (lf 981870486713761816) (lf 286739) (lf 286739)) (node (lf 1071961176664260774) (lf 16912449656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587159) (lf 7969939277134040809492) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606910140)) (node (node (lf 13892968591) (lf 8264925057125391384604) (lf 13892968591) (lf 13892968591)) (node (lf 3825655849) (lf 12818186276) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 1062958370958917668) (lf 876645) (lf 876645)) (lf 3309873)) (node (node (lf 14698111115) (lf 8855392010868080934952) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 134148203995228) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 882806686598234160) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 8486285992611741450374) (lf 8855446061760190873654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 945857082320945164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 7969939303522319876164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1134996726765027356))) (node (node (node (lf 1089541) (lf 864791188308672536) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 1080977168320561230) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426865689) (lf 891806189405683748) (lf 66526426865689) (lf 66526426865689)) (lf 1958079)) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 12416630952) (lf 860288695038050342) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 1062964968028782628) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 103364831715482) (lf 7822239238048180518958) (lf 103364831715482) (lf 103364831715482)) (node (lf 581699) (lf 846758097832804364) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 1062952873400696880) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 1098989367538040844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147479) (lf 1135014319756378152))) (node (node (node (lf 10134560903) (lf 16107044888) (lf 10134560903) (lf 10134560903)) (node (lf 4094107669) (lf 9298240000213807661152) (lf 4094107669) (lf 4094107669)) (node (lf 1126021967331868826) (lf 129749620228132) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17248952513)) (node (node (lf 116558232961156) (lf 1080949680529866780) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 1098976173398679602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 1098969576328527910) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 1237135) (lf 116559910174766) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 118753161674764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 118753430536240) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 1053944579064422562) (lf 8855419045659984740416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076883) (lf 846758097832935444) (lf 51133264076883) (lf 51133264076883)) (lf 2056315) (lf 100066497855542))) (node (node (node (lf 11476787339) (lf 131949449314328) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 118753631862796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 1062950674377408548) (lf 778327) (lf 778327)) (lf 3375385)) (node (node (lf 84628054144109948558278664) (lf 9297996775047603634216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1024061) (lf 111057050501194) (lf 1024061) (lf 1024061)) (node (lf 1908841) (lf 6936804527508742930474) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 319523) (lf 1080959576134516782) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 1062942977795899404) (lf 15772377291) (lf 15772377291)) (node (lf 132507124990184) (lf 7748524324844804292664) (lf 132507124990184) (lf 132507124990184)) (lf 1597464)) (node (node (lf 4094042125) (lf 131955623329876) (lf 4094042125) (lf 4094042125)) (node (lf 134704738771155) (lf 81369229557780) (lf 134704738771155) (lf 134704738771155)) (lf 70926889558109) (lf 15033720928)))) (node (node (node (node (lf 1204357) (lf 783718697226534936) (lf 1204357) (lf 1204357)) (node (lf 4362477615) (lf 954876378753957966) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415255) (lf 828753594659684388) (lf 135804250415255) (lf 135804250415255)) (lf 1007711)) (node (node (lf 1310862) (lf 7822239228152575868956) (lf 1310862) (lf 1310862)) (node (lf 66524816023607) (lf 108856349286436) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 972888576092618788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506485)) (node (node (lf 51129505521677) (lf 8855401018067335692328) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 74772159692808) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 945857082320945200) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 1062950674377408524) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121131093) (lf 864783498371137576))) (node (node (node (lf 2483134469) (lf 100063611633688) (lf 2483134469) (lf 2483134469)) (node (lf 1089971177395601554) (lf 8265123246295321624660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103972048137830297584173080) (lf 1062942977795899428) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 8658067553)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 107758515421232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852597349) (lf 1062968266563715108) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 778273) (lf 7084387489496965791790) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 972858889278226444) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 108857020432432) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506545)) (node (node (lf 101716168335497) (lf 12885884992) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 1098993765584617484) (lf 120410953392339) (lf 120410953392339)) (lf 16577880247) (lf 981891932828155950))) (node (node (node (lf 13355835527) (lf 981897974504865816) (lf 13355835527) (lf 13355835527)) (node (lf 7852204053) (lf 74773166784520) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 891810587452260388) (lf 68725987057755) (lf 68725987057755)) (lf 3219847)) (node (node (lf 3691192343) (lf 7822203205952626606120) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 909834883244310596) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 7969822193439333613606) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 4362346525) (lf 138550143057966) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 134148203511820) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856946281) (lf 134148203970608) (lf 62129856946281) (lf 62129856946281)) (lf 3539325)) (node (node (lf 3288686629) (lf 9298167925027583557696) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045651) (lf 972858889278357524) (lf 64327672045651) (lf 64327672045651)) (lf 16980599027) (lf 981891933633462330))) (node (node (node (lf 1206980094170578948) (lf 92369446043676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957911) (lf 129749620613132) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 909830483788398628) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 84628054252200188107194376) (lf 8855301938875533361192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139101174472891) (lf 972892974609006674) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860028456) (lf 9002857878166480322602) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359063)) (node (node (lf 335909) (lf 105565330604086) (lf 335909) (lf 335909)) (node (lf 15906463941) (lf 103358119936012) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 909828285973217336) (lf 1990771) (lf 1990771)) (lf 123158389325848)) (node (node (lf 7315365925) (lf 123159664394326) (lf 7315365925) (lf 7315365925)) (node (lf 134704470319253) (lf 1044916484390125588) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672658288700) (lf 1597560)))) (node (node (node (node (lf 1204359) (lf 1080956277062172696) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 963883578008715342) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 972868784883023908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105591)) (node (node (lf 3422724115) (lf 7600896313666168111132) (lf 3422724115) (lf 3422724115)) (node (lf 8120705081) (lf 115455096930340) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 115454224498724) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 8855446054063609479208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268019740704) (lf 74772159791112) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 1062950674377408560) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 31339370061863) (lf 123157785346106) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 909830483788398604) (lf 62128917192783) (lf 62128917192783)) (lf 139104664461525) (lf 954870334661230632))) (node (node (node (lf 10000343173) (lf 1008911876090232856) (lf 10000343173) (lf 10000343173)) (node (lf 3825623077) (lf 981902374564741206) (lf 3825623077) (lf 3825623077)) (node (lf 14564376788) (lf 103358119936036) (lf 14564376788) (lf 14564376788)) (lf 8658034753)) (node (node (lf 5704458261) (lf 8043708243428550230044) (lf 5704458261) (lf 5704458261)) (node (lf 103916399648923) (lf 6375997488) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 1062977062656868388) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 8855274920576303972398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459212463387459588) (lf 3221520396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449731119) (lf 115454224498736) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 101166412513416) (lf 8855365002464456196160) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410819158163) (lf 1062977062656868364) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077785) (lf 1135014320159031342))) (node (node (node (lf 1122313) (lf 981902372551442456) (lf 1122313) (lf 1122313)) (node (lf 7852040213) (lf 105014769303564) (lf 7852040213) (lf 7852040213)) (node (lf 53332555767837) (lf 846777889042399268) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 12282159251) (lf 8855220874082240544808) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 1044942872669577284) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 828755793683021866) (lf 16577798375) (lf 16577798375)) (lf 3490127)) (node (node (lf 6510092321) (lf 9298113871936450363438) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 93461709930508) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 9002839868166017318962) (lf 62129722499121) (lf 62129722499121)) (lf 3506559)) (node (node (lf 4093992997) (lf 119860592590926) (lf 4093992997) (lf 4093992997)) (node (lf 64327672078421) (lf 6936723450620822208532) (lf 64327672078421) (lf 64327672078421)) (lf 16846315739) (lf 1008913531800387648))) (node (node (node (lf 1171595) (lf 8855193845887406506012) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 882786897200971796) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 1044938474622779428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3440927)) (node (node (lf 6107389979) (lf 117659019165736) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 1098993765584724050) (lf 138551351550138) (lf 138551351550138)) (node (lf 1080992019110461608) (lf 8707908131370195288106) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211609)) (node (node (lf 88859811084653856798556166) (lf 113261912113206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1933514) (lf 129749620228108) (lf 1933514) (lf 1933514)) (node (lf 16846332147) (lf 101161244426296) (lf 16846332147) (lf 16846332147)) (lf 878294296783290396)) (node (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 7305739396888977145876) (lf 134704470204565) (lf 134704470204565)) (lf 139105067245757) (lf 1008926174237950042))))) (node (node (node (node (node (lf 90117) (lf 756690501989793816) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 138553498501216) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 9002857866071852417044) (lf 1761367) (lf 1761367)) (lf 139104664527037)) (node (node (lf 13892706443) (lf 7600842270470639566876) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1062930883168428052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 945864778902454308) (lf 140752589668512) (lf 140752589668512)) (lf 3440941)) (node (node (lf 12550627475) (lf 927833890268758056) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1098997064119607384) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 972875381952888880) (lf 1925227) (lf 1925227)) (lf 3244381)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 891813885987192844) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 9003074058645175894072) (lf 16846315731) (lf 16846315731)) (lf 837759151358033948))) (node (node (node (lf 1335443) (lf 1008901980485435416) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 828755793682972708) (lf 66526426882073) (lf 66526426882073)) (lf 2023663)) (node (node (lf 10403094675) (lf 7822284264148849655836) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719529) (lf 127550328922148) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 134148203872292) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 103914386186389) (lf 1134999473396580392) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151776) (lf 81367081844748) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139104396091627) (lf 972880879511109680) (lf 139104396091627) (lf 139104396091627)) (lf 3342697)) (node (node (lf 31339370061861) (lf 1080966173204283450) (lf 31339370061861) (lf 31339370061861)) (node (lf 1513271053890756686) (lf 1098981670956531724) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135041812513980628) (lf 92369916461096))) (node (node (node (lf 4764803079) (lf 14362001432) (lf 4764803079) (lf 4764803079)) (node (lf 7852154917) (lf 1008926171352268890) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278171) (lf 118753161773092) (lf 51133398278171) (lf 51133398278171)) (lf 17249050849)) (node (node (lf 85771907383428) (lf 8855401011470265925660) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 129749620613168) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 91264834207782) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 1269911) (lf 8855301942174068244526) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 111055640756236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 134148203872304) (lf 16040943823) (lf 16040943823)) (lf 3506553)) (node (node (lf 3959808043) (lf 8265105220901695832128) (lf 3959808043) (lf 3959808043)) (node (lf 8929206032956583854226) (lf 81367081975828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 113643491687329514818043960) (lf 981891933365026870))) (node (node (node (lf 1138699) (lf 1080987063388209176) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 111057050353676) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 972878680487821348) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 963870385950048390) (lf 7822257249148155150376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 1098987168514957382) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 1098971775351783466) (lf 16577781959) (lf 16577781959)) (lf 3293521)) (node (node (lf 1843361) (lf 9298140893534214635566) (lf 1843361) (lf 1843361)) (node (lf 14698537163) (lf 93463857414156) (lf 14698537163) (lf 14698537163)) (node (lf 141303419347177) (lf 9002857885863061717048) (lf 141303419347177) (lf 141303419347177)) (lf 102265520603160)) (node (node (lf 4094042149) (lf 117661971955796) (lf 4094042149) (lf 4094042149)) (node (lf 64327672045589) (lf 828743699055116308) (lf 64327672045589) (lf 64327672045589)) (lf 9298289549712696230074) (lf 1135014321366990912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880637976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 8043735292514105196622) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 9002983966861419020308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056887)) (node (node (lf 10738581640) (lf 8855220867485170778140) (lf 10738581640) (lf 10738581640)) (node (lf 3825655833) (lf 6375735332) (lf 3825655833) (lf 3825655833)) (node (lf 942181) (lf 1098987168514752548) (lf 942181) (lf 942181)) (lf 3375413)) (node (node (lf 14698373275) (lf 954855488033030184) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1062977062656868447) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 891813885987192880) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 9298167919530025418806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 972878680487821324) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1098997064119582808) (lf 2007157) (lf 2007157)) (lf 783718705078321192))) (node (node (node (lf 1409359877) (lf 12214255640) (lf 1409359877) (lf 1409359877)) (node (lf 133603213598867) (lf 9298239990318203011150) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 93463857414180) (lf 66526963769369) (lf 66526963769369)) (lf 9445859000902036996286)) (node (node (lf 12013756563) (lf 9298023790048298139676) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897448) (lf 1098969576328912934) (lf 105565532897448) (lf 105565532897448)) (node (lf 8929278100447367282850) (lf 1098993765584617508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 270363) (lf 8264961095818015064110) (lf 270363) (lf 270363)) (node (lf 614467) (lf 891794094777597964) (lf 614467) (lf 614467)) (node (lf 16175177957) (lf 1098981670956531760) (lf 16175177957) (lf 16175177957)) (lf 3375473)) (node (node (lf 57727112224777) (lf 119859653066816) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 118753162035212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147447) (lf 864786796906020910))) (node (node (node (lf 11208302727) (lf 983064) (lf 11208302727) (lf 11208302727)) (node (lf 7852236857) (lf 1135039055815180400) (lf 7852236857) (lf 7852236857)) (node (lf 1126021967331803290) (lf 134148203610148) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17248821441)) (node (node (lf 954848892909928580) (lf 9298239962830412316700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 909828284765167672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 6936804525309719674918) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 1564815) (lf 123156980039726) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 6174310412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 1044953867785797680) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 1053937981793255562) (lf 9298140903429819285568) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369477) (lf 891794094777729044) (lf 48933972369477) (lf 48933972369477)) (lf 8389615707) (lf 1135007172595253302))) (node (node (node (lf 11476885643) (lf 6420223628153316507676) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 122610042732556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1098979471933243428) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 105564391079976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 1044946171204460618) (lf 8389107741) (lf 8389107741)) (node (lf 13282160193960349040680) (lf 7969822195638356869162) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227987)) (node (node (lf 1368227) (lf 9298239972726016966702) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 1098971775351734284) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541484) (lf 909828285167910968) (lf 140753663541484) (lf 140753663541484)) (lf 117658683621400)) (node (node (lf 7315365937) (lf 14228062292) (lf 7315365937) (lf 7315365937)) (node (lf 119311307530389) (lf 945837291111579668) (lf 119311307530389) (lf 119311307530389)) (lf 68727329366109) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 864783491727163416) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 8043744299713359953998) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 891803990382395428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974943)) (node (node (lf 10738581640) (lf 8043600157037493141532) (lf 10738581640) (lf 10738581640)) (node (lf 66524279136281) (lf 108858027065380) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 111056849027108) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 51129237020685) (lf 963862687287787560) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222010417) (lf 747672310303211528) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943819) (lf 972878680487821360) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 31338833174565) (lf 7600923351756606799930) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 1098979471933243404) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389566549) (lf 878307491728326696))) (node (node (node (lf 4630618117) (lf 12482723864) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 9298140914424935563348) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709622509781) (lf 1098971775351734308) (lf 123709622509781) (lf 123709622509781)) (lf 8658067521)) (node (node (lf 1946361877) (lf 131951865233436) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 108858027065392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 1098997064119549988) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 221207) (lf 102266258800686) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1062930883167813644) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 972886377069330480) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 128105521160359) (lf 138551351017536) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092925651) (lf 1062968266563715084) (lf 133605092925651) (lf 133605092925651)) (lf 16577781975) (lf 1008901984982138926))) (node (node (node (lf 11208417415) (lf 1008919572671741976) (lf 11208417415) (lf 11208417415)) (node (lf 4093943829) (lf 1062924286098661384) (lf 4093943829) (lf 4093943829)) (node (lf 53332555816989) (lf 972875381952888868) (lf 53332555816989) (lf 53332555816989)) (lf 3285391)) (node (node (lf 5838675991) (lf 7895990182247599030312) (lf 5838675991) (lf 5838675991)) (node (lf 499771) (lf 945863680263340100) (lf 499771) (lf 499771)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 6509830173) (lf 8265069182209072152622) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 846767993437601804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 1062977062656868400) (lf 62129856716849) (lf 62129856716849)) (lf 3359103)) (node (node (lf 4094042155) (lf 1080969471739166784) (lf 4094042155) (lf 4094042155)) (node (lf 64327135158341) (lf 1062930883167944724) (lf 64327135158341) (lf 64327135158341)) (lf 16980599019) (lf 1135009371618508858))) (node (node (node (lf 1171471) (lf 7822176177757792567324) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 134148203995148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 103359462211620) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 1269787) (lf 864783495485456424) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 115455097012306) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789404841) (lf 8707755008982864412714) (lf 132506789404841) (lf 132506789404841)) (lf 3424599)) (node (node (lf 1368103) (lf 8265006136212335362102) (lf 1368103) (lf 1368103)) (node (lf 15839346884) (lf 5369102348) (lf 15839346884) (lf 15839346884)) (node (lf 7852679251) (lf 9002920936257845018680) (lf 7852679251) (lf 7852679251)) (lf 10939727896)) (node (node (lf 7315169293) (lf 131955757547606) (lf 7315169293) (lf 7315169293)) (node (lf 134704738771141) (lf 1098959680723877908) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672121417788) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 92367030124568) (lf 1335431) (lf 1335431)) (node (lf 4362477609) (lf 9298122896727891165262) (lf 4362477609) (lf 4362477609)) (node (lf 9076798001593970114710) (lf 1044926379994693668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105583)) (node (node (lf 5570207763) (lf 8264979100320919928860) (lf 5570207763) (lf 5570207763)) (node (lf 3825541145) (lf 118760074313764) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 118753162035236) (lf 1876131) (lf 1876131)) (lf 3522871)) (node (node (lf 85837127663781805736280084) (lf 1008898683561574440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 1044909887320621064) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 1098979471933243440) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271053890756686) (lf 103359462211596) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135041812513980628) (lf 981891932425502760))) (node (node (node (lf 13221568645) (lf 1080969471201902616) (lf 13221568645) (lf 13221568645)) (node (lf 7852204083) (lf 9298140915524447191126) (lf 7852204083) (lf 7852204083)) (node (lf 15034163414) (lf 107756703318052) (lf 15034163414) (lf 15034163414)) (lf 8657969249)) (node (node (lf 5704491029) (lf 8855364982673246896156) (lf 5704491029) (lf 5704491029)) (node (lf 138001394393267) (lf 115455096930352) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 1099005860212703268) (lf 7852564549) (lf 7852564549)) (lf 3260741)) (node (node (lf 1319067) (lf 105564793733166) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 101158828146700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 118753162035248) (lf 16175194347) (lf 16175194347)) (lf 3375481)) (node (node (lf 127555698237606) (lf 8265096213702441074752) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 1099005860212703244) (lf 133605361377491) (lf 133605361377491)) (lf 66528305946681) (lf 837769597188259894))) (node (node (node (lf 1188972292462395396) (lf 1080981565829988376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363464596172407341076) (lf 93464864047116) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725987057693) (lf 891813885987192868) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)) (node (node (lf 14429642899) (lf 783718702192640040) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1062957271447494724) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 846770192460939306) (lf 15638257863) (lf 15638257863)) (lf 3178833)) (node (node (lf 1319069) (lf 8855401021365870575662) (lf 1319069) (lf 1319069)) (node (lf 12175328519692063694914) (lf 828755793682972684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129454063665) (lf 9002857882564526833714) (lf 62129454063665) (lf 62129454063665)) (lf 3539327)) (node (node (lf 2885984269) (lf 123159127523406) (lf 2885984269) (lf 2885984269)) (node (lf 51133264076821) (lf 765693303735009300) (lf 51133264076821) (lf 51133264076821)) (lf 16846315707) (lf 1080969474624847936))) (node (node (node (lf 1171591) (lf 756690507358601244) (lf 1171591) (lf 1171591)) (node (lf 7010591510958326464662) (lf 909808494965243924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095471648) (lf 1062952873400696868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490079)) (node (node (lf 10537361555) (lf 123156577386536) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 118753631895640) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1080992019110461608) (lf 9003074050948594499626) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227993)) (node (node (lf 88859811120682653817520134) (lf 117659958689846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839346884) (lf 134148203610124) (lf 15839346884) (lf 15839346884)) (node (lf 16443662547) (lf 1098979471933440056) (lf 16443662547) (lf 16443662547)) (lf 783715955829489692)) (node (node (lf 26941189349415) (lf 14630715482) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070630109380) (lf 7453313349478921994260) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139105067180221) (lf 1008926176385433690))))) (node (node (node (node (node (lf 155655) (lf 864776894657298456) (lf 155655) (lf 155655)) (node (lf 131403384971407) (lf 16107110512) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 7748515297854340235284) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975724)) (node (node (lf 11745222791) (lf 7822203199355556839452) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1098959680724262932) (lf 1515577) (lf 1515577)) (node (lf 1153045214564909216) (lf 972886377069330468) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359023)) (node (node (lf 14698111123) (lf 8043735271623384268840) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 127550328922204) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1098976173398310960) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 127005875364007) (lf 9298086854736732602422) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139599) (lf 909828284765110284) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846315699) (lf 972880879511273532) (lf 16846315699) (lf 16846315699)) (lf 864780749122306076))) (node (node (node (lf 1597587) (lf 1080959575597105176) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 1008919574282502222) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 846770192460890148) (lf 66526963769429) (lf 66526963769429)) (lf 2023615)) (node (node (lf 12013707411) (lf 8043645193033766928412) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 129749620613156) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925283) (lf 972892974139195428) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 103914654638229) (lf 7084369475098456277038) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 801722100888010764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177963) (lf 103360267518000) (lf 16175177963) (lf 16175177963)) (lf 3178861)) (node (node (lf 26940786647049) (lf 113262583201856) (lf 26940786647049) (lf 26940786647049)) (node (lf 184725470445649) (lf 1062958370958917644) (lf 184725470445649) (lf 184725470445649)) (lf 138554908639444) (lf 107213658980392))) (node (node (node (lf 4765048839) (lf 14630469656) (lf 4765048839) (lf 4765048839)) (node (lf 7852154901) (lf 9298239996915272777818) (lf 7852154901) (lf 7852154901)) (node (lf 1126021967331868874) (lf 6174408740) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249050817)) (node (node (lf 954848892909928580) (lf 8855419025868775440412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 134148203995184) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 972868784883105830) (lf 16443613413) (lf 16443613413)) (lf 3227975)) (node (node (lf 1269903) (lf 864786794020339758) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 5369004044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 972892974139195440) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 102816082649227) (lf 8855401031261475225664) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 801722100888141844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955258445145505848) (lf 1008906383028650038))) (node (node (node (lf 5033271307) (lf 123153356161048) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 115455096930316) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 101161244229668) (lf 794719) (lf 794719)) (lf 3211535)) (node (node (lf 48930482233365) (lf 8264979106917989695528) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723839311901) (lf 945866978798223434) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 6936777505910978658346) (lf 16577781927) (lf 16577781927)) (lf 3342673)) (node (node (lf 15101075617) (lf 8855446057362144362542) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 972870983906312204) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837160) (lf 7453376419664914595896) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 105564055535640)) (node (node (lf 3288637453) (lf 119860995244116) (lf 3288637453) (lf 3288637453)) (node (lf 64327135043605) (lf 846758097833033748) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 13825761358)))) (node (node (node (node (lf 1106053) (lf 85769960259608) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 8265096221399022469198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 765703198936973348) (lf 119311441748167) (lf 119311441748167)) (lf 1056863)) (node (node (lf 10738581640) (lf 9297942725255005323292) (lf 10738581640) (lf 10738581640)) (node (lf 8120639543) (lf 105015708942372) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 111056043720740) (lf 876647) (lf 876647)) (lf 3391797)) (node (node (lf 1286173) (lf 9298113868637915480104) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1099005860212703327) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 909828284765110320) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 8486322024707295297670) (lf 1080963974181027894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 101161244229644) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867093) (lf 837761900606865448))) (node (node (node (lf 2483101701) (lf 1008906378532012056) (lf 2483101701) (lf 2483101701)) (node (lf 837769598262853778) (lf 1135020364117508174) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900407449987498068) (lf 972870983906312228) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 8658067577)) (node (node (lf 14161436819) (lf 113260167282716) (lf 14161436819) (lf 14161436819)) (node (lf 12886417576) (lf 105014769352746) (lf 12886417576) (lf 12886417576)) (node (lf 1876069) (lf 118753430536228) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 270359) (lf 8855256906177794457646) (lf 270359) (lf 270359)) (node (lf 680003) (lf 909808493555515404) (lf 680003) (lf 680003)) (node (lf 16980517101) (lf 107757508788272) (lf 16980517101) (lf 16980517101)) (lf 3457393)) (node (node (lf 57728186064937) (lf 123158187999296) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438002440724053245970) (lf 129749620490252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986667575) (lf 878307492130979886))) (node (node (node (lf 13355786375) (lf 16912449560) (lf 13355786375) (lf 13355786375)) (node (lf 3825508373) (lf 666607518017028104) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956382669815962) (lf 828760191729549348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 116558702747780) (lf 7084333443002902364200) (lf 116558702747780) (lf 116558702747780)) (node (lf 1548349) (lf 1098979471933562936) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 7453313359374526644262) (lf 7449944167) (lf 7449944167)) (lf 3162443)) (node (node (lf 8191210140627507527822) (lf 131953073193006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 127550328438796) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 1062968266563715120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 1053944578863022218) (lf 8855446067257749012544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 909808493555646484) (lf 64327403610195) (lf 64327403610195)) (lf 8389615675) (lf 864793393975787578))) (node (node (node (lf 13624500363) (lf 6862945485923151052828) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 6376095756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 882808885621522468) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 84628054252196339615170568) (lf 7822284270745919422504) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107741) (lf 1062960569982378058) (lf 8389107741) (lf 8389107741)) (node (lf 13282196222757368004648) (lf 8707691958588081111082) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277139)) (node (node (lf 1400995) (lf 102266795671606) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 97859890708492) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 7748542339243313807416) (lf 140753663541480) (lf 140753663541480)) (lf 117660831105048)) (node (node (lf 7315267597) (lf 138552693194836) (lf 7315267597) (lf 7315267597)) (node (lf 134704470319301) (lf 972858889278455828) (lf 134704470319301) (lf 134704470319301)) (lf 68727329235005) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 11274616856) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 8265105228598277226574) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 909818389160312868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 115457138689183988937637950)) (node (node (lf 1310856) (lf 8855256896282189807644) (lf 1310856) (lf 1310856)) (node (lf 4362543145) (lf 111057050353700) (lf 4362543145) (lf 4362543145)) (node (lf 1925349) (lf 1062960569982205988) (lf 1925349) (lf 1925349)) (lf 3408183)) (node (node (lf 51131384569869) (lf 8855419032465845207080) (lf 51131384569869) (lf 51131384569869)) (node (lf 96716463925156082222497824) (lf 8707610875103090622472) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943787) (lf 101161244229680) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 22542605918217) (lf 8265006138411358617658) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 882808885621522444) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 112434676557187077582389332) (lf 927833893154439208))) (node (node (node (lf 2483200005) (lf 12885426200) (lf 2483200005) (lf 2483200005)) (node (lf 8929061901273685835922) (lf 1080980466855444564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159866687700) (lf 97859890708516) (lf 123159866687700) (lf 123159866687700)) (lf 8658034801)) (node (node (lf 46731190542357) (lf 10469965852) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 111057050353712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 129749620588580) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 221199) (lf 7600896323561772761134) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 91262015537164) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 1098987168514752560) (lf 7584211023) (lf 7584211023)) (lf 3195253)) (node (node (lf 128104447402121) (lf 7896134310629814681664) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 1098997064119549964) (lf 118211795902611) (lf 118211795902611)) (lf 16577781943) (lf 1008913530592428078))) (node (node (node (lf 13355901063) (lf 1080977167783411736) (lf 13355901063) (lf 13355901063)) (node (lf 7852236837) (lf 1098953083654496264) (lf 7852236837) (lf 7852236837)) (node (lf 68725718605853) (lf 1062947375842476068) (lf 68725718605853) (lf 68725718605853)) (lf 3318163)) (node (node (lf 3691175955) (lf 8043564134837543878696) (lf 3691175955) (lf 3691175955)) (node (lf 8389107771) (lf 972885278027612228) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 8560262118987189125158) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 4362346521) (lf 8265096203806836424750) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 1044926379994693644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695761) (lf 6936804531906789441586) (lf 62129722695761) (lf 62129722695761)) (lf 3383707)) (node (node (lf 3288686605) (lf 116562057658446) (lf 3288686605) (lf 3288686605)) (node (lf 64327135158293) (lf 1098959680723779604) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003) (lf 12886237248))) (node (node (node (lf 5301985295) (lf 8043537106642709839900) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 81370236092436) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 972880879511109668) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 3959660571) (lf 9298023796645367906344) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 1044950569250971730) (lf 139101174472861) (lf 139101174472861)) (node (lf 132506789388457) (lf 8707836073776157229098) (lf 132506789388457) (lf 132506789388457)) (lf 3490135)) (node (node (lf 88858040197222780681601030) (lf 8855301946572114755638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1654980) (lf 118753161773068) (lf 1654980) (lf 1654980)) (node (lf 7718199347) (lf 945857082321141816) (lf 7718199347) (lf 7718199347)) (lf 138549404860440)) (node (node (lf 7315365901) (lf 14362280022) (lf 7315365901) (lf 7315365901)) (node (lf 119311307415701) (lf 7969795161945964691476) (lf 119311307415701) (lf 119311307415701)) (lf 114852675792886373586534460) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 1134999473395925016) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 8265123242996786741326) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 1062940778772611108) (lf 1777753) (lf 1777753)) (lf 2105535)) (node (node (lf 5570256915) (lf 8855274910680699322396) (lf 5570256915) (lf 5570256915)) (node (lf 8120639529) (lf 118753631862820) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 6174670884) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 9298167911833444024360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 81366276538380) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 882808885621522480) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 57727649128487) (lf 8855392020763685584954) (lf 57727649128487) (lf 57727649128487)) (node (lf 184724396580942) (lf 103360267517964) (lf 184724396580942) (lf 184724396580942)) (lf 138554908754148) (lf 1008898686447255592))) (node (node (node (lf 13221666949) (lf 105561169854488) (lf 13221666949) (lf 13221666949)) (node (lf 4094058533) (lf 8855446079352376918102) (lf 4094058533) (lf 4094058533)) (node (lf 15034163412) (lf 108856349163556) (lf 15034163412) (lf 15034163412)) (lf 8657969217)) (node (node (lf 83418980732527781374738436) (lf 8855392004271011168284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 118753631862832) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 1099008059235991588) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1319063) (lf 7822284274044454305838) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 103358119837708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 6174670896) (lf 16175194343) (lf 16175194343)) (lf 3408249)) (node (node (lf 127554691580040) (lf 8855392024062220468288) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092909203) (lf 1099008059235991564) (lf 133605092909203) (lf 133605092909203)) (lf 66527500640313) (lf 878304194132918326))) (node (node (node (lf 11342520455) (lf 1008926169741606936) (lf 11342520455) (lf 11342520455)) (node (lf 11363716799950966112292) (lf 12818186252) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718556701) (lf 909828284765110308) (lf 68725718556701) (lf 68725718556701)) (lf 3293449)) (node (node (lf 12282159239) (lf 9297942731852075089960) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 1098986069003329604) (lf 532541) (lf 532541)) (node (lf 15638257831) (lf 93463857463338) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 12953329821) (lf 9298122879135705120814) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 846770192460890124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991999184976) (lf 9002983983354093436978) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 95668450738200)) (node (node (lf 7315218469) (lf 131955220676686) (lf 7315218469) (lf 7315218469)) (node (lf 64327403610181) (lf 7969759133148945661972) (lf 64327403610181) (lf 64327403610181)) (lf 16846250203) (lf 105564055994432))) (node (node (node (lf 1433743) (lf 6715398554930970476572) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925158) (lf 945837291984273428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471083827036192) (lf 1098981670956531748) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162407)) (node (node (lf 10537361547) (lf 131952670539816) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 1044953867785855064) (lf 138551150198940) (lf 138551150198940)) (node (lf 128108541542568) (lf 828760191729549360) (lf 128108541542568) (lf 128108541542568)) (lf 3277145)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (node (lf 1933508) (lf 846774590507466764) (lf 1933508) (lf 1933508)) (node (lf 16443662515) (lf 7969939296925250109496) (lf 16443662515) (lf 16443662515)) (lf 878297595318222876)) (node (node (lf 26941189316623) (lf 138553095848026) (lf 26941189316623) (lf 26941189316623)) (node (lf 972894631594852500) (lf 7748461254658811691028) (lf 972894631594852500) (lf 972894631594852500)) (lf 141304224719085) (lf 1135026963804553306))))) (node (node (node (node (node (lf 155659) (lf 10469212184) (lf 155659) (lf 155659)) (node (lf 855780147877691534) (lf 138554572243056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254355) (lf 7969876226739257507860) (lf 65426915254355) (lf 65426915254355)) (lf 1153060609606975676)) (node (node (lf 13892706439) (lf 8043564128240474112028) (lf 13892706439) (lf 13892706439)) (node (lf 4362543159) (lf 105014769303588) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 108857825738788) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 12550627467) (lf 8265096200508301541416) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 129749620613212) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 846777889042399280) (lf 8255266891) (lf 8255266891)) (lf 3342685)) (node (node (lf 6715398561535624495238) (lf 8855392018564662329398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523106831) (lf 101160438923276) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 1098981670956695612) (lf 16309182643) (lf 16309182643)) (lf 878307490923020316))) (node (node (node (lf 7158066364012550996100) (lf 95665565057048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619585683) (lf 9298167932724164952142) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287332377) (lf 882798990016725028) (lf 53332287332377) (lf 53332287332377)) (lf 1958111)) (node (node (lf 14161191059) (lf 8265006121918684200988) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 134148203995172) (lf 12886417590) (lf 12886417590)) (node (lf 1990851) (lf 115454895603748) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 87971467575444) (lf 100067235512366) (lf 87971467575444) (lf 87971467575444)) (node (lf 565315) (lf 828743699054886924) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 1044938474622779440) (lf 16980484331) (lf 16980484331)) (lf 3195245)) (node (node (lf 57727649128485) (lf 116561118134336) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1098987168514752524) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 1134999476013858856))) (node (node (node (lf 9597689991) (lf 15033171992) (lf 9597689991) (lf 9597689991)) (node (lf 4094107685) (lf 1080987063925211232) (lf 4094107685) (lf 4094107685)) (node (lf 999919527894007962) (lf 127550328537124) (lf 999919527894007962) (lf 999919527894007962)) (lf 17248952545)) (node (node (lf 116558702747794) (lf 8855446047466539712540) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029082) (lf 882803389875388466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 1044926379994775590) (lf 15906676933) (lf 15906676933)) (lf 3260743)) (node (node (lf 1564827) (lf 9298023799943902789678) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 115454224138252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 1098993765584617520) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 837765199679471754) (lf 8265123235300205346880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 828743699055018004) (lf 1744981) (lf 1744981)) (lf 113643749955257345633878072) (lf 1008913531129298998))) (node (node (node (lf 5033517067) (lf 1135030259721961496) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 118760074313740) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 1044936275599491108) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 84626873552489231146975240) (lf 8855274917277769089064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 499741) (lf 972888576562495562) (lf 499741) (lf 499741)) (node (lf 15503777959) (lf 9002812842170206535722) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 303139) (lf 9298167915131978907694) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 1044928579017981964) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731837160) (lf 891813886658396216) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1335320)) (node (node (lf 7315267621) (lf 123159530176596) (lf 7315267621) (lf 7315267621)) (node (lf 119311307530437) (lf 891794094777827348) (lf 119311307530437) (lf 119311307530437)) (lf 68727732084829) (lf 14631067738)))) (node (node (node (node (lf 1138821) (lf 1134992876326060056) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 8855392031758801862734) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 91262686642212) (lf 135804250415303) (lf 135804250415303)) (lf 1007735)) (node (node (lf 1163400) (lf 100066027552796) (lf 1163400) (lf 1163400)) (node (lf 35737953558553) (lf 107758515421220) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 945866977925742628) (lf 942183) (lf 942183)) (lf 3424565)) (node (node (lf 51129237069837) (lf 8265105207707556298792) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1099008059235991647) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 101160438923312) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 1384489) (lf 9298239977124063477814) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 1044936275599491084) (lf 131405532684431) (lf 131405532684431)) (lf 8389599349) (lf 878304193193394216))) (node (node (node (lf 1409392645) (lf 1080963973643681816) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322978) (lf 8043744303011894837332) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691792317210438565912) (lf 1044928579017981988) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 8658067569)) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 972882534281707562) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 1044953867785797668) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 270351) (lf 9297978763947629002798) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 81369229328396) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 1098986069003108400) (lf 16980484325) (lf 16980484325)) (lf 3482023)) (node (node (lf 57727649128457) (lf 131954281152576) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020455122562727954) (lf 134148203872268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880279) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 963883575726948376) (lf 11208351879) (lf 11208351879)) (node (lf 7852204069) (lf 909801897895477256) (lf 7852204069) (lf 7852204069)) (node (lf 53332555817045) (lf 846774590507466788) (lf 53332555817045) (lf 53332555817045)) (lf 3187075)) (node (node (lf 1237015) (lf 95668786282536) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 891820484734795844) (lf 4362575931) (lf 4362575931)) (node (lf 7986815079) (lf 828753596270444582) (lf 7986815079) (lf 7986815079)) (lf 3195211)) (node (node (lf 2214830105) (lf 11677925422) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 129749620129804) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 1098997064119550000) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 1008911877701107776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 81369229459476) (lf 51132995625029) (lf 51132995625029)) (lf 8255135803) (lf 12483584058))) (node (node (node (lf 909820593553129611) (lf 7084306414808068325404) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107957927) (lf 127550328922124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 891816085010481188) (lf 1827035) (lf 1827035)) (lf 3490073)) (node (node (lf 84628054252200188107210760) (lf 8265006128515753967656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187741) (lf 1098989367538212938) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044840) (lf 846770194608521258) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342675)) (node (node (lf 1466531) (lf 7822257256844736544822) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 101158828245004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663525096) (lf 7969903268128231079992) (lf 140753663525096) (lf 140753663525096)) (lf 123156241842200)) (node (node (lf 4093943821) (lf 119861129461846) (lf 4093943821) (lf 4093943821)) (node (lf 117112149942421) (lf 81370034864148) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658419772) (lf 1335416)))) (node (node (node (node (lf 1138823) (lf 1008898681950502936) (lf 1138823) (lf 1138823)) (node (lf 62125695688745) (lf 8855401038958056620110) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571222) (lf 91264834125860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105595)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 6375997476) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 1098989367538040868) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 9298140890235679752232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 8707628889501600137224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 1044936275599491120) (lf 16846250187) (lf 16846250187)) (lf 3228003)) (node (node (lf 57727112241189) (lf 8855301948771138011194) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 891816085010481164) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664576213) (lf 954855490918711336))) (node (node (node (lf 4630814725) (lf 954868679756480536) (lf 4630814725) (lf 4630814725)) (node (lf 4094107699) (lf 8265123247394833252438) (lf 4094107699) (lf 4094107699)) (node (lf 123159866687700) (lf 101158828245028) (lf 123159866687700) (lf 123159866687700)) (lf 8658034785)) (node (node (lf 1677893637) (lf 138548935098396) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648939) (lf 5369225264) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 134148203970596) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 778263) (lf 8264979110216524578862) (lf 778263) (lf 778263)) (node (lf 1459221260487139394) (lf 93461307228172) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584210991) (lf 972888576092618800) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 128105521160329) (lf 8043708263219759530048) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361361107) (lf 134148203970572) (lf 133605361361107) (lf 133605361361107)) (lf 16577650871) (lf 1135002774548742190))) (node (node (node (lf 13356032135) (lf 1008922871206674456) (lf 13356032135) (lf 13356032135)) (node (lf 7852236821) (lf 81370235961356) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057749) (lf 1098976173398310948) (lf 68725987057749) (lf 68725987057749)) (lf 3326211)) (node (node (lf 5838921751) (lf 8264925063722461151272) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 107758515617860) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 8707908129171172032550) (lf 16040927463) (lf 16040927463)) (lf 3342667)) (node (node (lf 6509830169) (lf 8855392014166615818286) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1062940778772611084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 7969822200036403380274) (lf 62129722695729) (lf 62129722695729)) (lf 3408255)) (node (node (lf 7315267627) (lf 117661569302606) (lf 7315267627) (lf 7315267627)) (node (lf 51133264076869) (lf 747678905225494548) (lf 51133264076869) (lf 51133264076869)) (lf 16980598971) (lf 1008911880586788928))) (node (node (node (lf 9961593105863866925062) (lf 8264898035527627112476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669479) (lf 765693306889125908) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800657) (lf 103360267517988) (lf 53332555800657) (lf 53332555800657)) (lf 3359007)) (node (node (lf 6107144219) (lf 113260972589096) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 1062964968028889170) (lf 105565801365660) (lf 105565801365660)) (node (lf 131957033582820) (lf 9002983978956046925866) (lf 131957033582820) (lf 131957033582820)) (lf 3178841)) (node (node (lf 88859811120685952419553314) (lf 864791192066850870) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15839346884) (lf 127550328537100) (lf 15839346884) (lf 15839346884)) (node (lf 16577896691) (lf 972878680488017976) (lf 16577896691) (lf 16577896691)) (lf 756694358065217564)) (node (node (lf 11068532865973654683660) (lf 123159932829786) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 134704738771093) (lf 6936804515414115024916) (lf 134704738771093) (lf 134704738771093)) (lf 139105067245805) (lf 1008919577168183374)))) (node (node (node (node (lf 1204363) (lf 864786790262095896) (lf 1204363) (lf 1204363)) (node (lf 7583834161) (lf 8855419053356566134862) (lf 7583834161) (lf 7583834161)) (node (lf 66526963769431) (lf 1098969576328445988) (lf 66526963769431) (lf 66526963769431)) (lf 2056439)) (node (node (lf 5570453523) (lf 105563585773596) (lf 5570453523) (lf 5570453523)) (node (lf 8120639513) (lf 122610042732580) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 127550328799268) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 85837127663780156267462668) (lf 1080956277599633448) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728417) (lf 747678904554258444) (lf 141300197728417) (lf 141300197728417)) (node (lf 8389533805) (lf 891816085010481200) (lf 8389533805) (lf 8389533805)) (lf 3211625)) (node (node (lf 57728185999399) (lf 8043744288718243676218) (lf 57728185999399) (lf 57728185999399)) (node (lf 184725470322766) (lf 1044938474622779404) (lf 184725470322766) (lf 184725470322766)) (lf 138554908754132) (lf 1008913530189774888))) (node (node (node (lf 1105927) (lf 13825064984) (lf 1105927) (lf 1105927)) (node (lf 7852236851) (lf 1080981566367072342) (lf 7852236851) (lf 7852236851)) (node (lf 1794139) (lf 5369102372) (lf 1794139) (lf 1794139)) (lf 8657838145)) (node (node (lf 117108525670547) (lf 954848890963263516) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393259) (lf 122610042732592) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 828753594659766310) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 1319055) (lf 8043645202929371578414) (lf 1319055) (lf 1319055)) (node (lf 15369674949) (lf 107756703219724) (lf 15369674949) (lf 15369674949)) (node (lf 16175194319) (lf 127550328799280) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 127555698237576) (lf 9298113881832055013440) (lf 127555698237576) (lf 127555698237576)) (node (lf 8043744303020015894674) (lf 747678904554389524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 113643749955258445950943288) (lf 864791194952532022))) (node (node (node (lf 11342520453) (lf 119854821228568) (lf 11342520453) (lf 11342520453)) (node (lf 11363716799950966112276) (lf 107758515421196) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839492374438441861204) (lf 101160438923300) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326217)) (node (node (lf 14429642887) (lf 7084369471799921393704) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 909835982755938374) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 972870983906361386) (lf 16040911047) (lf 16040911047)) (lf 3244369)) (node (node (lf 15100813469) (lf 8265123225404600696878) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 882798990016725004) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991998988336) (lf 846777890384609336) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 107214061027352)) (node (node (lf 4093992973) (lf 13825409102) (lf 4093992973) (lf 4093992973)) (node (lf 64327403610133) (lf 8707628896098669903892) (lf 64327403610133) (lf 64327403610133)) (lf 16846250171) (lf 107215269593152))) (node (node (node (lf 1695887) (lf 7084333436405832597532) (lf 1695887) (lf 1695887)) (node (lf 9076653869361651925142) (lf 972858889748545556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668568) (lf 909835981346619428) (lf 140752589668568) (lf 140752589668568)) (lf 3309863)) (node (node (lf 12550643867) (lf 11275272232) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550108) (lf 1062968272133914712) (lf 138551351550108) (lf 138551351550108)) (node (lf 131957033582760) (lf 882803388063301680) (lf 131957033582760) (lf 131957033582760)) (lf 3178845)) (node (node (lf 96218610196615) (lf 131953610063926) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1062947375842476044) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707836081472738623544) (lf 16577880275) (lf 16577880275)) (lf 819744752848519196)) (node (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 7969822183543728963604) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141304224719037) (lf 1135026965952036954))))))
set_option maxRecDepth 524288 in
private def p20203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c09c46738e2619ca352c7130db119be389866e80171a9400546638d4a198a32fc6a50cbd1b8e38486e28e5b1cbc396468f8e821a3a379c7410de51ca63a7874c8d3f1d3c34f468d8e9e1a3233dc7550cf5195e3aa86568de31d54378469d8eaa1a72349c7550d251c6e39487368e0b1ca438246fd8e521bf2381c7390e051b7e39c86de8da31ce436840778e9201da37cc7490df11b763a486dc8c9b1d1c32646e78e8e1b9a30ac75b0c291c663ab86148e2f1d6430a467b8ea61852248c719092119e638b84908cef1c6c24841398cf604e2332c6790271195e33b813880ef199403b400b8cae002a326c64d00150abe18182ae85670c0c15942b586060ad2205c46908150e26235838886bb0cac1ae435f86560d7a1adc32b06b50ebe19683ae88f3119423c4c0582b23012237c30b1bf50d061978340819b11bc066432582ca0c926f6c16b1bd937a61858de887870cd41e14db989ce36e26d6c63f1b5938360b08dc49b77161c6dd40f9860603e26b0c3291ac136c62378db09b370c3c6cd4d9989863662104c30f0411071e0b681c6839705b40e541c982da0722222c46f08890dbe199836e8b4b05bc2d2439388e60e4a1c8c47307210e5e239839684fb0c3413e4281861a0a02141c30d05050b2e18582ca858b0c2c16242c386160b0a0c5c16b031506360b5818c839b05b40e6422d82de08b2118c16f04610f1619a83c4877f0cd41df418782d6061a1aac33106a9106e238841a883311c420c441788e2105a13dc30d04f509fe186827e907b0c2c41e423582de08d2117c16f045d08ce0b78232839f05b40e7435786620d5a1a9c33106a50d3e198834e86a30cc41a8441388e2104a20ac47108290c8618483209c1714fc46f444d88de1132224c46f0891111e2378446889711bc225448188da120223fc46d08fd120e236848298130cc46044dd982da376217ac15d05e936962388da49b0305bc6c04dab861a36aa376c16b0dd9013e049804f031138260758e078e1a19b63a0866c9c0b029c06546f58e261bd234bc7410d2d380e2a085669b13148c29484aa9813015c2738356980f02140408026867b0c9c19e4c0588ca18fc23c43d587aa0f341ef83dd18090f5660483d507a6301a604cc0907ca3622700c30f00fa366a6ffc4bf09f937f631b842508b237cc0a98715023619d635986749bf7175c162447d88ca11f21a0c03b068137e626e84fc9bef14f429d84aa9beb1c3439fc7410e7d37ce232815308b211e26f8c4dd09f10b1e18582c68787029c1e14def9bd637b6025818a9bd71394270862a83eb07ac0fa8b3887830cd405383c09bd3175c1634de7866a0f026f2c7210cbb1c2432e4de3807201826f0c33109b60d4a6efcba717520e045d74ddd82b60bcc6ed42c986160b226edc0ff0251376628d806d0399375e316858f0be10836187820c9bab12cc2764dd38a9215142554339864e0ce26e8c42308422802192c64b0649373e18585790afa0b2a35ec7090d79373626286030b39199e352866691c3139c4704dcb884a11e26e4c6450c11371e32581650645371603e809085eb0bd46e1c6450645370629b851f0abd18ce31983169b7f058419144b9864e12e419d448582c636da04ac64b0909023e04a813f011d12162368165090936f603f808c9b7702b41e2426b860a09aa6d6c3011b5936e613788e08d0b1d5434246718e16174e3a786708ba3174c2e884aa9b6f01f40494195987e330c0ca8b189b6b144c2a6418982d60622470c16b11c136ce1848324872b11cc04483949b6317641db84489b5f1abc388c7130e2136b60ac831881f3173c07c82b29b530c2c2ef853b0c5536062c380ad046135fe03e81610115358626a80450691355e2a0856a99d735fc6c0849b092e318c12c825504862e2c5ff8d611aae076c0528233056e33aa6bfcc63098a36a46bf4dab8b6e038413f4da983e62e2a6d3c5630ac218aa6d2c5b701c2105a6d1c0ef1b4317146cfc66f0e261d0a6cec13f027a083431182809b37150410640cd8baa1122063c0cd0022031a6acc46d09091bb626e81b304ea014c0c5456f8142030a2b4c5690c3615ba050c0a30142053233ec6ed0cf90e562a5839484170c3c105471f82de3562340c4730729196632c86808d931c2436446cd8e661b063a386cc8c9f193c36046ed8e8e1c72329c6530dd91946328871e891f13b424785948d87194436147258da21ce437546d58d9a1d1c3924207861e081a32ac6550da936661fa8d949b2f1d1c33e4d95865e0d026c9c0db01be009a06ec0dd01b2009a191c309064525de2b584bf0ad9238602b818a91bf11bc1b18394907b0bbc0ae83228b4b0294118459f80ba017c013429d8b4a125c2cf428985120a64143829511c10a2614e8977051223ca14ec28d053a237a418c831105320f414f828d105120f64188977051620f2418c299050e0a5c4184ce196d22d640f98ce096d3079c0f281d116d1364659c8c4903c230826c7ccb1188607b45a44d5b997a312c0f68b509ab302942be823098af04fc0a28128847f05ac24f8229031908de11b823f1ab1313e5be8b3d04862e8a11fcc4f18fa08e46ad4237847e092c11b824718ad187630e861701fe0b1a627c23b049e313a6accd8f047f356411f825518993566635823d1ab1363e62c8d550486358a6c6c159062d) (ReplayFast.packedGroup 6 0x3e62e7871901f13c2e02580609b770cd46dd4f0988da11c421d4ea1809a0d422fac6310be937d60b581ba8db3119422b858d0db237d42e0480f9d4222b2404c809101e202a783c3ed06813c1672284ea89db16f40cf84ec9c1f04ec7074f03808a05e272fc5ab1cbd1a7e34f82b29dfb144477e4f018c42111277fc2b704de08b277ec2b703993bee2dc842c9df30dfc1cf4ef7887e0ea277ac5b71d2d3bce3a6833c9d4b00dc7524575862e3bc42e0409f813e15d41d74ef18d621d12777c06508820d7a776c4d10aaa13aa775c4d11dd3156c2754aa995522a32771c4d109d52aa65548ee31dd22ab40ed8a5c9dd32aa477181e503a22962773c4c107e63652772c971052626c2771c30b061a0c3c76bc1c91dae071a770c6970cc93b7e0698e8f1dbb367c0754a8d861a0c244188a8c9db7128c2ce4a8d854e2a32719ce330d313b66273805703193b5e24e801703190d0e26883429dab1034769c04d06a93b46033850906bd3b3e33780ea9b3300f46cc4ecd86160c3c7184ecb8afa08ba764c01f019138f601e8e3c9d8f15ec26085a0869313440218348878310341e0432d8aea027c1964ec5814e0322761c4c907e60d0271ec4c91c792aa61868309054e20c45544ec1807a365275fc4c906813aa62618340830f0c34187804b030d16162118ea8877b127c1a983bc841305b40b58208877b0ef420d45398b0a14e275ec5cd0be53aee2cb85991ba53ae630c84189d6f058c3238d589d6b04fc340412982b604a2759c10b0bc21122758c07900f6009a757c64309053ab62da82829d570834714861b10793aa606985a908153a9e34b86a08e331a7c38c4ea5897a0cf2751c3e908353a067408a049d430e64459411d82a603dc229811d08f13a361498e8c9d3f0a4c06885ab04d92dde5bb81f303da311a5bbcb7703ce2d3274ece9d16de079c59d4e9d83e607b461b4e9b972207946344d539972354c0f28bb89d33211c6e889f09d133a244254d8f9b1e3a640f981e716e93a666a681e517653a5e070841a9c0f055c703480f88a2203a74ac15701dd3a4e74889f50856210a748c41f0842212a747c5a90b813a360688e849bb700ec0304cb583da32d207ec1291bb603f40e64e8b884e27aa744c42510813a1e007801700c13a1631b81570856381a164c0ff0591007600c801b003a005c0ad859f00f602322efc6170bb6177c4bb84aa9d07030405f80269c7f072c2a18e3e9d030e644ef4e7f8a9602241cb4a8983b62a226f7c0831bdd39f661c8b7103b6336a72bc0d71cad39ee1b38374814304940504e798a22072a73bc1cb00d2024273ac57d0b411cae084810b0ea20b22280c67b0e5513fe27f84930a0139ce1d884169cd739ac082822c9ce313142ce4e598a963962735cd811cd608ba737c519039939b62e585f29cd716142244e69840e071406e40fb844e301a05fc0fb017d03e611280f89cc7115c0ab8e629cc3035c7304e67814a08b2732c0e10831398e21384790e8e17c2730c469060616b41128e5f84d6397634d86149cb7301c10640bf817e049a72cc0890419395e2d6826a86d70e546ec86be82130dac084844a9cab00640614e5186c639423acc759022d394e06b85ad0e2d394630b861b1c9f112c726c1450d01391e1518db30c32186c7234e4b8cda1992724c1450895391e0be820d02920a023a9c4e700ae0d5235fc0890ea5198e33186be9c8b194435b458186161602721c0390e82009a720c74708f138fe28d86809bf717546fd4e3d87f2365271dc0a501911d460e581c70a361d4271cc64b02ca120a71bc6431c2536fe3248dbe85b703ec07e859e856b03d416d82b49b8705846e1472b8e56157a71ac5af0c5516062ed82c70a73160431542018a720802719c71108f90eb622d863107590ad62e682b49c6314440e44b6383ca2d8a717c6471c2538b6324856c8d531ca435447318e62157a703c47d1c0e03ba060c0c1024d38ae321875a9c53081c10685450399389e2ea8e109c4b0c5c3ab80ee9c4705f44184e218c8e1d6a70fcb4516c607445b94e1d8bb6040c11582ca9c37360416547518216112a33ac6750ea136f60b18dbc9c332d940f98cf49c2f012c0c44e1589ba0622709c15f090538461d884449c1f05140464dfb86c6112a6f7c36700dd18be1b18394826b1734317853703861cac342869d026a08026e5c3631b83042c2f0844a8ce301f4105411d8ce204723aac07d0ea9367607a811c9b1b1754225475b82c6120a3acc5d30cd51cc6398847c8eaf19bc3574135826a0ad2398c7110e611d562a0820a8ea7152c105474f8986136c27e474d8ca61aea3a4c7290e311d1e394870a864b0c241924741808e01240a64739897e13e238bc1390e2d1cde29f83968e5f116c23c4713815a161c119448f8962123a384c16b1bdd1b6631b8dca8c5f18bc6e041f583e207d2319c3010c651ace324856a88f705046ce431986020c62100c30704010d861958360875b119423d434386520d0a1a4c329069109b6182826c82f705a40bd417782d205da0bcc16902f105d60b4817484d30c1413442b186060ac219dc3011b190c5e1808316862b0c0418a4327864e0cea19bc327066d0cb619683ac868b0ca41a2434786520d1a1a5c32906950ea619683a887570cb41d546b18d661ac2351c6b30d451a6e359869a8273)) (q (ReplayFast.packedGroup 6 0x87c109855703ca07440f38c691f563ebc0dd8fa91f67186c7d8cf6d1f113ebe30d8f6d1f5a06d407d88311721368603f8f3081f7017c30d8f6d0936188c140814301f636844a04fad8c363db40dc8485040605f44188cec890b12144a04fab8c363db40f3853302ae3c8c2ae84e903763e247d4c20316d13c8e10f839911b2152c4d2455d8c76157423e4daf82aa02cc16f8f2301d936860b18dae8933156c6d040ad8362126c24c8ef501c20a0c0568713038a167a7d2c43d076210ea7d0c3eb08353e7e21586371efb03bc6cf85c0917f2e9445f8d970e3a3b8a7bdc0e105012c5e0f281e71772156c5d64b15962e080c58a4f0389aa3c0a634cf77183705847cf48698166039a090c61b0eb5047e08f812b024103c61d88eb281db03c409680ec90cb04cc08d45578c36155c7b688648843291c4348421147d219660d8f7b0aae017463481b51f4231a42608d5b098625a45a7818f092a124c6d7816310ca3df40fc854b06a63e940bcc4d5008a3de40bc4865880610ec6c785bb1ba23a444324c69969e31a40dd4fa79362087c5024daf892a124c6e28dae9efb072c036837681f7126424b862308f60a0407d8f7d04f93e764d7897f051e212260dc5570c363db47bb4199835a066460d4f8d8c7238927bdc5571ef6186c7b64f7b9eee06e45a78c6984063e224b4ce9d18d120be4b4829f051a20ba4b4c98d051621a232dc969043e084c32d49699ef6084414c89689ef720ec14f89d28cb7196c14f881e969f3e345a74557811e3dec0f58f9d0aad3e7e24a84931c1a36be6d780909c4b05547124557811e3e7c0d88fa116ee01740c784ad0aae134c4d78f8909d608442a5871d1e82365c7d288bf808a22fa7d2cb411f4707b46444fa1983a07b459a4f9f83d63ddc7cec495092638342a6831b1f3701fc0484f6f80fa0c6c7858f6e9f133e2446cc21f042624ea466c8d9043e084c10e88cc9f333e5c47e820f12993e5e109821d119d3dde7c98f769287087447548f182160b2a46cc94311e2084446c4f9580ae06227bbc8fd043626ba029c0531eed3e4e10e821f11d53e464248f8f940a10ac4ff4b4f986207545a74f8d83da075c59b4f83994207b45a24f758b2202e42148c0a8cab3e0c05c8654840f05147ba82069cd30a0c15440fb81f6052473440fb8c52189c311814d01f60a0a7c5c42b14093a267458e889f1326bc108894c9f0f055c21585ab01a218dc7c349438436083c4a14f8788fa1c347c2c66d0d2e1cfc7c241a1805606827c2cf4d01d609142e04f83817216441304f818c5a163c2e04f7f9d0e072a657ccaf033a3062376c6ed02993df606c82329ef706dc27f4f798cfe1b246b04f6f80c218a431380170e823dbc3874f7784ea062a2abcf770ab2155a7bbccb90ab632827b7c2bd1c51155e2ab8c9e890b058c24a8493090a3dba7bac2bd00d638a27b9c2bd03990ae63148627046208bc15c80a902993dc6704847c9c1f0bc4119408b9c1e05240454f6f812636be03f854c980b30146d7833a9bcb379402d4f6d82c236ca404c70f00fa022c153813d02b620241414e0f892a124c3148e0f011611cc03e854c9ed716ac2e24f69821611327b3c04d1bc11c3e03e82068abb1c3c396855c9ecb0a6414b88689ec70ba44d9465b843e084c4a241a18082068432d805a9ec301341a94f5f80663c1678283269ebb134c27541eb9eba07ac0f48b4e9ebb2cf40f68c7a9eb7056c0454f1f8406072276fc4231dbd177e31085de9cc712dc78f4d5380660c9a212c62d08492dde5bb8d528e5718c473147098bc21caa09ac2d90269061e0c387089e87135c7a14f5980660cf2776c4af1dd93a2e2158e8a9e4b12f479243e98b6e0fa2783c4c91e0d0f061f583c0875b054c1d6433b8c7e0cea39bc07f0e6d3d5e09d814501213d56108820f0f213d4e0b7816d05f20bfc7a8c0ff0595005600980151bed3d3e01c80c89ccb16dc73246d989ae13643154425884a1b627a6c5ab04d53d2e1d88f49820211220afc15f09013d1e2ec8f4680ab01541a84f4782023d161dd8448877b006406d83bc9e87142c25f84aa9e83137c1a94e9782b601ec0a648bf89a605e23b6c539046511ce239807f02990fa674b80e107d210623b5c76b0eda12aa451c7030dd5203640680b9117d20de45180bb016620da451c8050172228a79fc22504bd3cf62b681bd0a7a063279dc54309553ce61b18f379ca2120c09d813f08963cd631086809e67186c31086049e63058c0484a2f879228ba797c40506592afe2bd83c494d729ac55f4a9f8e7e1702535ca9f03ca29aa796c57d0b39047631b811c9e5713241fc8e749e5306c46f6465b9b2e196a793c04b1bb53ba625a81a71dd13c9601b83269e471d5c18b4f1d9e3a232a790ce451ba93c7e2f585948197007c0654f1d88a62922767c0a501850d1e1c083468343134c02081a102f1392e28881cc8d23392c0744677801e073232acecf0d210026220832b1dde1b4c32a86530cee00241d74f1b898e365278cc5110a613c5e220809e9e2b09bc38f4f1393e20e644f94347808a13541a34f1181a6055c21086311c1211e2787c4971b293c3623884731d41219e036851b06dd21867408a008d531aa42f74809856e0bda38cc283054d0806404820110ba116c430420188a61154433407580ea08022e7c6f90d6d) (ReplayFast.packedGroup 6 0x1c3434782e90172164c2fa81e704c1383e7a085ad0835168e2be85a3095600947074b138c06168a0d2cb13034a305a7e7c01b06a53f3624f84a30a99219679d8df68ceb02d40aa82e508ba18cc35586af0cda19cc432411b823619d46eb4fcb81a216ac64f4fc982b614b47e1837d1eae0fe40934fc78a5a15a41be8ea9011d3f1608381ca9f87188430d8fb49f8318c4059845b1cb93efe07083b305063e5477a4fbd811e02447ab80bf024e00e47584fbb829202427b2c6210c4608a47b282829f73038414185ad1dea0d4c7b0805101253ede29e853b0c46038414185ad087a105a32bc6690cae01cc0484db58c420ec477a844509be0d8c6da4f3b8a5a3cea7dac52d0c093726310852d1b913ece0ab8e8c9f5b14b42b44fab8c5a054c72b4fa986a63bd27b2c14305953cf60ad8f9a9e77188430d85970c093b960a780b3193d1576215815701a218d47c380b30ab615740754ee38a1614c2746c0d10b56389213ec16b02de09f272fc6210c36181a72bc2eb1cad39760a784790e1a1c2c33685d310cb21940754e5788b6163c307c60f08f113e626b84f89c8f135c27b4e4185463db2719c5471e751a9621e8da487131d0c39d86a50d260e240bc826c81af1cfc06b858b1d1d389605c8591193d38260be8cfb01c23d8414185ad1de933ee0be81bc8de70ecc06fc4170826037c1a941a1866a0cc4209408b81a2203404581a11ed516b60b783350b0e12aa205c2a31c8e05f423d40d78b5a035c31086230de61a5c2054245848a314a66ac42702ae02d47048df2995f05b40b5870e8b8f171c657460b9b2610622e3c1a70b8d102e2058e57074e088c2c445c7832233522e1c5c70c16170a67cc3b30825251e67d894691db33e4107821111d9388e29585689bcf16442c7890c8c1f1c34385873f0e5217043078dd691eb3a2447a4de580d2072a47ac43d1b1d086e10d8211041e23d210dc947043623724f6ca090b2227b26cec5cb01ee17c433a811a99f725142c6893c99f324f410d88d0902f205c107882291e733e410788f299f3250410d88d699e70b8c15086329637024c03d8f3c8087010c295856909860df240fc58f16352046408821b041e207a408c8110422204a479c21111dd236e46d821b041e251246dc8db042223ca467c8cf0436083c49d48cf919e08444754b6988762da421e4ced87ce106a5b4c3b11de9013e70b804e969f2da45a7442582ae10942c6860f0e55339e0e1822519cd327e76e85c098d30adc0e44c239256089449b4c1b885618dc23e4be188d617341128bbb81a2397a5dcc0e105052e960b28eae9723053c316845b085639042fa4b7f843a084c40841a183423dc25adc5ab060a186c299883d05ea268452482250b9a18b472e8f4c96af07945dd40f9860a03e25a8c17d03752cfe61981d516a12c6e2f7860f0b812c5e58b81e303d22d1258bcc7303ca2e6a51fca3f167607445ad4a3f83ca0754611494383aa2cfa45fc21d11fd010e60d8042901b034431a8e8d1d2a156c2aec66f0e863daa15cc0b31019010e0218f76815b04ec22440438aba21242ae861b00861d6c7c740438c361d6c4a1854b117e157415c80590086188c0568b1b162e291c7408a3f0c7e034c7b28e06962f188c02182b90aba22fc4a1854b015a2c6c02c8639054227cc0698b169637124c7b08419019e281402c863905422c5e7128b1583c607a45a440ad8926152c7b0807d00b2188c21d80ad140a0a844bf80d11f1a0b8441288b2928722fc108855d129922fe4d7855d843e15744a1483b996607945da482582b602422aec121043e157479189ac8abb087c4d682b90086087c7c4855d106a124c2a58f610c76087c02c86231f5e381c06880d3135225c4056c4bf02fa02b40dd455d9f1212fc1428e23037502b6056870e835f15740d781a7162120260a182828eb303447a6468782a60b5c6ce456f889611140828de68abb327c0d28b1a85730ae47bb455781a202cc2ab408b82ae022a2abc14f0eb203aa242cbe103a22f5215ccf89008612fc0de817d054e06fa045ce9f085638ca021c4970c52189c30d855718d2079c0f280430116017c2ae807d090a3db40b082a306460ae44158b7f044a09044198b33107a15ba242c043037303ec424417f82fe084c10f881e82ff20ec1088824811712146bf855718d2079c0e88485011607940f186231f52202207dc21f1069022e0df81b90982080c67d824f19d9010e2ab81e503ce31a40c78493011603ec2ae81f90a96010c18882210d0e365c6bf81b11ec22d5c7818ba4808715742a581f901f6022c2ab81e503a2079c0f18c69031e12b42498043036e06c47b08b57117e2ee2021c54b031e12b47d581bd02e605fc1018b151e8233e40168cf300863794771455d98363e22242cee51f1103ee30d8f6d0116155c0f281d103ce31a47d980fb0376080c0be8ced135e0a3c4bf40fb89822e441278bbc811703ec634848501162c5c2ab408b82c206dc04544858aba03ec10f82130aae07940f381e318d22c5c0db84851f5706cc311880990122e822aec557162e03ec2ab81e718d213a40db855d1dcb0584045455d82ae087c2998f231f5e157207dc61b1eda087c109855703ca07440f38c691f5603ec0dd8fb3040605f47728cec81f7186c7b68faf1f5a06d407d8ee517213ebe21589b09f57))) (q (q (ReplayFast.packedGroup 6 0x3ac2c586691cbe1a4c1788f4d044a24e2188c2f50086186c0b08f6d1b86390414282cd05e219dc188842b0c6e18840598e5d08a6195c79d80150cba37dc011878b018617d232ec335066611143d846579066031c2fac171178214b40eb8bd2862310ac31b815708ca17d449c80b3060603d472e845312c236d44ad822181a6195c07540d79b920bc433b852d169d02de04584990e22221c29f861b1eda0a1429980b712ce22244a9862d107a11ac49b83030b9a035c4958c231775035e021808b09321c4444380b70f6a1ecc44481610c36390446b81711f7a259c2c7853d053a2554214888c816f022c24c87110c36058419182cd1eda0a1418886370856035c15487f1031e0884344865d129225440c781611eda0a142c780b711a21ebc7de40b7885618dc0ab887d0b5603447e585c11f3e02dc39d805b0d26010474f40d78116126438888870c36058419182cd1eda0a140218e4101ae186c72081610646188c45f88d11f7a234e0b5816f1f760a0a468c333065e0dd245fc53d0a761df43bd82fd0b8b12ac73b804f1ec9035e31b81570a7a171414e88bf12b2035c4ae804f1f6d22fe215853d0b1e05c4446c04f1f6e10dc65948878c36010c4458ee3110720f433b8b4e8e23186c0b08323059a3db424c808b1106043416682850116010c17e894b029e1c423dcc0e10f6f013c14147118c6e10ac28f88870e221ee43db8df70166397422983ad12c5221e31b8e5712b1220e142896512d620362158fc08e2310ac7d545c58b8a235a2fac96512ae147e31b81188933022c46c808b0426253c28f8e2b0a3e022c10984990bea186c7208f6d050a0bd40b082130e22222443e880d1f0e01641cc809300fe220a388c61b1c82084c6e182cd05e23db41428711126e24ac61180f50aad1c4630d8e411eda0a14109855d124d126630d808b043a084c28f82f51b860b3438886351eda0a142a788d7055221ac0ab842b0166397422988d51b6a234c2d480d301d612647b847118c6a3db414288331c821c44214842b12a91c4631a8711111221f47d988848e2318d40a788870e2202d449585911f95221e4aa855d125120ce46b88d10e2221aa28fc08b0426147c4a746778a2a072228fc1210a9e022c7c482130a3e17d6215894a8a3f186c7b682850c6a084c10e851f11ae259c720892b0b5603442c785c10e761a4c1358c23107a3b94444451f8c363db47cb8e410cee0a140b082130a3e24bc3dc87b70aba3ef4446451f82ae186c0b08323059a3db414286350426147c7e0858f0bea306c23c855b073211442e1873d0e5217bc2e68833107a3e6c49a483391060bf46e588868cef058419182cd1eda0a1431a8213043a171472086770fe3055c2128e8d125d19de494880d0cd7016404745c591a2109446e41198856055c22c8711016a37cc66a81e90e1604cc2e981188117186c3ad808a81af034c2d48429053e3892045c0d7011615044ff45899dba171206bc21f01ae022c30d875b1359035e30d80d701161d6c42340d78c361d6c04580d71401155e05980d1029e03ac2ab866b03ca1a3412d45458b9a18b4730415d8c3605746d9828501a22d6a06bce390116150406b89fe88fb18b423e40fb83ce079459940d781ae03ec205808b0c3620f417a8f6d050a18d42a585330eb6081e4cc8a0312fa276c1818be081f7010c2a082f51dc6186c41e816106463db42a28d7f169e19dc7b740d781f6035c045861b02c20c8c17882cd195e18d402185891c56152c31085330c4626643f5897d13b6374c75d85ab08d603e410389f68b13186c7b682850c6a38ac2a4c97d1162279c2d580d1029e10a4712447d829e10a405a858d1f9503ee09080fa875b0edc75940fb81ae186c7b68285195e18d4045804301f615242a586230fd625f44588a031ba616ac068814f0166163c64f841d0de63a6207dc08b087a031c14e8f7513cd035e30d8e410116048410e88fa8117022c2a0884901ae022c07d40d78116212c045854101ae2122103c3b71cd6162206bc08b0a96035c097c399107d035e021808b043a205465785490a96188c3b48dd301ae10747448e910de6210a06bccaf0ed2374c205882b0c6e186c0b08323059a3db4142807d0a9218a43138d7f00ba017c794870f040e053409780e31086007c06b8e291d561c341788807075a2132097c82b0b561da42a5883f0c6e11940fc86210a66188c20183bd1b2604bc0e285c1045a20cc2c5859101f2162442083b11089022e0458541140a022c10f89b10c363db41428caf011622fc205863b0a82152c74085490086188c4c087f101a2374c6bf80591ec2381c20e8e891d2233e44fa408b811638344d4854112fe11f44d749a993523834045842b008615047238b51050a15042a285490a96188c4d782dd011e382402c89f301a63e324d4ce0d0a823dda045c0431c1a3e4c10f85411c8e022c142829316a225c2045ce0d1e46087c10e81f91352022c4b849a9808638347918f93043e150472385450a92152c3118cfb1c12016474280d31351207e74e8e9a8117055c60d870d0e7e10ac31d808a8e23335409986308beb1c2c394870d0e7e0ba42fa4631816a37f22fac51f103d11f6149842b02ae18dc1c482dd0d560cea1c4c0d10b563e12097c7430e2211f4097812d0711115e0ab8631084e115c23c870b0e52) (ReplayFast.packedGroup 6 0x10c310842b023e075c15082e3180a114432e87af1bee188460284510cba12a40ae888083af1eac3d6887f02bb056c7de411f823a022c021811f05420b8c2128948823f14ec31087ab0f5a251c49e887f1bee056c73b8f570122023c03c811f12620b2470e82cb059a167c11482890849047e2e682d90e550476045811d1c42053c4a0896705420b8467986ab0d4e1a3c08d89550d3a010c3d987b51bee053c059858f01ee09844af81d1075a0ad449b411b8542046a08ec08b12a210ac31b814f021a010c176845b08f21c2c38a85d30e521ac408e8cf3127e1eac3d68df7023e0eb417d8677126233bc34381e11d79047e0a786370856116c23c87150d6233cc38585d305da251c49e8b91016a07b408f411b885219d207ccba5002902de71c8015802a022c0678dc305e219dc166861b1eda0a1406b82f5016e010c07c88b101be046c4cc40df8a7a14fc311841d08523a6406f87eb13ce1fa41d98df6823703d40e180b302ba17d43e287c710c903e66e182f105ea083c021861b1c821e743cf887711ca37dc05981c31e7603e44834015885618dc04580cf1b860bc433b82cd0c363db4142816101ae0bd405b8043002a0aa408d8897111e034411287590d321a4c337873b1d2a3dac02c84e91635046e21586370c42147c08b80b31cba114c08d81c302ba3cec0eb8335066611143e141d78f8237da0aec0c7087a2f7208dc7bd0f7621944b740159b860bc433b82cd0c363db414282f5041e010c720801510da1ddc3bc81c31bee046c05c8f3b10e5046e79d887301f3031c2c88bc1090a079c3018bde802b10ac31b820f0c42147c0598e5d08a603e40e1815d1e76005419a8333088a1e6a00ac0151bee008c061811a82bb031c08dcbc10a5a079c5ef40f98f1a1e3c43288e281af033c17a80b7041e1264045861b1eda370c14282cd05e2035c48c88c7134239040e180f5131208943ac8ea7055d035e215863702ae11946e182f1059a186c7b6828505ea083c183853301ae046c4bf85ab07121a8408b889d0386089407c8759055e231434c80f30dea03341d383b10b0a230a08bc1570c6e10ac1c4870d08f21a0c06885ab08ca0c1c059811701d6162c3348f330d26147474f875903f607f41218665021e07da08dc42b0c6e055c08d85ab01a2389445e86571339046e44a851f130d035e215863702ae119430d8f6d050a0584720887911ce147c05980f51212397422989151b6a088448840cf81ae022c05b80cf1b7e186c7b682850086057408d883d140614fc299862d040d046e17e8a03059a0a144588621029e02cc07b81d702360cd41998f690ff5075e0b6816f11e21fe208dcdf703ae0eb44fb40f78b96115407b811a822f02cc0a785c1193e1d0c39e81330ce61a3408b81e504c1075e316854882bb186c7b682851b7e058429e820f0086188c720891d0f3a1e7c2c78df702ba20f433b88e503863ef414e85a282bb2474316858f05fa21dc114814f01663b7c3dc890e81af033c05b820f0932186c48c81611eda3904142898901ae05742358f9b1445035e24c8a490b1e18b4463814f01663e3c7e540cf819e02dc24c808b0c36075c0b08f6d1b7e0a1416680d70cee0bf412d82350b8a1fd43f98fbc8b8b10ac4f68310846b022c33b842b02ae010c310858f076e114418882351f7a05bc254859d0f82339c3e74235866a00942538f49046a16743e18ce70fa10c4614e843d19ee0744659425b8116126405b80cf03ae36fc06b82fd0cee058410780430c36390412d88e903860c4414e8de70b4730cc0f28b6a86231e9c3d48fbc84b7186c7b682851b7e0b342128e4102c210ac0ab86210c46163c1db845104b6234c7de83351e921e6a12dc29d11c61e643cb8905038637dc7a3843719ed035e045849903ae14ec29e8dbf059a186c7b68285041e010c310883d04b622dc212842b02ae163c1db80d70efe1e04448831109550ede2c786370c1d0c46228889302160edc224425b8c3620f40b0853d0a7639043bb87790b89075e30d81d7107a19dc0218ee3169d075e7b6828502ae083c46588790b1e390444a80d78b5603443358f9e819f02dc10784990116010c30d8f6d050a147c06780d6823b116c31b811d03da39b2067c10d0c36058419182fd059a3db4142842b0c6e055c31080b31cae397422981d71c82096c1888df7019e0eb44fe40cf819e28ca188c16d02de23c43fe425b866a3acc3ff41d78f521e9c4868917075a37da06bc10d0c36058419182fd059a3db4142842b0c6e055c31080b31cae39744908f1d1c822914067c10902163acc3a88e1a816f02dc17a808b019e22240a7829f05ce02cc06b892b01a2370c1788937184603d47a686990d2a19cc346811703ca096a06bc08b019e12644b280b705ea222405980430f6a14f429d87b30956186c6e18e4105e2235c33b81711e7625540638591178212140eb860317a5033e05b82f50932022c02181570c6e10ac06b888b0efa1dec29d853d09560a7c067887d0b5603447128f3b1109033e05b82f50116035c24c888b00861df429e853b0ef612ac30d86231b86390417886771e7621ac0b882cd02c20a7c3bd842b02ae221406385910172195424280cf0b461eda06bc3110116035c05b465781ea17d611285568623022c24c80b7062210ac31b8157105e24b405980d11f96)) (q (ReplayFast.packedGroup 6 0x48603f8392823318dc31c89cc822f05640a981571009042626a8008820b14540e740f99cca035a075c4df069d022e249808a81d30a844ef40d79d263a62067c0d301a225ea05fc1a10c1502ee41c814f114d024e25f8e46811712542a6407b8a2a072a027c8fb004b083c4a5401d80d6053200ac015011600741098820803b00544248e210116005400e881700f6009429688f4804b186c00a808b003a20447b68025102e01ec154804302c214ec73b853d009e18a431086270c463edc5a784371b4e3a2418885c70b1e207203dc0150116007440881610a7639dc29e804f004a186c7b682851b7e14fc021862305523ee4049810900f5024e0b0861b0c4620f40ae8091017e0524119828280f7010c17e8f650ed6107c03d820f0eba1d7c255407b90063eac40e4025904e083c40d401d803a005404588350422208200ec025003a186c0b08f6d0a7e00542968569036e024c0a4807b1e82212c296853b0a7a0054021862301763f0c79d80cf1b1e10643b5841f1d3102ee21e8d8f083202de7448e98804b38ac00ec0151096186c02181611c823db41428015004a048405b883d0a7614f429f85330c46057400e80910b3a04a47a08149020a10640eb876b1f7a1dd43b185450ec102de00a884d0c3636fc17e8121004a010c0458e41059a14f429f80150c4602dc05d841d083e1da43b388430de637da05dc0430116005430d8e411b7e0b3401281211eda0bf405b82851f56201a05bc62d0a7e14cc42988230ee21dbc416846b060e37dc2d583ad040221742e587491bad0096045861b004a20f433b8121016e00541888e89108d00960458161024214ec73b8025016f163c4f64025818e0a7400a8311090a3a2442b80bb1015005600a8119041e12640458025016e233407c891e816f009400a808b016e0bd47c440b7804a005408c82110932022c07480b701ae274c32d88a9139a053c05982e70c6e10ac08b8e5d12ea114c4e48db5138a034c76f80eb0b1619a472f86f105ee16141d38eb281af02dc01280150932186c0b08f6d0646390406b82f1050a0b34464898d1346291c07a82251f16155a074c0150232084424c808b016e03a44e9865b115226f428f89cc81d302dc01280150932186c0b08f6d0646390406b8285059a0bc4464898d134628d452380f5044a109c2ab40b79c56009600a808b1f12010c00a8ee30116186c441861b02c20c8c1668f6d050a005424c80b7149623243ad8a471f163f0200ac119041e022c30d8015004a056c07488db0f4a1e8c7b682f5050a248c717891b08ae3ef448540e9804a03a47e48fc701d3005408c82111362010c01280151c5e03a40ad853f0c46007404881291e820524082815d0b3a075c3f78fbc83af0cd419783fa82bb056c25384a91f7904167d0843a81d3186c012808b107a19dc717801501be0c444f585931411009600a8119041e022c021861b020a009446d87a50f463db46df8df7050a0aa479d887b01661e8c3d28df70a7a186c31189230eb60bf448d822908b63c447df8912804b005408281190422010c01280e90fbe1f7443240e9820a009430d8f6d02c2388400a853f0c4614b47e18569036e024c0a4807b1e82033c6c784191ba227d2067cea30875009600a8119042226c40b0808b0a7639dc5a780431b7e0bf40b0808b0a7639dc0128015020a048430d8e410a7a14fc31486210c4e188c6d38b1b00be3d8406788b50166030c0748dd102ba050c20c89f482bb075c16585ad07fd009601280231c3a37da067c43b019e0242084c4fd1f59041600a82b9018e048421e80e901bf3a2c50040cf8a7614f429f86210c4605140a4807b1c1e0b2a00ac0cf002a3f247e380ce802b010c0678e2101be041406780150a5a3f0c1f9837c820b14b46c74015802a04641088837018e3884084843d01d32f440f28b30819f046410880cf01d202dc08287e30fc20574455412982b63d5c093410581d2010c08c820f0422033c05b81050252056c108820f1eaa1e4c7de412981d202dc310812883af373c2ce412982b600747ab8091025201e47a9811d91a23a0a06fc42b01bd0416310861b10de1e143c38df70eb6229c21581570f0e1e14174829f076e114408288a481d3005408c821113660464108861b023a384c17480e8823b0ba408c821101d2056c084853b011639dc2c78310821310ac21489ba81ef0e044d240cf9c42033a074c2ff053a20dc063858f1805033e021808b0232084406782e7029e1884074810913a21f5c3ec88f31bee02cc07b8105138d0426021808b0232084417386210c6e10ac14f880d0fc61f8410d8df70166397422989cb020b36c4084810481d3033c0a781190422010c07489d10fae1f644dd862d08ba16346fb80b51b3a271c14f847d1dbe25cc4e183bb0d4903a6108842b01d226fc14f8faa81d310ac31b814f016a37cc318870d026619b433580e88233046404584991299041609d8145020a167c04941198232022c4a741198232005671080148233022c4a7811d0116010c08c8fc71f923cec3bd877d1bed046608e852d0ad213a4715808b1296053c29686210c3618dc215811905420b8418b86ab0e7e18142c585c28233010c3d587ad1bee3cec49e8637053e046208ec08b023a253a08fc13d1f750476710808b023e04744a8411f8116252a08ec11d0116) (q (ReplayFast.packedGroup 6 0x169c2ad8ab28b9f12b42b2869f0d721a6c37286730b9e2a62372c0370b4e0d142ad8aba8d732a742d3855b15791a7e54a85a70ab62ad234dc46708d21034337836313dd19be235846913ad173e35286530d760cda2b2c46908ca0f742dc83370b9e10b225cc46b08ce1592000c00100550f9623389e487a70f8457d40c588ce1194062434587a61ae2000c49708d611a423286e507ba0f941e9866f0d360e7436d86dd0c9e1adc25c8001068a2a4c53a8a9907822a72337c4ad08d6119434f866f064d1b9625686a28d730cf43a686a588ce11a42b983a88d3f00dc34f84bf15491a8e2358465073a15e419b469f806629ba335c46708d215cc1e8866b11460ea2335c46708ca17ac1e8845e818b17ac22f40a38dce1bda04fc6fd0d8d00ae0158acd013e2a141268aa680571a7c56e846b08ce00ac36d86c114e6028c2b28aee81470dc458781f3154d00fe23584670a0a0d6a015c02b018a2c32015c09f150a00fc52a802b08d61194051818f03662aac020839d00b6197c37240a388d61194051863d8d8a15c636f839c81471a7c56e84c308d219ac27e8aab09b63584571403f8d3e2b7401d83c30db6193c01f80a3161a06dc03040a387861b6c327803f0dc61c8434f8add0076027c542834315c6028c5878555095e15c4275818f00c115c62698aab036236e45648241154d0d0e235846906851596032835c88bb228c23043c982261182051c46b08ce11942638d9514e60dc41e38b0915de044c032846106ba1b0437f409f813e2bbc05186db078711ac232839c819715541cd40c588d611941cd855b1589028e23584670d820d740328a72813f027c2b8846b08ca032c1b180a313b502b6235846513b5028e5878b090d3e2b7401e80ad1b322c342aa80ad083a38e4058861308d604c409b860d014638bc4dc885514520a8464f40a39c0a03140518449019a185c31085651176283c22e8a2a815b11fc0af84810c2e381405640cb813e2c2434f8add007a119c23483c301962c0c23f815f09021864702813d15f2105c51740cb87861a7c56e809f0ae22c3c01e846b08ce366458685550792287c71780cb0c790f266d083c3813e15c45878b090d3e2b74233846514620f0c6cc8b0d0aaa15a452043c3807a2c0c1e48af91e1e0f0a04fc571161e1a8c34f8add07de027c75983f508ce11944fb8eb713f1027e34f8add07de2be41e38571161e11ac232809f07421a8e2ac8ac4813f1b6c373809e8ae31a7c1b88adc813f119c23483ab0752027c04b857104662b2201fc46b08d200fc026834515c51a7e553869b88d61194792866f8d6e171e36e839c8b4f11ac232866e86bf14141af426d8b4e188c13681730419015e02b85c68d333ad42404695967e07940e88b6a8b8f139c1a945ad8b8e16b2346c5b308311a2615f8e6e8d0f127424a84fc8d0727b42c9858f13d5160e3768d9a8aff160c2bf862a8ceb16bc3158583083519ce1f083d3194d19be792839b0af31b7c35c45778af215dc315466b836637e2333c5d70595199625f84f68cbb191c2b6419f82b6049a0c9c2971b5d04b609681930352067c607465b8a1e0dba32bc4e30c55195636c84f68c7b18f41b784950a1e36541be463d86f23c6c1ba463b8ea608342a580ea8c6308240138c07009608320d1c1910346334a1fec401157e0ff2314c4dd09ed174e71b829c8ba312847e7426b85ba3d8a11ac493093a14c2096cd170ba630da095c12d025608d2099c6ab0d4e1a5c34e813304d513ee27984f50ba1116619884fa889f113c48684511209113e22c844e826b084c09a44e1969e138208cc6350231189e14987588c2b145478f43bd8b5e0ef2307c5b71ef5182e2738f948327331c0c98c468a3f158428f460593fe27e422988b28beb106c21d45d3832e32fa27dc4df09550046008801900c113866c884e119c2076c5bc44d789ae130c27d45cb8026006c03045c587321fb22e1c04d1e8116b66218d4b032e33122d1cdd906e916160ed8b748abf1d5c18a4189809606222abc45f0e061ae22a6cdc5031112666938c39032e330223ec49908f9152647588ff05422052270cd9103ba338224cc499185a07845a4447d99ea2ecc0ed8cb087130e2423e412f825e2122227c44f10e9062627081888a8b27a44ea839913cd147e26b8738883f23fc47d841f11f1129e47f88fb0856205224cc1dd1c3111f623e88a6890b3e0c0f38bad03ca3e0a23ccc3f03e62dca21ac479113e0b5c4c84311881a10d205dc311017511f616b899488f30b84167889688af10f408bcced087502ee08b80ba884f0b84167889c87ff26b41ff89ae884b2dd462181db19bd037e74480df108d108e31e8318884318f42af43ff873226921dbc63b0e610eb621589ac874f0a84148876087130b84167889a865f0d8c1c9431788de3f146f44311822e05540a8880a860710f41da843a8437107410d42c9898a3cb211ac2351e990ae618185ab051a089430a869b0d460ace7a6813382660aca15ac7131de90abe022817a84c318b4215872e84b70a7c40642358d3e1a52110c6670e45086e05f80d6840f0a7c41a40938ac2024a06fce8901be10a44f341fd814e0fea097c12f108d07de15381ba83af09fc0d88282839f10ac3f4415d8c720c5a0acc42102ba0564431415d8856108c51e4159883e216a0a9c57d0461) (ReplayFast.packedGroup 6 0x3143108e11012611944f340c588d211944f8809381261ae40668f370cde024e01581470002000c0668433018a024c1cd83c308d60f221e1c681072204fc1a684830c8e13da049c02b0002000c0668433028e0e6c72380930a9e005455a8ac3096e14842f58ac0818b118c757839b027e0f0c1e680c50d010f36235846713b10f261e489de877f17642ee84aa828f000c20e84331c72051a1a1c53f0d01051e4f5846b13aa21044d382a1068601646de40cd88d211ac1e0836313ae0f041b18001005611ac23180cd028e0efc21983c31422164c51643bf88d611941e0836313b5051e06683c106c6000c000802b160a051c235839b142103361e0836300060004015846b019a2c140a3839b13a9051e00183c707620efc57a40cd80020ccc1e0836908ca11ac1b183cd0fee019c01584630b1e289c0668591141903362ea83b1019a050c0a3841b09b613dc7e186410c550f361e0836308d610cc4ea846300020f0c015846b079316344f043c39d5e190c2ea81411f6a19521e0c41d0056119c35c834908660f041e1859110bd0f0e71c80030056119c19389fb135638dc15088af016a184c09881370c1a16221e0c43307c90efe001802b0cd61a94585865306e21aec56c8a6f09763d621d1c07f072d0e6e58283e107c62b647608a8086af391c27b84db072d0d26233846513ed0d1623389f68687184c09881370c1a368a193c9e513fa16344fd40c58a7e391a051c46b08ce119450e8433141502362c98a2680cf13642d784aa80a315542e74003811a000c0288555005611ac232806701460f1c1f38af30d4a0e8c37440a38006019c028802b096200041a2406780a2155401584b1000211ac23280670dca0e6c3708705018a0f1c1f18d95007a29d2033c0010056019c1e383e306820f22033c02b00a2155423584650685000e015805100ce2b5c015805100ce19ac56980030b0e2b1c1218a8e811b00ac028855508d611a4232808d014619ac57885b907b20e6c379842c81472bec57983cd01450236015805100ce1554258800108d61194046839b0dc21bf434f83c707b20c9c1a2c34114a21b94550432786c21a7a046c08d064d0d0e06283a30e010c9e015805107861b843828afb0de20312046c02b00a2019c56a8001007a0fbc6ca40678962032c36e86b70ce5014603383750692019c0158051011a00ac25886a2811b019c52f8345151d01461938ad707a22b4c1f18a79014e0f1c235846908ca0e7436d864f06862b3c20683c1077e127c1b18ed5142a058c046805106ad0c9e25883e114da00cc19385c70d6d0d26033802b069211741e9c3d315a91176258856506c30f6456b434980ce00ac25883490d462b521a4c067005612c42b2869f06c21bea033c57108ba0dc40338a6915ce1b7c25c4067800200ac03383c707861b6c360863d097229b41f183488c7b0f1c57483e31d8229ea1a4cec114ad019e000802b00ce0d2435285c70dd10d26235846908ca0d24532869b14c218f41a14349868211a436f84b915ca293c1e186db0c9e0d2434d8ade8dbf1b3c2e3c6dd07850f267608a4c80cf119c23283f507ce019c37586a514ca2bcc5728a7d0972044c369870508c1019e235846708d2119436883c914c60d74033806314b639e472583951b8228742198a1287931c0c368846708ca12e457483c914f511762b8802b08ce119458085c714e22c1c36f83f507ce2a0c57b811308ba1a9236fc5c70ae22c04000802b08d611a4232834114a60e7436d864f0dce0d243528ae115ee1a6e20689e286b72b0c1ad8aa48b8f00041e3802b1b2a2c1c01e83e3150515c601585710b8e0f6458345c78ae200ac23584650d3e1bec36f869b073515c61b8802b08d611942b883d914da2ba425c85c70d9d15c6015846b08ca1a7c2b886fa8deb11ac2348a188de71b7c37d40a395f62bcc34f80a30d491bc61ec83e314fd1bb628784aa8d8b1b7c36243a38dba0e6a1b0c6df156211ac232855b0745019e235846700ce14241b046d58c8611fa290c505007e1b5429046e583561554235846507361b7437187270e4213c4275858f091a14822e7c46b08ca00fc1cd86dd0d9d000600085cf0986131c37685690aaa1b92376c4c709862b0c2b4855b0dcb11ac233846513ba27fc79c89f88d3f11a42328efa8d37156c56145cf8002130c5518a6f098e07cc585434583ca2ac2000c001068a2b6425f8adb151e079c5584345800200ac56b846b08d211941a28ad50b720f6421686fb0dbe173a1a2cad708d6119c2348465068a2b4c2b983d107521ba436e85cf8736156c558434595ae0d1434f85cf06861a6c56745cf94be119c23286c70e0a118408985cf14f11a7e5478ad115620d6e235846708ca156c1cd86db0dc61b04390835b091a3ba21a2c49715ae2a3c1f18a7907822b3c26883448b9f125c1e08acf09a22a3c1a2c3430c9e1c747748ab0800711ac23285550cd60e6c56986db0dc2193c3828343018a2b3c1f183d914f20f0456a40018056000c00040cb88d611940654003895a11ac23384650ce61ad435b864f0d821b741a1839b0b9e156c1ac835d0006018c033869f156612b41a2856515762af424b84950782103435c8dc1039a096453b46b988ce11a44f7469f88d6119425686730d6e1b741cd855b151519ce792833707c22a822e7c5cf1526))))) (q (q (q (ReplayFast.packedGroup 6 0x68c608819d18cd0cbe320856c8347069c0d1432798ce16e463543118c320b96311856c85ab392c0e4806904190b466a18d3b07ba34b215cc07d04190ad603f8342856714b43208e0283eb0b340fa81e303d507d60fa8c4903de2de2158c5b717710a7626984ec84d3127c24b84f684bb03447708626844b0ad46d54221844a088457f422595363b3455781db14cd088653381f3153507de2388e34834301f4412415d81c216dc6d5828302fa0ab20a4c5b102770ab414041378c923db2099c5fb0c55023616a808c803b071c034801c8263198c038412b86ea196c1be411b8942126c27b40d5893a125427b40cd803e003c06140cb880a3582062c381080a275a05ec1b51e4d02d62b983ae814720640598878811b0a3411285cd0c5a163c046868b0e9609742f780a30d42077415840a38b1e17343168225051a02343a585ef0a3a17c42d5873b0b7e12bc274868b1e7e3e0420e825d006a04cc051863304c61a5c13486271e9a065c269813701aa0ae42998551017a02d40628839015a218a062c17309d202540fb40b5816a025440940bd87b6116c05e822109d502d648c88ef015b19242b340a3851a0894095408d8d261a7415940039bee15b2000c4690c1a04dc098846708d6184c000858b000602b4062808d1426028c4288a21019622e405a82a11c7226da065c46b011a000c23380c5015a11a450984330ba60002046c46b000602b471c89a50196033404640cb815a046c06680030002184c23581310c1a190c2ea8eaf02763d142d084c50c12277c14c80ca8237033421c80c4819b0314056800308d611a421989d6818b000c235846713b202b404a800308d61b540a4815d0276033406283b113aa27844d289df023620fa0aec48101590526001846b015a057c45640c5815a1b5404a80030002162c308846b0262183423489b51436213c172847f0dea191c15080c5142d0336224861708fd02d605a8429193d02b600180ac80a319042cd400380a2394400140c5818a1aa40ae40518006119c06680510292192c42282a1135505262328467019a014414f885c828b0584190405188ce11944fb846708d227bc001864708ce27e4001864b0c86033402880010b16184c233860d028a107421985c10b361d1426284c10d6226ac098860d018a0c642ad8b0a828b00040a48144818b00042c58613026218342aa85590189052626284c906f9051600184670fce18640d080510c361a642408365027e024c255414382c61202066c46713f5014600181430c8600040a2858b0afa0334325841d00a210cc14e40518c26119c098860d08d228ec4e08a39029201442ba4145819a051435c414988ce11a416682e505a2230430e899e828b000c0a180010af61864188414386920336000857b0006186c30b836307220c9c3404003819a0d240a180cd000611941b1839b0762279a0a1c38d019b033423f84330006119c79c89e4819b3ce435c405188ce11a44e082a110b1000e0018051078e10e423f40cb8b160b340ae847f0d56107454f4051878e000414e80030002119c2328469146e17541e383630ade15ec1cd403f89b63b4a001c467007e27ec01f846708ca27dc001813f1ab2107401f8050818b0c6477885be811b0a74000403f811a0d8c00181451bf63ce40a58463000215dc1e380df0b3610f426484c509822b5401f8b00811b188c0018149071e106c20c8f391f49000e04688df011a000c197840d07160e6a028c46700a10236001841d08ce02344fd8051908a0a7c23389fb0002162c3098131026e183402840938a8e0d341cb408d878e10f40014051993e02d470988ae8007000c23f834880570ccc26286ec8007237c001836300a1000e000802b0af6188c0d085430a8e000c255405180021324260808d007e2b440288ad8807f024c01f8aeb152a15542d340938d821ad436786dd01963c94551408d800213042628aed06b62c2a015c623018a105c1c581428007119479c87e88003023419a847f00020234049833507761864066836d005611ac1a289d480030234049833507761864066836d00060004015846b1b2a003401e8481027a10646f0836113a903360668e72877711ac23489d706db0cd479c809286c32bf41ef8a80868b0f4c1ee8360866b11ac23289db012602340008465068a0cd41c683bb0fd238cc1e0834d077e12ac1b68e4e878338cc1c8839706da052434684aa871b11a423289f0868b024c1b1839b0125050e0a181491e6a1132193c145071a1132062c415082605243118396812711941a2846908ce27bc062808d01260c4620b80cd827a1202062c08d0c3211fa049c349011a000406280cd08fe120430c861b027a0cd4235846708d227bc4ec87e707661064340834d012503361a4808d0056119c23f8643064d0316046813f0901024e1b284aa811b024c233846513ee023406683c101260f0c06283c706210f0e04680cd07350f061c883930c4239221cdc445088e1884726414789b6106a046c46b08ca024c01580c5011a024c06685d51f4a1112062c093019a11ac2348465018a0f040a38a15141a389c5134147819a024c1e08fa5028e1a040a28446828f0f040498fa5019a3c02062c0930056119c23280c50b1e290a062c093005611ac23280c50b1e2892062c0cd018a051c3408391028a10342234147819a) (ReplayFast.packedGroup 6 0x160a278c46d0afd13be236857689db11b474b44eb88da1b62274c46d0a71028623680a0862b11b418a44df88da160225dc46d0e8112e62368dea830f11b40c344b188da369a257c46d1b5112ae236862a829b11b40a643dd82b60f72254cc5304ca306219bc4770aae0cda24ac511039211146e04487809606d470a44838a4a15aa237c4c508dd11d60068e54852b0a5441a44718072030a237c5110c0614c2236c46d08e23c2406b8a6a800f0d7c00380b488d7149429582d288d30a1409b82888193032406d841488cf130479644658b920b2a158c2b1054d118e6808d43048630fa22ecb3916da090c5bd44559a3630dc1218cfc889f131458941018202067a226c4bf0a61111e18a8126888b01b428d81ca810f021c01344398c160e5402b443387e23b1a064c4131cca16bc11840a7807a029c1f780c888433de40cc441f89e2121c277440d89be195a10ec8d1043902b646880ac87fb234472d406791a2019a001c8d100050f96468863087c7234427d42db91a20b6a1f0c8d11c650f764688fbc879f23447a143c191a23aea1d9c8d11d610e9e4688dd286c323442ef431591a2390a183c8d11b110bb64688df681bb234406e42e991a2364a16cc8d10b3d009e468802685a7234425542c5858a07445b142c5985607545a242c38586356a037cf5700dd0b0e0f281e7177904c6098833c855f1f942e287e885230aac14483b0851f112409542878c4215b210cc3cf06c103ce079821883ff0ecc0ff426780022ae2130c001152d085e46881f907a6301a10ac29f0ab907fe24f8fa883b3053c1304139853e3e1a009c0130781042e03f868080472d640ec8b388027008c00982f505ba05bc0b6801308de0b4c3e640ff874e0a3c3e440f387a6085410b87da804705bc0b6801308de0f741e040138782004c174816f02da0b8c17682d9055e1e12009c2e902de05b43f08013059e0b843e982af0f11004e1e984a902de126c0b680130fa6070c6728c2504861674678401387a60ba43f0821102da336c133828505d21f841e9821102de05b416180ff0f12054418a86af02161ff423382c50f9603cc17487e10f1205441e98307004605ac009877501860344059813903fe2f62133c3d305d21f84108816f02da0a440e187d302160b0c16280ff0ffa03cc3e5878908ce054414382670d5e0c52148c2e90fc205b4674880105421dd2133c3d3060e05bc0b5816d050e35546658ce904ce07fc09c428f851e0a443b943df8936128427e42c582de05ac0b682c50586187c40442e982c205bc0b683230c2e0b1417483c087bb0b4c173878285d30ba416987d287b7199c17b43d582de05b47a842d98fc20b643e643d3995e1eba1e8c535073210821e0c16d07820f241e6cb3d03aa30921e4c1d103ca2d721e0c16d1cf9042e08583c0878b13740da8dec8787280c458845513ed0f060b7816d0bc20b2a1dfc45b0be50eee30f8606876f19147b643b1947e0e6a1d7ccd9186e077468c439b99b230dc0ed8b6e871f0e3c5b281e519bd0e3e0e8858486c300dc25e8ef31e2d0abe07f82c283331354157412d833204b2198c535076d024e58a8c74804b024c3a7802506f905267d788348127024c2b48025804a024c0a484e71c0105260498f0d06ca00947b08e5911c20ec435f851102923a1c0e680e1061e0cc415b82bf04fe18ac18e82ac866300947b086bf1cb223840a4809306ca082474383311ec21afc2888e87071e0732198c511039a0cc46d5822906c10e3e7b08e591b720d9410483311eae177c16341a39af6328c1238d8682931d4c72c8ea081270094026809300ae00943a988e101c20c3c7ab847302c23dda099ce591e820832056c4c50439024e72c8f41057101461d88280804b068c30580ad05d615a40998e871cf2182c05682eb071e0054012804d00c200ec01c85cb0022068c198807f056a3e6c287811f0ada056c028809302920eea049c289055628fa028c64108ea129c249849f012610ec70583c507fa014422788ed07aa362a099ce871cf2182c0568ea1055a183c1448a3e815b00540d1830902c202b409984e3073502b61c78015034602b41d7438f9d0e068c305838f06690eee71184aa8763138c2db8ed28267058478683b10266124c1cd43b182c212741cdcf9b1ec104ce0998e2d0a6104ce32281331b850e3e0f281d503da0e3c1a14025809a172c74381a30c163c34198801507360eec1a98493093a127c27181cb004a0ec417583090c96371c3158b4f0bf608d21ddc07f1b4202440b088f2873700540d183bb1b420e6a1ddc01503460eec1cdc39b1c5a23ca1ddc04d06a6138c24f84931d4200542e580110346182c786833107620bac184864b1b8e0c9431582a905620aec11943b18c8e000a1d7cf9711f90e6e48c821311ad0e5e109886a86670e6447b41a38e9e136c6ff837c8333068c0cc8332871f39e4606819d185d0e360268dda866b0e340c88334871b2d540d38b3486db39cc09543658a7e170a10cc7a10f1608643c843638a16143431542eb86c6233212dc2eb04b50d8e00a82b886c314ac255435b98162f441218bf4843b374c2558511041505660ac821d083d0d3628585110ce10d2624a8eda868b1a2418e862a86870d0c0ce81a718390d0e65c819119ad010e1068d9b00863b8a16ac51105a90cd60ce8b4c8667)) (q (ReplayFast.packedGroup 6 0x7945c9400798d6360c0f98b92800b0014003801b036e002462f809d83ca2e1a004c005000e006c0db8ea9001202745fd8bc706e203ea04ec3ef013a207c1b881e51709027604e8c5c8013001400d81b71ece3aa40048c5b178e0fd41f78c6318ca0da46304009800a001c00d81b703ca2e34002801b036e3d9c7548009013e02d41f78d690a1235f205acbff0a122fe204fcd9907ce2ff2004c01b000e079400281b70012366459340098036001c0f28005036e3d9c5c183691715001600480051d52027c1f783f907ea001c7b380b5049e07945d740b586b2093c0f28bb5176e2ec46ef813d07710026002824f001102761b8807789c212446ec4009800a3aa404f83f9000e0b0c1b881e517510016754809f07de0fe41fa8007003606d47b380050012322c65b8cab183e32cc64b8371194632f423b855901961b141d24009800a001c0048c9316960dc465a40099ece00140038009168231fc1b88fa280133aa404f83ef000a001c0048b47191e0dc403b40099d52027c1fa8005001232441b88d8e801315cc75483c70036001400381b50b761014004809d016a2d1465081e11cc630ac39988670dce3bda05acb4303da325204ec37119190026202857308ee10b437b86f90c9e1cd40658e63182a0dc460e40059d52027c1f783f5003606d41e38f67091600145a48b4b166a2d1c5a08405088215cc27e4005813e122c75483ef07ea001c00d81b5031e0f1c7b38005196a00246428c89190616ec28285731cc61b347774009801201de0f68ca8801315cc0048cb11832141425b8108801315cc22080650b76101424183a904761bbc37586e70cb21b443998ed106be16546188c1d18aa17b40cc8c7b04c605ea002c09f09163aa41f783f5000e006c0da818f078e3d9c0028c9d195a321c65380c5023e1052002c261001232146098a911902320c23b844100ee0e141c1800503f207ec6148511013a3c5c6288c6903d231ba04ec5110dd61c0c11d845f18a217b46348c6e800b11042dd8a91000a1bbc37486eb0cb21be436887031dde117c230848d0a0e17a4088810f02ee394c1458430800b15cc2208a911e2e0ea405a8c510812101c04e80050dae1c1c777845f08c2141c2f481110e2d0016002865902ea098c0f481d518de30a40bdc2b71ccd01de2b9844108ee01941ae86d30d9e194c38286dd075202d422f8461074210242038005013a17a42f381110aa6084c03b8716801314cc0048c1706d23062004c04509aa002424484831dde101436b865902f63c0c25481f903f630b420980928a67326465285098702140e23b814313b5002626a804500ca11042b980090a0614242998c9b185a0e041ae86d70cb205ec78184a903f231a404945338ae6101427ec3a90dd21b0c065448b9d520fbc1fc83f51ece322c65b8cab1966328c1b4c38106d1099607d826489071104244848b1dde1c941d44369818a04f623b813d13b5027e003809f179e0794597409f800e027c07d800704cb2f4c0f68b1c813f006c00381b5031e3d9c1b8809f17962c745df8bcd06d219fc0cc8f0304ca07e45e281e903aa2f245e084138a2231a204fc1e503c607445958b1f165a2c84594809f0cfe0da63648346813f14440cc8f0304ca07e46348b24800f006c0da81b71ece3aa401d818f09fa14cc29c8007181e32fc1278cc8800f0fbc1fa818f078e130c00383691a26342c68a8d1108ee1014065809f08590da61fa83ef0402104c1b4867f0d92150c065824f1881104e61e824f1a690da60c7819904ca155c61a824f1a090806621824f1a9d001e0a183c70a76151c24e84a3094a13dc23583dd09061864320841301ae34cc6898d49000e066414983690401151e0a185470aa2066469985bb1a6915460a182650aa2340c2abc16f014a0f7406145518b76035c682841302de019a2a3cd131a2a11dc74c87e900ce104a29dc67f0d92150c29d8d131a16032c68845439a9e34d40658d468a7716ec1278c428a73063c27e853317c614d65e1824f17e514ce1e38ee707f20fb40a18bed17ae2f9c5f18bef17d611dc20288470196108436382930dfa10b227ecc3f1a1e2fa41fc824f1a85001e6998cc509aa001a27dc4ff1c4210ea241c53b0905135e6898c630322334200dcddb008e3cc400d8ea907ba3d9c02484810096135c00b84750d0e10ec06b81cb071e2f42240cea90986120427e83e709b2106a26bcd9b09ae0832162ce1f058a13e661f81db19b91246759886687732ea45da80c5174d001e6a68d451a6e33146a48d4f02d2001a195c09106f201e41d983b906dd001e25b8505065611042b9867909221b44329800688a30d6c12c82411ab9044e59d8c6502262f1a057c0911eae02bc1d9410788b611444574103820e040c01343a389860e8c29f84f889031a3427d413d890211fc09e8eb8826b249c4c1813512d90cce47e88fb07460cca182c30501a21a42295c4c7043913ee26184fc88db0adc38943c58bae0bc430343618a7e1a041ca8de4868b13741e2856306c20b4c2d884aa84ef1504324830902c204dc03e827709f615b213bc7551b7e192415e806b1c9607343438e0284eb0c2413b8275068a01ac0a6415182a20a5c434440d88da1032223c46d088d0d8e2368362868b11b41a2401d88da0072290c46d0ce9146e236876c8a1711b432a44fb88da) (q (ReplayFast.packedGroup 6 0x1ac7254145837e06f40be8d7f054d05062fd86010955043e45482d7132d03ee0a08211105101c6038817e81270c0c2fa40719f3a087c07d82130526249200cc01907c900d60ba82e305c222da017c17b028a07ac01a830f0026023c01780710a8209447004071962e05ec0f5802f006a01f4048808f02123cc40f08e59041a0ffc28f821f036e11ec16e8f9d18b100be01a807d0122056c084817b021e00bc59e8b450ab601c4159826a80e322cc17089ae805f05dc01a85410ada185c30c8e01056605ec0f48c73021e01f4048815b1eae023c0848f3103d60514288807118da131c1a0837106c231dc2258057078611dc017809280e3156c2598d530d6e194436e839f06fe015c6378071031e3baa0bbc17b021e07a4639855b006a01f4048815b1eae023c0848f3103d60514288817718da131c29883711b1a181463b41ad809a015c09941778ab607a40bd84b30066354c7bb86b7031e194436e81691dd60e7c2658c6f06fe3d82038cc6f09a212cc0388d53035a1adc62c86dd05560e7c1378177058e37620e9c30f098a02b40e9853083c711dc1eb839d0af20ce20bdc1e303ce07940bd8ba081c7038c0a641fb9ac609645fb417b806a07ec700803503f615040bd851103ca078c1878013047612fc2b184dd05a613bc2748c4e84a312fc28881b5068a3a1c0e6423b83f600d40f181e5011e08ec0f181e5173e12d45cd81a7011e00945cb8eeb0e421af47928f0b00762e5211dc18103622e04009846b049e08e45d1857d16f9081e4f4821f134d07ee01a807d040e12fc31481fa840f00d403e81fb03c607945cf803500fa081c0be8b9f02122e6c047855b03623e745c0420783ca078c01a807d034e05ec1018f311736023c012833283f7005410641e1897e18a20e9c5fd09dd05ee0f183c8827b00543384035806a04f40f5417798e20e04637413d806a051409e8e7900d20424048815b02ea0b84108888082eb0b9c44f416989663c1209ec035028a14440e48e7900d204240488f3102b605a401a852d18ee1c2409e83c282d300d40a28e7900d204247c44145879a074c0f48b36821f31e40f48b4c80e312cc7af403583c6079c0f28ba1006a12fc0878dbf1b8601c2087c03503c60f2473c8169001e005c0878f89017b158473c851105aa01ac05e403583ca079c0f183c9174239e4034810903c607940f38ba1173e0f2473c800f002e01a4087844517322e6c01a808f012206c40ad8b5309a63e2415a8ee9028a1c74320864f0ada0d1c1b28b96828b134c0f183c903ce07945d08511039211145cc855b1dd21c74390864f0d7a1b8c1a38b971ec23a842498f25074a2e541a080f1173a04f60838951042226ca087c061011d04260b08090806b023c09e8109028a07ac73c8511001e005c03581c9006a01840bd8f88806b05dc0dd813d088a043c0848c71028a00d46398f89056a015c0ba8c6e82ef04f408481eb1d0e39e2084c08f03ca079c09e810f174239e4288800f002e01ac0e4817700c204240bdc561017905de09e81e7021e07945d08e79002e003c2228b99028a00d403081bb1f120ad402b8b97173605d607b8211028105a626e80131cf2144425f801700d60724169823f0bb60b1a0a5c25118f904f6087813d0799050649d88210542253a09ec10f0791044e10389b0822312e40c6410f83d2074c0f18b37088a042415a814503ea14440e48e7900d6078c0f48b43006a0c4c00a88cf017a06ec02b8b4101ee2d12084c1451f1103ee4a2821313a502f600984f3097e158c26f82d2806b00d40f181e9167502760528026806b31640f28b808037035c23e4007849a094462540058036001c00280bd050a04dc08f8831006a0a0200dc005050a02f4261809d0035039621d80d71b1d0316242809f88f2350204ec005050a051418484c309ee0274275831f000e3aa401d8379012201e47ab84a1093a0dbc1958448813b001414286171ed9026e61f8b7303de3482003c005050a001c09b8f6d02c20c8433286010469001e08f8005050a02f4003816f04f620c2003c11f000a0a1405e84c310620a0400384d90b6211aa04cc1410296024203bc0ff0fba1d9414987be80e308d427b404989e611aa01ac6190c4615aa017c3e70876047c20d401b823e20c4003c28109b213da002c005036e376c023809102c20ab2002cf67000a063c6ed8049090213ec002818f1bb6050c7b38049090202f406b84d6800b006c002800706e2207c12c8c368037006c62f809d1a1d006e00380bd000a3d9c00d802f04b23172017c381065202c412c8c111676044c0b4804509aa00bc03280710cc2193c360864d06960d7404d8099080610fc6308dbb1899006e62d809f1a15001e05e8ea900360dc400383ed00ed006e0028ea9078e3d9c01d801b1af63b9c1f68ccf1ace317c6b58d791aee35d40b48045065200d4220840501360eac377800b00ca2e1a05ac969016a207c5b740b583ca3a7468c401b9ece3aa401d801b1a16346c6868d151dce0fb468983691a21006e00080051d520f1c7b3803b003635cc6b28ccd159635c477383ed1ade35b423b84050a06026c0658421070e1b1c32986fd07563cbc216842f0886039412e401b9d523d9c01d80091dce0fb400d8c5b013f07945c1401b8702006c0f28c650a06318a00dcb8b17120da45c6400998d6) (ReplayFast.packedGroup 6 0x6d415c4123801a00bc00481230612039406a8b4f1bca0422091c00d001204dc0db808e80e313042fc850a801b00340388009005e04d4072c4bf0cca08d430085fb0a1501c6038800d0012005406a808f036a2d3c15c8de51e620392038c08f002a003400481b5036e183c15c8071103d03ee26d868c81470c2c25584af047500360478009001a00540da82b9169e111415a8073800a0dda006ce210012047c04c8015036a0ae40db84f500e60ec4006805101f501ce0918009005e03d42888e31056e12c413d806701f6035c21d81be801b0ec407d860f01f210ec0bd4009801a01cc0478009005e004474385cb169e072c0e3849d06160af470b818b027a23340ac816105de0c54051413d801a15a2014ce7902ee3b3403c814c801b01cc004808f004a3a1c73c8f99119e05847cb81a702fe134409e800d005200ec1128e2d0a9a06740b4413d80e6002404788cf02c2172c00883b3012104e6026864104b612aa039c073002a0cbc039856900e600bc09e8165027104f6039813d1d6e023c02f800902b63e6c09c8619023e024403c8e79030e106420b85d107660ed406f817a830f00240ad809100f239e4039813d1d6e035c0bd413d802a01cc197813c826b3b3409a413d80e615a400a8073005e04f42b681658c920bfa09ec0730272056c7cd86190c2e191c08f843d087602447a580790cb60f742e88116827301cc00a856c822f10f408b8374826b04d40e88a8c826b2a1c0f28a5882470f4c10887d480e7002409a8073064a3e22070c43b02c20c247ab811f021211cc1d98f610606106a039c07301ca04d4039812302c20c245a7881f005e038415b82ef1b5605944174135826a38e4091413580e604f46c7812305463e440048b770ab604e40b282f5026905965bb855b03a504e6004802f05de04e209ec073011e00bc0f08009169e03d40b6805f002a10ec091830902c20c742558411003a0adc09e83f506f904f60b0811f021202bc18183b281c300245a781bb1dae038400e40f58a320852039c00900e600bc07a86011f6103d60048235011e017403981bb031a048c72086191bea017c192802f023e042413f8187059207a2039c16502460a8c017860300120bc471886950c020bd40bf81610612023c02c80091eae047c084875b058a11cc039800110c2156c2dc813d133625fc42480b3029e03d418241a784ba07440f28b6082cb0054017826102460c2418e81a702ca1d6c0f4c3dd087a09120b2c12302c2002404880791cf205fc162813d0ab607a471c816484eb10ec070814c84cb13141a4853081470994059839701450756297852702ad069e2778e70833b05fc19a81a7033a07546064261894a126c298425b881a0d542d78306844b09840e881e516bd085615f81c882ff05fc0e881e516cd084e1b3868083db185c14341018202178a0f4ca051092096c50341d3801204e609e816503a62814424813912fd074e1098821124e08544a741879eda1864322827d04fe0bf411383b2826b04d4503899b12fe02345024135842604d44a88933011a253a0b2c94b042627fa0accb7f1031006e21d801a827b220410988b2824700247c440d98c3e0aec14140538c82014c2fd81868013002409e40538a8207e41e9830f0a46190429485fb0087055c2554009801205940128053008600bc091801500fa083406c815901f2363c21d8dab056e089200cc0170031062e19a81ed0685048e00480430552048a0b2cd7f00a5056618d827481b3059413a832481030aac144881e80a7014c021856880a700247bb4043805e010c2fd86010a220024297805305e2392c00b8081002a07e41e9830f095608340ab84e50315014e021802f001201f402982f31c963a1c7ad4053805e0bdc15b8043001214442968e2b0a5e00bc30185fb0c0207e41e9830f002a0bac25584b902ae0b4c13681f708ea056421d8206808707a403e8043040638b403e8043040600bc0bb830f03d205840a68511001207e41e98d7f046a3c640e98ded00a6131c06c80e1064a10ec7438245062a1002145c1a105fd03e620e80f884db12e40c540c99b020322130c943184d09765a081d5185108ee2ed82d280130024159823a8033003400c42458d06037c41d423b8012150471681e8843f07dc2d982d2840f0d6c2288245196507ae25181cc83d301f401781e7904a0bfa0f0c43d01be363a0dec61903ae0a9a0dcc40d06a5055e2da85b105a5051628b84aa8013051400481570816005415c81811e52048e091881e82af05140048015057206040be8f291062207a067c6350c6e27fa004c009028a016403e81090372131c1a685311c5606f401786010bf601f40fc83d3061e0b3400a8fa7057212ac14f842b030205f40ab852b03ee033a0abc15701de19a433686930d5609b419d8970837b26b410f89fe801300540a282b9030205f47948e0d0011048e09189810516212a091c28d053e20aa004c1f907a6005403e834d03a60c3c01788311f4e00242c881230b1e081c0f08601037a0fec67584f1043906f600a81bd005d0786503821f136506fe63181e5171506f62fd860100fa07e41e9830f0a5e3cc410e81f7087505fe61781d51699048e09185bd0b762d5c65d417b871e2d240ea8c2c82470c9c0f28b8f0b722e4a05cc429017203b2071c0a1024a048c0714177857a)))) (q (q (ReplayFast.packedGroup 6 0xc40328329070201141a380350f2a1b2c0b88097001504ee7938374806b34dc69d8d330702352c62182ad1a2606a401a829f120504b61c681230276129c154812c82e72fa4079c2591a85010e1868042806700dc0194019800600440798025023e0df401d806107663cc422b8623003223320b8c3b3021105a622284e082cb131c1a0415d901e22c2079ccaf01e5056624b853080f70e9c106403380662ce203bc07b0a9100a60088e8705560e3401d807707663cc4014413d9e4e04b425380f682770e3407c41398012310c5ba81ef1a4501ce61b8be300e60adc1208cfc826f32bc10e40ad995e02b205cc29f017104d610483fc82470e8c002411d8c8a0f12009c1730025041e5e18bdb03b62c8a080c25304aa300207fc22b058d01be01383b300dd03de5c58d1303ca318a074c43b03fe10f2070c43b06063bd206ec2971095036e3f781cf0ecd02ae055814c817b08b41de822e815f0ba420b408d843e12aa029c2ff1a0d01262c5825e807f0f6c17f4029887616dc22b4013955212e2001c08f017a000c0148dbf04d5000e024852d009200a4011803f0026000c046856104a2014a046c0290046012428880db1eae00242a78d2703da023468f80af1a3a0dc47108d2508960362057c4d1001230e45b8803102e205a2046c0090052008c024851101b6000c2a783650cba349c6908c39011a34741b884391a4a1264057408d9e4a023435b8cc10dba3be402b40db8342379441240d98786041c45b845313f902be48088fb08b621c2051c11f015d00a6014808e80f70a6c14a40518eb610ea027c0db0245012e6848d0d1a2a33f46888219186d011e5bd8c4b03b6338a014c11f1eae013c18880490a5a388c0018e870b9600a4025854103120bb403d813b1eca04240b082fd008e38bc08e805080970124027852d1c5a012c79e82fe8097013c00180291c5a0ab4027865d0006047c1888e2d0276015c07c804b1d0e3d5c0f6804901b2061405180e90cb604d47d2844881b3012429680030516385a014c0031d0e11a4014854100f60aa41d840298006047c024852d009e38b4148802905fd030e61d8d2f048633fa027c0490ac2158c001808f023e026405e80c31c1a3db424380d9107a013c30f850d1cd2146c27480a5020103660278049011e030c70684870ac63db405e811f00060bf406c82a8818702f408f808f0006030c3aa8487009e187c09d8290809f012400185630132013a061c11f018600a6024815b034200a2061c049097e14440b68003011e02642b082fb068a014e7008052817b14b4024c0490ad1023601b84d3032e05a203bc0dd0555012602484e10006014c7068d5700fa19040f34053811e1a1c7bf403590260a6440d400d8cfa0662001c08f00be00346df8013001201247ab80230a2201dc04681ed00a606c47008e791c62379400f82c7104a030c11480031ce200d40704053801a0124011808d00ee144408f801300a606ec0be81831c6208a4235409b8012026a046c1b51c0202f203bc00d01ee01da011c009011a008c0f781df1841008e004802281ef36fc15340e1987234ac12c8be480ef00346df883100ed00fe766803e811b002473e4077801201ce6838b6f03de30da024c00903ea30e45b881f31a5100360478e21009201cc00681ed1eae00fc02f805d01ee01dc0b08649054638b47cd81b90c4614f4070816f059614b43f787f30f8202343e740e1821201e410d80e1026901de0398051001a07b407b852d05fe0f741ea82f880a3037c21e81348007190429480028093388400681bb00e61d5407b803f03da37d40248057026e047c02e852d00a210f41ee82fe80a304d406b80f90d1a0632024c1370e6e14fc03f813903cd00fe0048aad15122972006c0f700e61d5400481b7090e026408f8137073600347108048801b06dc09b84f3023e02642b0856309ea1cdc15a8f9b007e0144287815b00ee00341694049801206dc1cd85610ac613d47b3813d0a4a03fc21d852100ee012207fc13501ae106403387ef01fe073c3b2413d8c1e03e421d81358012109207bc07309c1020600483ae80e7023c03980810a2206dc0d88e011bca31a408f8109054e06f417282828103023c040813701ee01f415981e681ef0174040807301d206ea07ac839075a273a074c5111bca3cc422282b518d204dc0b6811f00a6028c0c6405384fe014c30c862312ed028e02b800909ca045c20c80d71a6634dc69d8d13070203dc074883e810301cc2888ecd02da002427a84f30ac61584169808f09d206d415c80f51bca07dc79880d70876340c62182391a2501ce04780731c0206d42b440738ad2111415a8073011d014e0ab827e809f13ac6ff400d801a07da017c06b1ee5003627a84f30c3e0f8c05182fa80130024006813480130034004802f009e0c3c03e8caf1c02150404084bf069a38340478091068a014c0ad82fa810300240278e210eaa003401782770d0e023c04080251d0e03e40e68d8f056e057421d404f80120034027815b011e024403c8f5701320f7c008844682470ed420a404f8012048c00680990ac614746ff84eb0a5a1724467813d1c72013a09ec02f059a05641078821129e220409e895082b3205443888ff120204f60ec86370e8e0efa09ac4ff0011048e09180150d65048e467800d8012003400a81231afe) (ReplayFast.packedGroup 6 0xd60678003025e02741ff80350cda1aac00480aa806b027400182af025e0ffc0aa803501a6016407780e7016e052e1ee8042815702ac6d689fe819f000c097829f10c1027606b800310c204bc02c8035055e033c04e82f507ba151434180b91b3e3a3a04ec0030016218401a85a9025e034c06780d70876017c02e805902ba010c0a78f7d0b1600245f68187019a0272056c15505be157c0a840739cfe32bc005817505b20ef420181210296068403e81f9031e38340138d0b16de05e465f8181186e07cc68c8137015a14bc17f807282eb002c20181211cfe0684657805f003e05c40138b6f186e076c66c81c5086a0bdc6834121800639fc01a800b034232bc0fc805f031e06c415c870f0c46048400f81c502e20bdc21a8cc102f2347a090c00b00be0b6405f82e90125021603e830f001601740028003035a04cc04283950a9606c468b8d0f034218bc09083711a2a062c68c4121986e343c1bf8d091e4a1adc36e839d024202d40ba8d0702fe0bfc2078140832b065431b863913590656500863f1361064e72c84e71cfd05de0048bf28293219c1ba414781ea10ea063c3f7087a174c0634145872205dc1c940b3836602ca09ec1b1001504161d3810482630ab403b80b7086e33aa093c02f024d030e0dd800a8067030c22e80330261048e16d800a823705140ca40fb80060ffc097886102ba04640c940d58016023a033c3eb1d89009e00183ff00060a5c09740058016017402f800304d2046c0028027003e019c0448367079e0dda033c027000a048c03380d5033a0dda06ac099023e000c0a480d70279019e7b38099023e000c08d800501aa048c21d837d097e051c0338fa5022e219c00180e50045009e09180030236002c02f805d004e001407d843b05d2065c1be400580060014261807f06ad03ee07d8d8f0442000c09ec0e5027103ee001811b0016017c02e80270246035c06f82e901f613dc26084c30279065e0018665028e0c0c07d41478236035425f866500ce051a091cda1000a000c06a8e2b089a0df2045c08b024501d64ed8075129500d678989d6803300641c48035032d067603684e08087000c021408d8c0217ec046419b80063a04215812e80d709c4035814c832f065c44c82cf1141065e16b82e113250646163861f0e3105160a281a4831b26141cc898e80d701ac16081eb00c905d616e817483171554302418982f63c62008c61f0c2e0042057c01f076a02ba064ce6501910236293808c830f353c68182431885061661f8d2104a62fa20bfcd151a2611dc687416782ce3612083c009020d01ee657807a82ef14540bb409d82de0272038c5ff00e101ce03985a5046d05f672f8ee282f7144418b8e3082ef08146f2414b82fa183a080c217074e082a039c07302ee04040a58bc88203092c1248bd480e701cc0808c6b04ae2f1a07ac61901e902a605481a30496093c63940a9834602a462f4177849a091c1278c02804b00941164167993607bc5d5408381060f843404159854e369406b4089804e020c10940858c7602140448350829303ec332414583360644588413d83fa100209dcd211a86095461f412b82ae08a44048de8824704ec2d04115835e30fc69f81ab1631021e5038a0307322782041c083010d044e30c83ba821f003c76440f58c3e188c312808c81bb044c14c80dc81e3165c2cc82d281d3150409a40c189863b0202ac0570c1e0d3c02a84e3050102ce2618df08157055421140a984aa357a04bc0091a75025603e8de480e707ec62c4065804a08ca030c14901e9014e2518158808704bc059815c806b0e6419840318bfa17dc021402980060baa012c0a901550066213810e802313141b185f70a61001e00380608017002400c801100162dcc706844509f10066004807700220ab46874011804a00ec00880991eae014a008c025007602647ab80311eae0264012803b006a002c012802906e20064012838d0246004409e403182c600c2014c0291eae0264012803b00a700d403b402580a604841be802500a6042403c80111eda185c0058f57064a196c7d2828e80a7002403b8029823e3d5c04c801100160ec401480731bb100960128121004a002c7068011088a0254001812f10c20a7c1d840258006014c012805306fe004403b8d131a12345401981e280a70024008800b0006050c1ff812f052e344c6848b6f186e12f479286bb0e0a0ec4433843f1a2a11dc1eb833708c21794086811500a500461568065002238e421e4011855a0c247ab81610006025403285cb00223a1c18a8e0d0016037c0048bed188609646a780971b1d019615685cb002205c401d8f570612058425d811f08e63a1c00580651c720aa421d80e901822da409540c186a6015c24e8ead06de03c41194065855a172c008817100760c2408f8f5702c211cc74383150006025409780c102ba02cc004809517da0aa403280d682773f34277412d8a260512090c07f0211025e22282650c06008a032c5b706d900960128e7f1199011605980ec8017002c2e5801102e200ec1ba4007800e14d2005c009001500a6008804480170de403b800b06ea3b0c263834107ea172c0148061986e346c12c8be2808b378c27684708017050c004800a806b0584018c4bb00c1002e1ba838d024600ec090813b025a34ec6218b751a6634dc2d68cc502ce)) (q (ReplayFast.packedGroup 6 0x34cc6a68cc51a9634ec0068eec80e717fc028804308fe035c00180350c062d4423e82b70ced01b6028857d0c0605bc07583e1071613241b9405180863694389860300d9010e2be804309920fcc2d040438c060dec2ff875b00e215f40b78051087a16dc1f48599005e010c22c40719d960bc415b8603054e20c4040406d856e1382035c1f907a60e9a029c0530a0100be2ff85f9005d01a6061808e80cb05a41bc406380d2392a00ec15b012201f408f806318ae0bcc00e82c480c738dc02e4061811e024403f802680bb3cf4013808e80b316f40d48dd4806313142fe852700620b4a02bc3f10af6113a02ac4b30679014e0048266809f000405a404b858a3bf40624049813201aa023c0990115011604c8064802302640084043813204b201ac09900e100ce04c80e480630264206401d81320072017c099095500a606681cc804b3b646d28c08803339fc2228144802f34fc2688d30802705b4082400180060002003ccaf0201000600380010285001e00b8f1900320edc04780171e320094005805f0002004c00280191d9a14440b6802901ae037c07a808d001202bc00381bb08e20bcc30a4029805200bc00a82011a2500be036810b004e025a014c00b000a39e45a8883101ed0096047800b002e004c04780191e32017c02e817d0226009401380a8804b144404a816d021602247ab8445006a376200cc0171e32023c00080130032370c00581b102fa0ae40194019801614440b68019004a31a408f82a702ae075a00bc52f0a22005c0178029012a079a014c511012a3b340b0811f0299005e00b8511012a042200bc001011e004c00b8f570016047c0d884c702da0a9c2d18375032201b411382d8802f14440548027002e0dac0e44025801606c402e807d00620ae409980151a7603e415340198a22370c1788e0d0391005e06e8ceb00c20b740048d07056e1152000c001002e01f479840018012005c012841d0a3a383404780bb005207141b5800100320bdc6904029802e00a429780d502da023c16c8e4b023e3d5c03e8511028e00d40d68092806b175c187854b0326050407f81368053005c00980291a7a31146a8824f1a2a023c018c027027a3962014cf19098e168c01280d91f4a3aca00bc0310a223b340e58e31002e175c04780051c5610ec01480350c0231a46d58042806b00a4047852f0a22072c74380051c62007c00b816d02f6030c11f82d3030608c2014c08f0a5e38ac21d851103963a1c0098e31023a06c401480338a22072c74381b1003e003c2228e3102da0a9c0958083004e026a014cc690561009601980251bba38c2012c02500fa00cc7668e3702b6144401a802f04e9009601982f500fa3b340ad8511008a00d42fd860105e6009415282891bb2392c093800f002e043c1fa806704da00a4025404585ea01f4766815b0a2205b46db80fd0246001402e814d033e038c2088141054e080c06140338026144401880351e3200bc02984ad098e01f47ad807d061e067c050815b021a05b418a8063038a01141e38065001200ca022c30f01423d3a01ac15b0a2203f2018cf19098e125473c8e7b0291004e2628f1902da144400980f108de38ac21e80df0271004e262849f0bfa17dc0098045011e0014237851102da3b342068e2b0312072c222801f0186054c73a81d5006209c41f480f9022e0f8401a8166808b01f403d40438222030a013c001008a01540b483768003002c02f803500060004157811f02e2010c293852f004e03d42e1804e80870154001800b00be00041578171003e39e40048861010e09942c78046804f0c246e1852f0119000600183ff004e002c0d8805f050a011401a812f00b20abc08f800901561aac336868f000216dc141822310c202e416e854507ba03ec7678043083a0124200400180aa000c09783ff004e0a1400480ab0d5a1cb435586970cda1a9c0aa83010a3a002c02f805d00b2065400080ef01a2027202ac009004e00d4201807d035a0482013c03500b2009c2db805504fa399407c80e1087a002c1ee805f02e203ea013c00310c204bc0028059001637d402b83ff0232009c0aa800906321aac039866d083a10f40a580ec80e7000c02b83ff0012009c43081190016017c02e803500ea02140394075800604bc0aa83010632344c35586a70d2e000202bc0350016017c0028df5023e3db40b8861900ae013e00f8093017d0006342800310c204bc00080db03363e3c4a580750a6e25f40e181c10b56189c4cc867b0446040c2324045823e00d40228ebf0682124c7b0843d01be105406480a7040d01160228035000a013c08f80cf00af015c061404f8016011401d8003000a016443080b707ba047c02781d705463b3c07d8043083a05640048f0717e616e45f8404f801606c402e8045007600d41ee811f019e0d4c7a0849d05720a9c0b8801f015e010c0e583f5020d011601a85b7015a0a9c01a8003067e011415780f4808b000c30c8161064600d42db85b3015a0a147b08861007604bc02c84a507ba05740218171076a013c20e8ec307ea01140bb86690b1e1a4c0518223017a189c178818d131502b630c80ad1eda009a056c6191eda00d42db800500b202b40058df507b902b600183ff025e057407d819b001202b44be40cf88ae106205bc003055d02b606880ac813b25f44bf83d112f1) (q (ReplayFast.packedGroup 5 0x1e00381610012000c1928060800f037402783b0800b0df4000c0051eae0004007808f004e37bc02e80d5000e008c006803f02de0b6411382a6801f38ac00780070002004a007c0d50eb6057c30b8129011e017c00780671b423cc47ab8079051d003e1fa8164801b0be400e82f6800f002400181611c720182002c009000700d40028d01187e000c04f8f2b1a860294263803d049e343c09d82c50a22104c00a82b7026a03a4014801d1dc500160018c3f0486011a001c0c51a7a34b40028c3f000600bc75286b70ca21aec38d8037001a34fc69d8ab70a3a001c6a180250b721334267848f083e17a42f38052800f00146968c3f005e3a9435a86e71a76001c680823d1a42015c3018d3904ca0cb475b840301ad001e00384c5000a30fc6968003001a34fc75286b70ca21ad46cb84b502de15f478a871f1986098c7ae81990a9e34c42ce80110061001e2628005187e34b4001802f001a3a9435b8651006e34fc25a8d3b1a1e023c01085bd00b208e412380430072330c20f84cb002e3404690816b0a9e02942be846f0056001a006c18f00160452002c02f1a76001469683d71a7900160178d3b1c7a350c1ec8d3c800700bc69d80331a72000c1e383cb0075000e0028c3f000634b40198d391d4a026c35a86e7098200bc69d800d1a023cbc022400588c630fc6a18033005e000c12a8d2107f6003a001c0331a7230fc0178d3b000638f46a18005163200b41278d0f0166330c08d8041003634c406586cb0cbe016a00dc4c30035011e71e8d42808b006c6984033987e00cc2198d431a8207c412181dd1a4234042368cdc8067000c21980330275010e1278d4300ae091c690403b818234b2017c03b0086350c1fb802e808730fc2c58173187e093c687858b08c604ec06282c50a220adc01480631cce0494024403b80862fa461f803b01e5010e61f803b1a86010c1218d00808700ec09d800f8096003c71d403b8076031c5f4403b816200ba01acc3f02e600be61f8be9030a0904680857d1b9a0312012c58b1a5a34ec16880550b723c82006c00d08cd006e26d801a80430a747228054800f020c0038024803f008400f804d007600bc1b8800100dd00be03c800b0362013409980648037000c27b4015814a3bfa009c2ff00450036038800d005e09e41398003006a01a2006c051008617fc23f80d70afa180c00680450b32004c17882ad002a01dc68940138466007c009801a808b01ac02185ff08fe000c2be85a1008e04c403f804480d7010c2ff847f0afa05bc03e806b078204c4022c16105e20112006c06d00a2010c2ff847f01ae000c01a82630c06063c039826f002a) (ReplayFast.packedGroup 1 0x11e001c00080031b8a0192001c00700021384003800b036200240018163004e396409f80051c7e007c00c4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20203 : (runProg 6 (evenMask 217) (s20203,get4 s20203 0) p20203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h72 h76 h82 h88 h90 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4730 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1153,(R (R (R Z5784 u36 36) u100 100) u124 124),Z1153,Z1153⟩,⟨(R Z2188 u110 110),Z7117,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3218⟩,⟨⟨(R u79 Z340 79),(R (R Z5092 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6159,Z1392,Z1392⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7258 u82 82) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3506⟩,⟨⟨(R u79 Z648 79),(R (R Z5276 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6683,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7494 u88 88) u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3743⟩,⟨⟨Z950,(R (R (R Z5615 u36 36) u100 100) u124 124),Z950,Z950⟩,⟨Z1978,(R Z6971 u70 70),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7681,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1207 u8 8),(R Z5830 u124 124),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2249,(R (R Z7188 u82 82) u88 88),Z2249,Z2249⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z434 65),Z5140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z6219 u82 82) u110 110),Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3593⟩,⟨⟨Z697,Z5311,Z697,Z697⟩,⟨(R Z1653 u88 88),(R Z6886 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2774 u38 38),(R (R Z7515 u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3799⟩,⟨⟨Z980,Z5702,Z980,Z980⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6990 u70 70),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,(R (R Z3015 u90 90) u124 124),Z4242⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1296 26),Z5863,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2300,(R (R Z7209 u82 82) u88 88),Z2300,Z2300⟩,(R u127 Z3292 127)⟩,⟨⟨Z503,Z5178,Z503,Z503⟩,⟨Z1490,(R (R Z6387 u88 88) u110 110),Z1490,Z1490⟩,⟨(R u113 Z2569 113),(R Z7309 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),Z5460,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),(R (R Z6908 u70 70) u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2841 127),(R (R Z7550 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩,⟨⟨Z1023,Z5738,Z1023,Z1023⟩,⟨Z2133,(R Z7038 u82 82),Z2133,Z2133⟩,Z3094,(R (R Z4430 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5050 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1314 26),(R Z6067 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2370 u38 38),(R Z7232 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3372⟩,⟨⟨(R u79 Z557 79),(R Z5245 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1514 22),Z6595,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2633 113),(R Z7409 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3692⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5500,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1897,(R Z6937 u70 70),Z1897,Z1897⟩,⟨Z2886,Z7638,Z2886,Z2886⟩,(R Z4070 u76 76)⟩,⟨⟨(R u22 Z1086 22),(R (R Z5767 u36 36) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2153,Z7081,Z2153,Z2153⟩,(R u127 Z3166 127),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4916 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2193,Z7158,Z2193,Z2193⟩,(R Z3227 u110 110)⟩,⟨⟨(R u79 Z346 79),Z5098,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1396 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2510 49),(R Z7263 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3550⟩,⟨⟨(R u79 Z659 79),Z5295,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6699 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7502 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨Z966,Z5647,Z966,Z966⟩,⟨Z2002,(R Z6976 u70 70),Z2002,Z2002⟩,⟨Z2961,Z7754,Z2961,Z2961⟩,Z4186⟩⟩,⟨⟨⟨Z35,(R Z4980 u76 76),Z35,Z35⟩,⟨Z1274,(R Z5835 u124 124),Z1274,Z1274⟩,⟨Z2258,(R Z7193 u82 82),Z2258,Z2258⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),Z5145,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6246,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2538 113),(R Z7281 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5436,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6890 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2790,(R Z7520 u88 88),Z2790,Z2790⟩,Z3823⟩,⟨⟨Z985,(R (R Z5711 u36 36) u100 100),Z985,Z985⟩,⟨Z2104,(R Z7015 u70 70),Z2104,Z2104⟩,(R u63 Z3024 63),Z4252⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1300 26),Z5870,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2344 u110 110),(R (R Z7213 u82 82) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5190 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1497,Z6447,Z1497,Z1497⟩,⟨(R u113 Z2575 113),(R Z7319 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),(R (R Z5466 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z6912 u70 70) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z7557 u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨(R Z1071 u86 86),Z5744,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2137,(R Z7042 u82 82),Z2137,Z2137⟩,Z3124,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5054 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1363,(R Z6083 u70 70),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7236 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3432⟩,⟨⟨Z587,Z5257,Z587,Z587⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z6615 u110 110),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2647,Z7423,Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5506 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z6944 u70 70),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7654,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u22 Z1090 22),(R (R Z5771 u36 36) u100 100),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2165,(R (R Z7088 u88 88) u104 104),Z2165,Z2165⟩,Z3189,(R (R Z4574 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1184 22),(R Z5821 u124 124),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2225,(R Z7176 u82 82),Z2225,Z2225⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),Z5120,(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104)⟩,⟨Z1401,(R Z6197 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z7267 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3569⟩,⟨⟨Z686,Z5300,Z686,Z686⟩,⟨Z1606,(R (R Z6757 u82 82) u104 104),Z1606,Z1606⟩,⟨(R u113 Z2733 113),(R Z7506 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨Z971,(R (R Z5653 u36 36) u100 100),Z971,Z971⟩,⟨(R Z2024 u104 104),(R Z6980 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u26 Z2981 26),Z4210⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4989 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1285 u90 90),Z5843,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2265,(R Z7200 u82 82),Z2265,Z2265⟩,(R u63 Z3267 63)⟩,⟨⟨Z459,(R (R Z5153 u36 36) u100 100),Z459,Z459⟩,⟨Z1469,(R Z6363 u88 88),Z1469,Z1469⟩,⟨(R u49 Z2543 49),(R Z7285 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),Z5443,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6896 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2801 u86 86),(R (R Z7532 u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3831⟩,⟨⟨Z1004,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1004,Z1004⟩,⟨Z2110,(R Z7026 u70 70),Z2110,Z2110⟩,(R u127 Z3057 127),Z4352⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5031 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1304 26),(R Z6015 u110 110),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,(R Z7218 u82 82),Z2351,Z2351⟩,Z3320⟩,⟨⟨(R u15 Z518 15),Z5215,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z6539,Z1504,Z1504⟩,⟨(R u49 Z2597 49),Z7338,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u15 Z761 15),(R (R Z5472 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R (R Z6916 u70 70) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2860,(R (R Z7563 u88 88) u110 110),Z2860,Z2860⟩,Z3879⟩,⟨⟨(R u22 Z1077 22),Z5749,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2142,(R Z7048 u82 82),Z2142,Z2142⟩,(R u127 Z3151 127),Z4496⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5063 u36 36) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1370,(R Z6095 u70 70),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7240 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨Z591,Z5265,Z591,Z591⟩,⟨Z1530,Z6655,Z1530,Z1530⟩,⟨(R Z2673 u36 36),Z7443,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3716⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z5598 u36 36) u100 100),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R u102 Z1956 102),(R (R Z6948 u70 70) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,(R Z7663 u110 110),Z2912,Z2912⟩,(R Z4108 u76 76)⟩,⟨⟨(R u22 Z1094 22),(R (R Z5775 u36 36) u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2172,(R Z7092 u88 88),Z2172,Z2172⟩,Z3200,(R (R (R Z4584 u36 36) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4934 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1191,(R Z5826 u124 124),Z1191,Z1191⟩,⟨Z2240,(R Z7183 u82 82),Z2240,Z2240⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z414 1),Z5130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1407 26),(R Z6211 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578⟩,⟨⟨Z693,Z5307,Z693,Z693⟩,⟨Z1631,(R (R Z6799 u88 88) u104 104),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z7510 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩,⟨⟨Z975,(R (R Z5668 u36 36) u100 100),Z975,Z975⟩,⟨Z2038,(R Z6984 u70 70),Z2038,Z2038⟩,Z3008,Z4228⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5008 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1290 26),(R Z5855 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z7204 u82 82) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u26 Z475 26),Z5167,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1479,(R (R Z6375 u88 88) u104 104),Z1479,Z1479⟩,⟨(R u49 Z2547 49),(R Z7290 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),Z5451,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6903 u70 70) u82 82) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7546 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5729,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2116,(R Z7034 u70 70),Z2116,Z2116⟩,Z3085,Z4368⟩⟩,⟨⟨⟨Z141,(R Z5042 u76 76),Z141,Z141⟩,⟨(R u26 Z1308 26),(R Z6042 u70 70),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2361,(R Z7227 u82 82),Z2361,Z2361⟩,Z3328⟩,⟨⟨(R u79 Z550 79),Z5219,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1509 22),Z6559,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2622 113),(R Z7399 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3686⟩,⟨⟨(R u15 Z768 15),Z5493,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z6932 u70 70) u88 88),Z1871,Z1871⟩,⟨Z2875,Z7577,Z2875,Z2875⟩,Z3885⟩,⟨⟨(R u22 Z1081 22),(R (R Z5763 u36 36) u100 100),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2148,Z7057,Z2148,Z2148⟩,(R u127 Z3162 127),Z4540⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z5070,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1382,Z6131,Z1382,Z1382⟩,⟨Z2477,(R Z7245 u82 82),Z2477,Z2477⟩,Z3463⟩,⟨⟨(R u15 Z634 15),(R (R Z5271 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6671,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2695 u124 124),Z7486,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3726⟩,⟨⟨Z940,(R (R Z5609 u36 36) u100 100),Z940,Z940⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R Z6957 u70 70) u88 88),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2943 113),(R (R Z7669 u104 104) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4124⟩,⟨⟨Z1129,(R (R Z5780 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2182,Z7109,Z2182,Z2182⟩,Z3210,Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4904 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,(R (R Z5785 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2189,Z7127,Z2189,Z2189⟩,Z3221⟩,⟨⟨(R u79 Z341 79),Z5094,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z6163,Z1393,Z1393⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7259 u82 82),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3530⟩,⟨⟨(R u79 Z656 79),(R Z5290 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6687,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z7496 u88 88),Z2700,Z2700⟩,Z3745⟩,⟨⟨Z952,(R (R Z5616 u36 36) u100 100),Z952,Z952⟩,⟨Z1980,(R Z6973 u70 70),Z1980,Z1980⟩,⟨(R u113 Z2955 113),Z7687,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4962 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z5832,Z1235,Z1235⟩,⟨Z2252,(R Z7190 u82 82),Z2252,Z2252⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z437 65),Z5141,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,(R Z6223 u82 82),Z1425,Z1425⟩,⟨(R u113 Z2534 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596⟩,⟨⟨Z703,(R Z5312 u124 124),Z703,Z703⟩,⟨(R Z1656 u88 88),(R (R Z6887 u70 70) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2781,(R Z7517 u88 88),Z2781,Z2781⟩,Z3800⟩,⟨⟨Z981,(R Z5705 u124 124),Z981,Z981⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6991 u70 70),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,(R Z3016 u90 90),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1297 26),(R Z5864 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2302,(R (R Z7210 u82 82) u88 88),Z2302,Z2302⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5180,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1494,(R Z6395 u88 88),Z1494,Z1494⟩,⟨(R u113 Z2570 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3644⟩,⟨⟨(R u79 Z747 79),Z5461,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R Z6909 u70 70) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7551 u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩,⟨⟨(R u22 Z1025 22),Z5739,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2134,(R (R Z7039 u82 82) u88 88),Z2134,Z2134⟩,Z3095,Z4452⟩⟩,⟨⟨⟨Z194,(R Z5051 u76 76),Z194,Z194⟩,⟨Z1341,(R Z6071 u70 70),Z1341,Z1341⟩,⟨Z2401,(R Z7233 u82 82),Z2401,Z2401⟩,Z3380⟩,⟨⟨(R Z562 u76 76),Z5251,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1515 22),Z6599,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2634 113),(R Z7410 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3694⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5502,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u102 Z1899 102),(R (R Z6939 u70 70) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2896,Z7642,Z2896,Z2896⟩,(R Z4074 u76 76)⟩,⟨⟨(R u22 Z1087 22),(R (R Z5768 u36 36) u100 100),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2155,(R Z7083 u88 88),Z2155,Z2155⟩,Z3175,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4917 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),Z5818,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2212,Z7166,Z2212,Z2212⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z5099,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u26 Z1397 26),(R (R Z6179 u82 82) u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2511 49),(R Z7264 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3563⟩,⟨⟨(R u79 Z660 79),(R Z5296 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6703,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7503 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨Z967,Z5649,Z967,Z967⟩,⟨Z2015,(R Z6977 u70 70),Z2015,Z2015⟩,⟨Z2965,(R Z7845 u110 110),Z2965,Z2965⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1280,Z5836,Z1280,Z1280⟩,⟨Z2261,(R (R Z7195 u82 82) u104 104),Z2261,Z2261⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z449 65),Z5147,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1445 u76 76) u124 124),Z6291,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2540 113),(R Z7282 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616⟩,⟨⟨(R u15 Z726 15),Z5439,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6892 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2791 102),(R Z7521 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3826⟩,⟨⟨Z986,(R (R Z5712 u36 36) u100 100),Z986,Z986⟩,⟨Z2105,(R (R Z7017 u70 70) u104 104),Z2105,Z2105⟩,(R u63 Z3025 63),Z4326⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1301 26),(R Z5872 u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2345 u110 110),(R (R Z7214 u82 82) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z510 u90 90),Z5191,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,Z6461,Z1499,Z1499⟩,⟨Z2594,Z7332,Z2594,Z2594⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R (R Z5469 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R (R (R Z6913 u70 70) u82 82) u110 110),Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R Z7558 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨(R Z1072 u86 86),Z5746,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2138,(R Z7044 u82 82),Z2138,Z2138⟩,(R u63 Z3127 63),Z4466⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R Z6084 u70 70),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7237 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3433⟩,⟨⟨Z588,(R (R Z5258 u36 36) u100 100),Z588,Z588⟩,⟨(R u26 Z1519 26),Z6619,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2670 u36 36),Z7429,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5507,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R Z6945 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7660 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u22 Z1091 22),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2166,(R Z7089 u88 88),Z2166,Z2166⟩,Z3194,(R (R Z4576 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4926 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1186 22),Z5823,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2236,(R Z7179 u82 82),Z2236,Z2236⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z5122,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1404,(R Z6199 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z7268 u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3572⟩,⟨⟨Z689,(R Z5301 u124 124),Z689,Z689⟩,⟨Z1617,(R Z6772 u104 104),Z1617,Z1617⟩,⟨(R u113 Z2738 113),(R Z7507 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨Z972,Z5655,Z972,Z972⟩,⟨(R Z2025 u104 104),(R Z6981 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u26 Z2984 26),Z4212⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1286 u90 90),Z5846,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2269,(R Z7201 u82 82),Z2269,Z2269⟩,(R u63 Z3268 63)⟩,⟨⟨(R u26 Z471 26),(R (R Z5154 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,(R Z6367 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z7286 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R (R Z5444 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6899 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z7534 u88 88),Z2806,Z2806⟩,Z3842⟩,⟨⟨Z1005,(R (R Z5716 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2112,(R Z7029 u70 70),Z2112,Z2112⟩,(R u127 Z3061 127),Z4354⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5032 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1305 26),Z6023,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2352,(R Z7222 u82 82),Z2352,Z2352⟩,Z3324⟩,⟨⟨(R u15 Z519 15),Z5216,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 (R u22 Z1505 22) 26),Z6547,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2598 49),Z7340,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨(R u15 Z762 15),Z5484,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z6921 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2869,(R Z7564 u88 88),Z2869,Z2869⟩,Z3880⟩,⟨⟨(R u22 Z1078 22),(R Z5750 u124 124),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2144,(R Z7051 u82 82),Z2144,Z2144⟩,(R u127 Z3152 127),Z4510⟩⟩,⟨⟨⟨Z300,Z5066,Z300,Z300⟩,⟨Z1371,(R Z6099 u70 70),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7241 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨Z618,(R Z5266 u124 124),Z618,Z618⟩,⟨Z1536,(R Z6659 u110 110),Z1536,Z1536⟩,⟨Z2680,Z7459,Z2680,Z2680⟩,Z3719⟩,⟨⟨Z917,Z5604,Z917,Z917⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R Z6952 u70 70) u88 88) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),Z7666,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u22 Z1095 22),(R (R Z5776 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2176,(R Z7094 u88 88),Z2176,Z2176⟩,Z3201,(R (R Z4586 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4935 u76 76) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1193 22),Z5827,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2241,(R Z7185 u82 82),Z2241,Z2241⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),Z5134,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1408 26),(R Z6214 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2529 113),(R (R Z7273 u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3579⟩,⟨⟨Z694,(R Z5308 u124 124),Z694,Z694⟩,⟨Z1644,(R Z6866 u104 104),Z1644,Z1644⟩,⟨(R u113 Z2745 113),(R Z7511 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z976,(R (R Z5669 u36 36) u100 100),Z976,Z976⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6985 u70 70) u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R Z3012 u124 124),Z4236⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5009 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1292 26),Z5856,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7205 u82 82) u88 88),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u26 Z478 26),Z5169,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1480,(R Z6379 u88 88),Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z7291 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),(R (R Z5454 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6905 u70 70) u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7547 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5734,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2121,(R Z7035 u70 70),Z2121,Z2121⟩,Z3087,Z4422⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5044 u76 76),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u26 Z1309 26),(R Z6043 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2364,(R Z7229 u82 82),Z2364,Z2364⟩,Z3351⟩,⟨⟨(R u79 Z551 79),(R Z5220 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6563,Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R Z7400 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3689⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5496,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1892 u38 38),(R Z6934 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2878,Z7587,Z2878,Z2878⟩,Z3886⟩,⟨⟨(R u22 Z1082 22),(R (R Z5764 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2149,(R Z7068 u88 88),Z2149,Z2149⟩,(R u127 Z3163 127),Z4542⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5071 u124 124),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1388,Z6139,Z1388,Z1388⟩,⟨Z2478,(R Z7246 u82 82),Z2478,Z2478⟩,Z3465⟩,⟨⟨(R u79 Z645 79),(R (R Z5273 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1550 u86 86),(R Z6675 u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2696 u100 100),Z7488,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3727⟩,⟨⟨Z941,(R (R Z5611 u36 36) u100 100),Z941,Z941⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z6958 u70 70) u88 88),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2946 113),(R Z7672 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4130⟩,⟨⟨Z1130,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1130,Z1130⟩,⟨(R Z2183 u110 110),Z7110,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3212,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4910 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1171,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1171,Z1171⟩,⟨Z2191,Z7131,Z2191,Z2191⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 Z343 79),Z5095,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z6167,Z1394,Z1394⟩,⟨(R Z2505 u104 104),(R Z7260 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3536⟩,⟨⟨(R u79 Z657 79),Z5293,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6691 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7500 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨Z961,Z5631,Z961,Z961⟩,⟨Z1981,(R Z6974 u70 70),Z1981,Z1981⟩,⟨(R u113 Z2956 113),(R Z7713 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4963 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1236 26),(R Z5833 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2254,(R Z7191 u82 82),Z2254,Z2254⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z440 65),Z5143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6227 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),(R Z7278 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3613⟩,⟨⟨Z709,Z5432,Z709,Z709⟩,⟨(R Z1657 u88 88),(R Z6888 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2782 102),(R (R Z7518 u88 88) u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3810⟩,⟨⟨Z982,(R (R Z5709 u36 36) u100 100),Z982,Z982⟩,⟨(R (R (R Z2056 u8 8) u36 36) u38 38),(R Z7007 u70 70),(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R (R Z2056 u8 8) u36 36) u38 38)⟩,(R (R Z3017 u90 90) u124 124),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),Z5867,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2342 u110 110),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z507 u76 76),Z5184,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1495,(R Z6399 u88 88),Z1495,Z1495⟩,⟨(R u113 Z2572 113),(R Z7315 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3645⟩,⟨⟨(R u79 Z748 79),(R Z5462 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z6910 u70 70) u82 82) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R Z7552 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨Z1063,Z5740,Z1063,Z1063⟩,⟨Z2135,(R Z7040 u82 82),Z2135,Z2135⟩,Z3096,Z4454⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5052 u76 76) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R Z6079 u70 70),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7234 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3384⟩,⟨⟨Z578,Z5254,Z578,Z578⟩,⟨Z1516,Z6607,Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z7412,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3696⟩,⟨⟨(R u79 Z794 79),Z5503,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1900 102),(R Z6941 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2906 u104 104),Z7652,(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u22 Z1088 22),(R (R Z5769 u36 36) u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2156,(R Z7084 u88 88),Z2156,Z2156⟩,Z3177,(R (R Z4558 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4919 u76 76) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1180 u88 88),Z5819,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R Z7173 u82 82),Z2217,Z2217⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z5101,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨(R u26 Z1398 26),(R Z6186 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),(R (R Z7265 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3564⟩,⟨⟨Z671,Z5297,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6707,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7504 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨Z969,(R Z5650 u124 124),Z969,Z969⟩,⟨Z2016,(R (R Z6978 u70 70) u110 110),Z2016,Z2016⟩,Z2977,Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1282 u90 90),(R Z5837 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2263 u36 36),(R Z7197 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5149 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6294 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2541,(R (R Z7283 u82 82) u110 110),Z2541,Z2541⟩,Z3617⟩,⟨⟨(R u15 Z727 15),Z5440,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6893 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2793 102),(R (R Z7524 u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3829⟩,⟨⟨Z988,(R (R Z5713 u36 36) u100 100),Z988,Z988⟩,⟨Z2107,(R (R Z7020 u70 70) u104 104),Z2107,Z2107⟩,(R u63 Z3037 63),Z4328⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1302 26),Z5959,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2347,(R Z7215 u82 82),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5211,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1500,Z6491,Z1500,Z1500⟩,⟨(R u49 Z2595 49),Z7335,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3661⟩,⟨⟨(R u79 Z757 79),(R (R Z5470 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R Z6914 u70 70) u82 82),Z1808,Z1808⟩,⟨Z2855,(R Z7559 u88 88),Z2855,Z2855⟩,Z3874⟩,⟨⟨(R Z1074 u86 86),Z5747,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2139,(R Z7045 u82 82),Z2139,Z2139⟩,(R u63 Z3128 63),Z4470⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5061,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,(R (R Z6087 u70 70) u110 110),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7238 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3434⟩,⟨⟨Z589,Z5261,Z589,Z589⟩,⟨(R u22 Z1520 22),Z6623,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2671 u36 36),Z7432,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5588 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R Z6946 u70 70) u88 88),Z1911,Z1911⟩,⟨(R (R Z2910 u88 88) u104 104),Z7661,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u22 Z1092 22),(R (R Z5773 u36 36) u100 100),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2170,(R Z7090 u88 88),Z2170,Z2170⟩,Z3196,(R (R Z4578 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z5824,Z1187,Z1187⟩,⟨Z2237,(R Z7180 u82 82),Z2237,Z2237⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),Z5124,(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104)⟩,⟨(R u26 Z1405 26),(R Z6203 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2526 113),(R Z7270 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3574⟩,⟨⟨Z691,Z5304,Z691,Z691⟩,⟨Z1627,Z6777,Z1627,Z1627⟩,⟨(R u113 Z2739 113),(R (R Z7508 u88 88) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨Z973,Z5659,Z973,Z973⟩,⟨(R Z2027 u104 104),(R Z6982 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2986,Z4222⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1287,(R Z5850 u124 124),Z1287,Z1287⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z7202 u82 82) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u63 Z3269 63)⟩,⟨⟨Z472,(R (R (R Z5155 u36 36) u100 100) u124 124),Z472,Z472⟩,⟨Z1471,(R Z6371 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2545 49),(R (R Z7288 u82 82) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),Z5446,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6901 u70 70) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7538 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3843⟩,⟨⟨Z1006,Z5726,Z1006,Z1006⟩,⟨Z2113,(R Z7030 u70 70),Z2113,Z2113⟩,(R u127 Z3062 127),Z4356⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5033 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1306 26),Z6027,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2358,(R Z7225 u82 82),Z2358,Z2358⟩,Z3326⟩,⟨⟨(R u15 Z524 15),Z5217,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1507 26),Z6551,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),Z7389,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨(R u15 Z764 15),Z5490,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R Z6929 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2871,Z7567,Z2871,Z2871⟩,Z3881⟩,⟨⟨(R u22 Z1079 22),(R (R Z5761 u36 36) u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2146,(R Z7052 u82 82),Z2146,Z2146⟩,(R u127 Z3153 127),(R (R Z4514 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5068,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z6103 u82 82),Z1375,Z1375⟩,⟨Z2454,(R Z7243 u82 82),Z2454,Z2454⟩,Z3458⟩,⟨⟨(R u15 Z621 15),Z5267,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z6663,Z1542,Z1542⟩,⟨Z2686,Z7481,Z2686,Z2686⟩,Z3722⟩,⟨⟨Z938,Z5605,Z938,Z938⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R Z6954 u70 70) u88 88),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R u49 Z2932 49),(R Z7667 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2177,Z7102,Z2177,Z2177⟩,Z3203,(R (R Z4588 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4936 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1195 22),Z5828,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2242,(R Z7186 u82 82),Z2242,Z2242⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z424 1),Z5135,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1409 26),(R Z6215 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2530 113),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨Z695,Z5309,Z695,Z695⟩,⟨Z1645,(R (R Z6884 u70 70) u82 82),Z1645,Z1645⟩,⟨Z2753,(R Z7512 u88 88),Z2753,Z2753⟩,Z3793⟩,⟨⟨Z977,Z5690,Z977,Z977⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R Z6988 u70 70) u110 110),(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,(R (R Z3013 u90 90) u124 124),Z4238⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5010 u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1293 26),Z5857,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7206 u82 82) u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R u63 Z3273 63)⟩,⟨⟨Z481,Z5175,Z481,Z481⟩,⟨Z1481,(R Z6383 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2551 49),(R Z7292 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),Z5457,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),(R (R Z6906 u70 70) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5735,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2125,(R Z7036 u70 70),Z2125,Z2125⟩,Z3091,Z4424⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5047 u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1310 26),(R (R Z6046 u70 70) u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2367,(R Z7230 u82 82),Z2367,Z2367⟩,Z3357⟩,⟨⟨(R u79 Z555 79),Z5221,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z6567,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u113 Z2624 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3690⟩,⟨⟨(R u79 Z787 79),Z5498,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z6935 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2880,Z7626,Z2880,Z2880⟩,(R Z4062 u76 76)⟩,⟨⟨(R u22 Z1083 22),(R (R Z5765 u36 36) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2150,Z7077,Z2150,Z2150⟩,(R u127 Z3164 127),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z5089,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1389,Z6147,Z1389,Z1389⟩,⟨Z2479,(R Z7247 u82 82),Z2479,Z2479⟩,Z3498⟩,⟨⟨(R u79 Z646 79),(R (R Z5274 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6679,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7489 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3729⟩,⟨⟨Z948,(R (R Z5613 u36 36) u100 100),Z948,Z948⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R Z6960 u70 70),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2947 113),Z7673,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4132⟩,⟨⟨Z1135,(R (R Z5782 u36 36) u100 100),Z1135,Z1135⟩,⟨(R Z2184 u110 110),Z7112,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3214,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R (R Z5787 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2192,Z7132,Z2192,Z2192⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z344 79),Z5097,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1395 26),(R Z6174 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2509 49),(R (R Z7261 u82 82) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3545⟩,⟨⟨(R u79 Z658 79),Z5294,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6695 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),(R Z7501 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3749⟩,⟨⟨Z964,Z5635,Z964,Z964⟩,⟨Z1984,(R (R Z6975 u70 70) u104 104),Z1984,Z1984⟩,⟨(R u113 Z2958 113),(R Z7717 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4964 u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1273,Z5834,Z1273,Z1273⟩,⟨Z2255,(R Z7192 u82 82),Z2255,Z2255⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),Z5144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6231 u82 82),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2537 113),(R (R Z7279 u82 82) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3614⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5433 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6889 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2787 102),(R Z7519 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3811⟩,⟨⟨Z983,(R (R Z5710 u36 36) u100 100),Z983,Z983⟩,⟨Z2083,(R Z7008 u70 70),Z2083,Z2083⟩,Z3018,Z4250⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1299 26),(R Z5869 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2343 u110 110),(R (R Z7212 u82 82) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5187,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1496,Z6411,Z1496,Z1496⟩,⟨(R u113 Z2573 113),(R Z7317 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3647⟩,⟨⟨(R u79 Z749 79),Z5463,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z6911 u70 70) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7556 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨(R Z1070 u86 86),Z5743,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,(R Z7041 u82 82),Z2136,Z2136⟩,Z3097,Z4456⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5053 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z6082 u70 70),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7235 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨Z586,Z5255,Z586,Z586⟩,⟨(R u26 (R u22 Z1517 22) 26),Z6611,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2636 113),Z7422,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5505,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),(R Z6943 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2907 u88 88),(R Z7653 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨(R u22 Z1089 22),(R (R Z5770 u36 36) u100 100),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2164,(R Z7086 u88 88),Z2164,Z2164⟩,Z3183,(R (R Z4570 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4920 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1183 22),Z5820,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2223,(R (R Z7174 u82 82) u88 88),Z2223,Z2223⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R Z5117 u36 36) u100 100),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,⟨Z1400,(R Z6195 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z7266 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3566⟩,⟨⟨Z680,Z5299,Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6711,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨Z970,Z5651,Z970,Z970⟩,⟨Z2022,(R Z6979 u70 70),Z2022,Z2022⟩,(R u26 Z2978 26),Z4208⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4988 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1283 u90 90),Z5838,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2264 u36 36),(R Z7199 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u63 Z3266 63)⟩,⟨⟨Z455,(R (R Z5152 u36 36) u100 100),Z455,Z455⟩,⟨Z1468,Z6330,Z1468,Z1468⟩,⟨(R u49 Z2542 49),(R Z7284 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3618⟩,⟨⟨(R u15 Z728 15),Z5442,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6894 u70 70) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2796 102),(R Z7530 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3830⟩,⟨⟨Z989,(R (R Z5714 u36 36) u100 100),Z989,Z989⟩,⟨Z2108,(R (R Z7021 u70 70) u104 104),Z2108,Z2108⟩,(R u127 Z3056 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5030 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1303 26),Z5999,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2349,(R Z7216 u82 82),Z2349,Z2349⟩,Z3318⟩,⟨⟨Z512,(R (R Z5212 u36 36) u100 100),Z512,Z512⟩,⟨(R u22 Z1502 22),Z6535,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2596 49),(R Z7336 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3663⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R (R Z6915 u70 70) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,(R Z7560 u88 88),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z1075,(R Z5748 u124 124),Z1075,Z1075⟩,⟨Z2141,(R (R Z7046 u82 82) u104 104),Z2141,Z2141⟩,(R u63 Z3140 63),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5062,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1369,(R Z6091 u70 70),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7239 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3437⟩,⟨⟨Z590,Z5264,Z590,Z590⟩,⟨Z1529,Z6627,Z1529,Z1529⟩,⟨(R Z2672 u36 36),(R Z7440 u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5591,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z6947 u70 70) u88 88),Z1923,Z1923⟩,⟨(R (R Z2911 u88 88) u104 104),Z7662,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u22 Z1093 22),(R (R Z5774 u36 36) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2171,(R (R Z7091 u88 88) u110 110),Z2171,Z2171⟩,Z3199,(R (R (R Z4582 u36 36) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4933 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1189,Z5825,Z1189,Z1189⟩,⟨Z2238,(R (R Z7181 u82 82) u104 104),Z2238,Z2238⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,(R (R Z5128 u36 36) u100 100),Z406,Z406⟩,⟨(R u26 Z1406 26),(R (R Z6207 u82 82) u104 104),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2527 113),(R Z7271 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨Z692,Z5306,Z692,Z692⟩,⟨Z1629,Z6791,Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z7509 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3769⟩,⟨⟨Z974,Z5660,Z974,Z974⟩,⟨(R Z2028 u104 104),(R Z6983 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2997,Z4226⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5005 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1289 26),Z5853,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7203 u82 82) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u26 Z473 26),(R (R Z5156 u36 36) u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1478,(R (R Z6373 u88 88) u104 104),Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3633⟩,⟨⟨(R u15 Z737 15),Z5450,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6902 u70 70) u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R Z7541 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨Z1016,Z5727,Z1016,Z1016⟩,⟨Z2115,(R (R Z7033 u70 70) u110 110),Z2115,Z2115⟩,(R u127 Z3063 127),Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5038 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1307 26),(R Z6031 u70 70),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2360,(R Z7226 u82 82),Z2360,Z2360⟩,Z3327⟩,⟨⟨(R u15 Z531 15),Z5218,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1508 22),(R Z6555 u110 110),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2621 113),Z7395,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3670⟩,⟨⟨(R u15 Z765 15),Z5491,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z6930 u70 70),Z1817,Z1817⟩,⟨Z2872,Z7573,Z2872,Z2872⟩,Z3882⟩,⟨⟨(R u22 Z1080 22),(R (R Z5762 u36 36) u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2147,(R Z7054 u88 88),Z2147,Z2147⟩,(R u127 Z3154 127),Z4538⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5069,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1376,Z6111,Z1376,Z1376⟩,⟨Z2465,(R (R Z7244 u82 82) u110 110),Z2465,Z2465⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R (R Z5269 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6667,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7482,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3725⟩,⟨⟨Z939,(R Z5606 u124 124),Z939,Z939⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z6956 u70 70) u88 88),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z7668 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4122⟩,⟨⟨(R u22 Z1101 22),(R (R Z5779 u36 36) u100 100),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2178,Z7107,Z2178,Z2178⟩,Z3208,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4955 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1197 22),Z5829,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2248,(R Z7187 u82 82),Z2248,Z2248⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5138 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1410 26),(R Z6216 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2531 113),(R (R Z7275 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591⟩,⟨⟨Z696,(R Z5310 u124 124),Z696,Z696⟩,⟨Z1648,(R Z6885 u70 70),Z1648,Z1648⟩,⟨(R u22 Z2768 22),(R Z7513 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3794⟩,⟨⟨Z979,Z5693,Z979,Z979⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),(R Z6989 u70 70),(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,(R (R Z3014 u90 90) u124 124),Z4240⟩⟩,⟨⟨⟨Z88,(R (R (R Z5013 u36 36) u76 76) u100 100),Z88,Z88⟩,⟨(R u26 Z1295 26),(R Z5860 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2295,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2295,Z2295⟩,(R u63 Z3274 63)⟩,⟨⟨Z492,(R Z5176 u124 124),Z492,Z492⟩,⟨Z1482,(R Z6384 u88 88),Z1482,Z1482⟩,⟨(R u113 Z2568 113),(R Z7308 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),Z5459,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1755 102),(R (R Z6907 u70 70) u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2840 127),(R (R Z7549 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5737,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2131,(R Z7037 u82 82),Z2131,Z2131⟩,Z3093,Z4426⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5049 u76 76) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u26 Z1311 26),(R Z6063 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2369 u38 38),(R (R Z7231 u82 82) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3359⟩,⟨⟨(R u79 Z556 79),Z5236,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z6571,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2632 113),(R Z7406 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3691⟩,⟨⟨(R u79 Z788 79),Z5499,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),(R Z6936 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2883,(R Z7636 u104 104),Z2883,Z2883⟩,(R Z4064 u76 76)⟩,⟨⟨(R u22 Z1084 22),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2152,Z7080,Z2152,Z2152⟩,(R u127 Z3165 127),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z5091,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1390,Z6151,Z1390,Z1390⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7257 u82 82),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3505⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6682,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7491 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3742⟩,⟨⟨Z949,(R (R Z5614 u36 36) u100 100),Z949,Z949⟩,⟨Z1977,(R Z6969 u70 70),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7680,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4138⟩,⟨⟨Z1141,(R (R Z5783 u36 36) u100 100),Z1141,Z1141⟩,⟨(R Z2185 u110 110),Z7113,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3216,Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20203 ok20203)
