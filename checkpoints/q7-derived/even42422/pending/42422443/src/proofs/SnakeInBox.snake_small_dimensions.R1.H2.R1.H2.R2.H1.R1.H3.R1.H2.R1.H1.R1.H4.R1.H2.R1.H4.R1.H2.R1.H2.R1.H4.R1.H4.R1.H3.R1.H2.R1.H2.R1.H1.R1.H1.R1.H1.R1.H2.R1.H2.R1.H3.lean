import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 1099008059235991564) (lf 90117)) (node (lf 319523) (lf 927843788759089210) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 131951865233436) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 122609640030220) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 756683911430455428) (lf 3227987) (lf 1044928579017981988) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 1135026965952036954) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972369477) (lf 8855256906177794457646) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991999184944) (lf 1062972118746890278) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10134659219) (lf 3383707) (lf 891806189405732906) (lf 10134659219)) (node (lf 7852204069) (lf 9297978747454954586128) (lf 7852204069) (lf 7852204069)) (node (lf 66526963769429) (lf 954865383637680186) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 945866978798223434) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 127550328897584) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 981880382318559256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9298167932724164952142) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8560262102494514708488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3375413) (lf 9002776801278559600660) (lf 1204363)) (node (lf 127005875314855) (lf 1080969474624847936) (lf 127005875314855) (lf 127005875314855)) (node (lf 1941701) (lf 1080949680529866780) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 882786897200971796) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3244381) (lf 891810587452260388) (lf 11476885643)) (node (lf 1433647) (lf 954842291477086224) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 11677925422) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 107758515421232) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 878297594512916496) (lf 1098971775352143914) (lf 5704458261)) (node (lf 135802102669479) (lf 116557896908816) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 8265069192104676802624) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164980977407000588) (lf 837761900606865448) (lf 8707908139066776682552) (lf 10478164980977407000588)) (node (lf 1564859) (lf 14227767320) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 8855446081551400173658) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 107756703219724) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8560090972305744085012) (lf 4630814725)) (node (lf 57727649128487) (lf 1335416) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695889) (lf 8264979106917989695528) (lf 1695889) (lf 1695889)) (node (lf 139104396091627) (lf 122606686879780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3178857) (lf 1098986069003108388) (lf 11745239183)) (node (lf 3288719377) (lf 8264843985735028801552) (lf 3288719377) (lf 3288719377)) (node (lf 1098997070630109332) (lf 1008901982096457774) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131109) (lf 1004418177570586674) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 101161244229680) (lf 5838675991)) (node (lf 31339772715033) (lf 8855401004873196158992) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 117661971955796) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 74770012209160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319063) (lf 878301994572759086) (lf 1098993765584699474) (lf 1319063)) (node (lf 614467) (lf 1080987063388209176) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 122604673695752) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 828755793682972684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 1098959680724238356) (lf 11208351879)) (node (lf 128105521160359) (lf 981901280086278228) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 8265096200508301541416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194343) (lf 127558314950692) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035244958226898321416) (lf 3375481) (lf 1062977062656868388) (lf 10035244958226898321416)) (node (lf 3959873587) (lf 6862972500923845558288) (lf 3959873587) (lf 3959873587)) (node (lf 135804116164807) (lf 8043708257722201391158) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 1004418178778546244) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846089) (lf 113260637044760) (lf 1062958370958917680) (lf 48932092846089)) (node (lf 12886417576) (lf 1008892084880637976) (lf 12886417576) (lf 12886417576)) (node (lf 1843423) (lf 15033368672) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 765686706665242632) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 878307492667850806) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 8855220867485170778140) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 93464864047116) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 129749620228108) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3506473) (lf 828743699055018004) (lf 155659)) (node (lf 1466531) (lf 1008913531397734458) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 7896161312436369653788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 14966030348) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368641532038) (lf 3424597) (lf 101158828245028) (lf 92368641532038)) (node (lf 3288686629) (lf 1135030262339436640) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045651) (lf 8855274920576303972398) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194349) (lf 122606955397162) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 3506559) (lf 1044928579018031146) (lf 12013723795)) (node (lf 1387172460663029796) (lf 8264979093723850162192) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 12691900407449987498068) (lf 8855446063959214129210) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 1044946171204460618) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 954870333855924252) (lf 1099005860212703280) (lf 12550627467)) (node (lf 16980123805) (lf 1135002771930857496) (lf 16980123805) (lf 16980123805)) (node (lf 942187) (lf 8855419056655101018196) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 9003056017858387312648) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3359031) (lf 891794094777827348) (lf 1597587)) (node (lf 6715398561535624495238) (lf 13826023502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 7822203205952626606120) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957195) (lf 3408225) (lf 1062947375842476068) (lf 1140957195)) (node (lf 91277957943850287122137102) (lf 1080943082922508304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307530437) (lf 927837188803641390) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 122609640030256) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 878304191582781456) (lf 882803388063301680) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 131951059927056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 134155384815708) (lf 16846250171) (lf 16846250171))) (node (node (lf 87971467575444) (lf 954870334661230632) (lf 9002956971651933814852) (lf 87971467575444)) (node (lf 11806208975238511067168) (lf 16107044888) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8929278100447367282850) (lf 1080987063925211232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 118753161674764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 107762072748165) (lf 3506497) (lf 9002839851673342902292) (lf 107762072748165)) (node (lf 31339370061861) (lf 16912449603) (lf 31339370061861) (lf 31339370061861)) (node (lf 1843345) (lf 8265006128515753967656) (lf 1843345) (lf 1843345)) (node (lf 16175177957) (lf 6375735332) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222791) (lf 3244397) (lf 1098987168514752548) (lf 11745222791)) (node (lf 62126769446959) (lf 6420223621556246741008) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106587207) (lf 1135002771931463726) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 1099000916571226162) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 1134996725959720976) (lf 891820483057057840) (lf 14429642899)) (node (lf 8120705081) (lf 981863891657768976) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 14228062292) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 909801896485879816) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 954858784151683107) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 138546787581976) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1004411577682149384) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 1044928579017981964) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 91262686642212) (lf 13356032135)) (node (lf 127555698237606) (lf 116556286296131) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 8855401018067335692328) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 1004396186532397094) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956873) (lf 3506553) (lf 828753594659766310) (lf 9731956873)) (node (lf 133602945163411) (lf 8043564121643404345360) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 981884782378696758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 1044942872669577284) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210760) (lf 123156241842200) (lf 1044946171204288560) (lf 84628054252200188107210760)) (node (lf 11585104751532957909034) (lf 783718697226534936) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 16912449656) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 828737101985349640) (lf 2105535) (lf 2105535))) (node (node (lf 6509830169) (lf 927848737836482614) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 8855256896282189807644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 14965669900) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 882806686598234124) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 81370034765844) (lf 1138821)) (node (lf 1368103) (lf 1135009371618508858) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 954848890963263516) (lf 13893197963) (lf 13893197963)) (node (lf 131957033566376) (lf 134155384815628) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 2885787659) (lf 3490135) (lf 115454224236580) (lf 2885787659)) (node (lf 7315218469) (lf 702640708586242064) (lf 7315218469) (lf 7315218469)) (node (lf 64327135158293) (lf 8855301942174068244526) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952557) (lf 1004411579963850794) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 123156241842243) (lf 8707664936990316838954) (lf 14161436819)) (node (lf 65424633159703) (lf 105562780467216) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 116561118134336) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615707) (lf 1004421478253002834) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 9002902918560800620594) (lf 1286173)) (node (lf 138551351525532) (lf 100063611633688) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990885) (lf 9298167936022699835476) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 909808493555515404) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 81370034864148) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 14631067738) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8855220874082240544808) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234301610) (lf 972858889748545556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3514795) (lf 1044936275599491108) (lf 1171471)) (node (lf 131403384938639) (lf 6420169578360718196752) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 9298113871936450363438) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 127558314950704) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 13087408144) (lf 1044932977064558640) (lf 116558702747794)) (node (lf 1515577) (lf 8265069165716397735952) (lf 1515577) (lf 1515577)) (node (lf 999919527894007962) (lf 1080969471739166784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 828737101985054728) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1008913530189774888) (lf 8707908145663846449220) (lf 778273)) (node (lf 96718788228421268019740704) (lf 1008919572671741976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 122607492390962) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 134148203511820) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 882786896999645204) (lf 2617319431)) (node (lf 57728185999397) (lf 963883583041880142) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 117659019165736) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 107758515421220) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3441009) (lf 1098993765584617508) (lf 1187857)) (node (lf 7583703081) (lf 7822176171160722800656) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 8855301946572114755638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754132) (lf 1004418177973239864) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 963870385950048390) (lf 95668450738200) (lf 107758314094640) (lf 963870385950048390)) (node (lf 35737953443865) (lf 9298167898639304491024) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492374438441861148) (lf 131955757547606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007735) (lf 1044909887320260616) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 981891932828155950) (lf 1237135) (lf 1237135)) (node (lf 1459212463387459588) (lf 7822176177757792567324) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986815079) (lf 1062972116733624328) (lf 7986815079) (lf 7986815079)) (node (lf 3391763) (lf 101158828245004) (lf 3391763) (lf 3391763)))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 1044926379994693668) (lf 22541666164743)) (node (lf 127555698237576) (lf 1008923975214694486) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605361344659) (lf 8855446054063609479208) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 1004403883113906214) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3375485) (lf 1062940778772693030) (lf 1812111379)) (node (lf 1089973376418857106) (lf 9297942718657935556624) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 105565599039546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 1004413780866187334) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107144219) (lf 10939727896) (lf 115454895603760) (lf 6107144219)) (node (lf 12550824091) (lf 92367030124568) (lf 12550824091) (lf 12550824091)) (node (lf 12986944728738600517664) (lf 954876378753957966) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 972852292208689160) (lf 2056383) (lf 2056383))) (node (node (lf 10805813393) (lf 1008913531129298998) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 7822284264148849655836) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 122607894986764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1098979471933243404) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 747678905225494548) (lf 1138823)) (node (lf 100617059377319) (lf 13087801408) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 8855419025868775440412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 1004393986301149204) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033385995) (lf 3359067) (lf 129749620228132) (lf 5033385995)) (node (lf 7315267597) (lf 837748699420622864) (lf 7315267597) (lf 7315267597)) (node (lf 64327403610181) (lf 117659421818926) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 122606955757610) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946329107) (lf 878287698908119056) (lf 8707755008982864412714) (lf 1946329107)) (node (lf 101717107957927) (lf 8265006115321614434320) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034163412) (lf 131954281152576) (lf 15034163412) (lf 15034163412)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 10477894764999764770828) (lf 1134996726765027356) (lf 9002893914660080746552) (lf 10477894764999764770828)) (node (lf 516155) (lf 1008911876090232856) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 8265123247394833252438) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 91262015537164) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 6789203541226405904404) (lf 2483134469)) (node (lf 22542605918217) (lf 16107044899) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714383) (lf 8855256902879259574312) (lf 16040714383) (lf 16040714383)) (node (lf 7584194661) (lf 1044916484390510612) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301723143) (lf 3228003) (lf 945863679390810148) (lf 5301723143)) (node (lf 1071961176664227982) (lf 85771570872336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 8265123225404600696878) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131123) (lf 134148203995184) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237015) (lf 963859940119330832) (lf 891813885987192880) (lf 1237015)) (node (lf 8120639543) (lf 8855391997673941401616) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 123159127523406) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025498824900700) (lf 6567707497755597504520) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 188431) (lf 107213658980392) (lf 9002983994349209714758) (lf 188431)) (node (lf 1153027620231119008) (lf 1080981565829988376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 122604673400840) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1062940778772611084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 945837291782946836) (lf 9597689991)) (node (lf 57727649128457) (lf 1080977173353726030) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222141603906) (lf 11275272232) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584210991) (lf 122609103093796) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 3539313) (lf 1098997064119549988) (lf 18143082815497)) (node (lf 62125695639569) (lf 8855193839290336739344) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748119) (lf 123157516910646) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 107214866432024) (lf 909835981346619440) (lf 48930482233365)) (node (lf 106115288719529) (lf 783712100156669976) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 131956025983066) (lf 794719) (lf 794719)) (node (lf 974943) (lf 6789149491433807593480) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 95668451344430) (lf 1826959) (lf 1826959)) (node (lf 15369674949) (lf 6862972507520915324956) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 6375637004) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 115454224236556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3490127) (lf 828755793682972708) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 1008926174237950042) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 100067235512366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084186217) (lf 1004413778718703654) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422773267) (lf 3473789) (lf 8707908129171172032550) (lf 3422773267)) (node (lf 3422855189) (lf 8043600150440423374864) (lf 3422855189) (lf 3422855189)) (node (lf 48934106603545) (lf 12483231802) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077753) (lf 122608834805830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 878294296783290396) (lf 118753430536240) (lf 6107389979)) (node (lf 102816351084699) (lf 11677319192) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821465) (lf 8265123242996786741326) (lf 17248821465) (lf 17248821465)) (node (lf 1958111) (lf 1098953083654111240) (lf 1958111) (lf 1958111))) (node (node (lf 15101075617) (lf 107214598504502) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 116558702215196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 122608834625548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 1098997064119549964) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 765693303332306964) (lf 155653)) (node (lf 417827) (lf 954865386523361338) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 10469965852) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404841) (lf 118753631862796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79174032212100) (lf 3277139) (lf 1062942977795899428) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 1080987068958376032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 819750797746552878) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242032) (lf 1099000915765919782) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10403094675) (lf 3408255) (lf 909820588183650346) (lf 10403094675)) (node (lf 7852204053) (lf 102264245534736) (lf 7852204053) (lf 7852204053)) (node (lf 53332287332377) (lf 8265105217603160948794) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 972888576562495562) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 129749620588592) (lf 14698127515)) (node (lf 12953542813) (lf 1008901980485435416) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 1080977168320561230) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 9002983960264349253640) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3391797) (lf 801722100888240148) (lf 1335435)) (node (lf 127004935774343) (lf 107215269593152) (lf 127004935774343) (lf 127004935774343)) (node (lf 15839346884) (lf 9298239962830412316700) (lf 15839346884) (lf 15839346884)) (node (lf 15906726091) (lf 1004410478975811604) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3277149) (lf 972875381952888868) (lf 13624500363)) (node (lf 26941189349415) (lf 963849490866044944) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 138550143057966) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 122608700391472) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946329093) (lf 819744752043212816) (lf 8707908131370195288106) (lf 1946329093)) (node (lf 135801968418983) (lf 117657408552976) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 8043735284817523802176) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 127550328922204) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875768844) (lf 878304193193394216) (lf 9003056044246666379320) (lf 10478164982626875768844)) (node (lf 1564855) (lf 14362001432) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1008926171352268890) (lf 1925283) (lf 1925283)) (node (lf 1157563658807279808) (lf 108856349065228) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 7231952420594004721684) (lf 10000343173)) (node (lf 31338833174537) (lf 1597560) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101190289) (lf 8855274917277769089064) (lf 15101190289) (lf 15101190289)) (node (lf 16175177963) (lf 105014769303588) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892722831) (lf 3211625) (lf 945864778902454308) (lf 13892722831)) (node (lf 7583703087) (lf 8855139796094808195088) (lf 7583703087) (lf 7583703087)) (node (lf 1098995421161226388) (lf 9298167915131978907694) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 1004421476105519154) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 1044936275599491120) (lf 3691175955)) (node (lf 66524279136281) (lf 963849493148254224) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 119860995244116) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 801715503818375176) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319055) (lf 11678277678) (lf 1062968266563747928) (lf 1319055)) (node (lf 680003) (lf 123153356161048) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1004400582565707784) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 882798990016725004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 8855392010868080934952) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 129749620613156) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035244966473436872716) (lf 3408249) (lf 1099005860212703268) (lf 10035244966473436872716)) (node (lf 92487031319406406267060242) (lf 7084333429808762830864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 118211661586583) (lf 8855392018564662329398) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1004421477313478724) (lf 7986798647) (lf 7986798647))) (node (node (lf 84626873552489231146975240) (lf 116561319460888) (lf 1098987168514752560) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 1080949679992307736) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 138553498501216) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 765686709618032648) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 12215148598) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 783712105122873372) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 122606955347980) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 134148203610124) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 882786895388770324) (lf 286739)) (node (lf 335909) (lf 1080971125435793466) (lf 335909) (lf 335909)) (node (lf 99740291233317385788735498) (lf 8043735265026314502172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 127550328922124) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368641532036) (lf 3359063) (lf 107756703318052) (lf 92368641532036)) (node (lf 3288686605) (lf 1135030264486920288) (lf 3288686605) (lf 3288686605)) (node (lf 51132995624981) (lf 837765196256067630) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194345) (lf 1004400584847409194) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 3539327) (lf 1062942977795948586) (lf 14161207443)) (node (lf 1387172460663029780) (lf 8855274904083629555728) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 12691900403601495457816) (lf 1008908579166224442) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056315) (lf 1062960569982378058) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 1099008059235991600) (lf 14698111115)) (node (lf 12886425756) (lf 864791188308672536) (lf 12886425756) (lf 12886425756)) (node (lf 106994141370981130044981282) (lf 981901275053113428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 81366276538380) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 909808493555744788) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 14227767331) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339945998) (lf 7895990182247599030312) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140957189) (lf 3440993) (lf 882806686598234148) (lf 1140957189)) (node (lf 96218744414351) (lf 79172890460176) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 8265096203806836424750) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 122610042732592) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 864780748316999696) (lf 909824986230177840) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9664659472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 8855419045659984740416) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 666607512983797768) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 963877533915988008) (lf 972885277826285636) (lf 270363)) (node (lf 11806492703664705568816) (lf 983064) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 6174310412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3522881) (lf 7453367392674450538516) (lf 1105927)) (node (lf 26940786647049) (lf 16913031292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974417) (lf 8855301938875533361192) (lf 1974417) (lf 1974417)) (node (lf 16980517101) (lf 14965669924) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3285391) (lf 1062960569982205988) (lf 13892706439)) (node (lf 62125695688721) (lf 6862945479326081286160) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254343) (lf 7822257256844736544822) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 1004410481391730744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 1135014318145765392) (lf 909834881834975280) (lf 12282159239)) (node (lf 3825541145) (lf 9298140877041540218896) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 138552693194836) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 945830694041714696) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 954858784151855150) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 6420223628153316507676) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 909801897895477256) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 1062942977795899404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 801731996492808228) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 116561319755860) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410819158163) (lf 8855419032465845207080) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911055) (lf 122606686961702) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3539321) (lf 891803990382477350) (lf 10805715081)) (node (lf 837769598262853778) (lf 8264925050528321617936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 8855446061760190873654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1062957271447494724) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107194376) (lf 123158389325848) (lf 1062960569982206000) (lf 84628054252200188107194376)) (node (lf 11585104751532957909018) (lf 864783491727163416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313305) (lf 8043735292514105196622) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056439) (lf 882780298319101960) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 954870335600754742) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 102265050841116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 97862910623756) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 972878680487821324) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1044916484390027284) (lf 1204357)) (node (lf 30239724216359) (lf 12885426211) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 9298113862040845713436) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 81370236092436) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3539287) (lf 118753161773092) (lf 5033271307)) (node (lf 7315218445) (lf 756683904919994384) (lf 7315218445) (lf 7315218445)) (node (lf 51133264076869) (lf 864786794020339758) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952553) (lf 909820589593149482) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 89619861536784) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7822284257551779889168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687700) (lf 117660629778496) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615675) (lf 115455097012306) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 9002983983354093436978) (lf 51129237069837)) (node (lf 16912957596) (lf 12482723864) (lf 16912957596) (lf 16912957596)) (node (lf 1876163) (lf 1080980466855444564) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 945837291111350284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 1044916484390125588) (lf 2483101701)) (node (lf 1384489) (lf 14631329882) (lf 1384489) (lf 1384489)) (node (lf 13893197967) (lf 783718702192640040) (lf 13893197967) (lf 13893197967)) (node (lf 1941613) (lf 1004421474092253204) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3539297) (lf 1062950674377408548) (lf 3154255887)) (node (lf 855780147877691534) (lf 6715317483540607893520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 8265105211006091182126) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 129749620351024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 927831143100301328) (lf 1062947375842476080) (lf 116558232961156)) (node (lf 4362543159) (lf 927820696129224720) (lf 4362543159) (lf 4362543159)) (node (lf 1126021967331868826) (lf 116562057658446) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020102025499227619436) (lf 882780298318807048) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 221207) (lf 1080956280485314600) (lf 9003056050843736145988) (lf 221207)) (node (lf 12953526433) (lf 113257751363608) (lf 12953526433) (lf 12953526433)) (node (lf 7047258149) (lf 122608700391487) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 91262686642188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 57727112224777) (lf 981897981551394894) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 119858042454056) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211051) (lf 122608700391460) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 3457393) (lf 118753430536228) (lf 9346855575561)) (node (lf 4362477585) (lf 7895963147455695224848) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215052822) (lf 864791192066850870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706416615636) (lf 1004421476508172344) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13745439023113) (lf 107214061027352) (lf 1044942872669356080) (lf 13745439023113)) (node (lf 66524816023593) (lf 1080943083460100112) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 14362280022) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007727) (lf 1062924286098178056) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1008901984982138926) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 8264898035527627112476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1099000913752653832) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 107756703318028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 1062940778772611108) (lf 13745036271621)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 1008898683561574440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 882796792805621798) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3391869) (lf 1098969576328527910) (lf 3422724115)) (node (lf 3825623077) (lf 7084369458605781860368) (lf 3825623077) (lf 3825623077)) (node (lf 1777753) (lf 116560715481146) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 1004418178912763974) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959644179) (lf 13087211544) (lf 1044950569250865200) (lf 3959644179)) (node (lf 16845856947) (lf 819750793317302296) (lf 16845856947) (lf 16845856947)) (node (lf 106390194929471084095537184) (lf 8043744299713359953998) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 74772965097480) (lf 2023663) (lf 2023663))) (node (node (lf 12953329821) (lf 1080963977066709046) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 8265006121918684200988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243881) (lf 107758515421196) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440927) (lf 1062957271447273484) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 765693303735009300) (lf 1204359)) (node (lf 96218610196615) (lf 927847087293972544) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663173) (lf 9298140883638609985564) (lf 1663173) (lf 1663173)) (node (lf 8255266891) (lf 81370236190740) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3391835) (lf 134148203610148) (lf 5033517067)) (node (lf 7315169293) (lf 864770297587499024) (lf 7315169293) (lf 7315169293)) (node (lf 48933972254741) (lf 119858445107246) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 1062972119015325738) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946361877) (lf 756694357259911184) (lf 972870984175124522) (lf 1946361877)) (node (lf 101717107957911) (lf 8855301925681393827856) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 12885884992) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 118753631895640) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 1135014318951071772) (lf 8707836081472738623544) (lf 85837127537679366701088780)) (node (lf 516151) (lf 1080969471201902616) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 981902374564741206) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 93461307228172) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 7231925398996240449556) (lf 4630618117)) (node (lf 57727112241189) (lf 16107462768) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 819747499211669544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 1062930883168428052) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 3260771) (lf 107758314094628) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 7600761199080276983824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 8855419035764380090414) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 1004403883919212594) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677910035) (lf 981874338628845584) (lf 909828284765110320) (lf 1677910035)) (node (lf 35737953558569) (lf 954842293893496848) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 131955220676686) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 9002677715489687502856) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778263) (lf 1134999476013858856) (lf 9002956974950468698186) (lf 778263)) (node (lf 1597507) (lf 1008926169741606936) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 666607518017028104) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 1098969576328445964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 9002956945263654748180) (lf 10134560903)) (node (lf 57728185999369) (lf 1135020366734786638) (lf 57728185999369) (lf 57728185999369)) (node (lf 102157552558725185994768402) (lf 138549740404776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449960527) (lf 122609640030244) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175837705) (lf 3178869) (lf 127550328897572) (lf 26939175837705)) (node (lf 62126769446929) (lf 756683910288834576) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415303) (lf 131953610063926) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147507) (lf 909834883244310596) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759285257) (lf 107215269134360) (lf 945864778902454320) (lf 31337759285257)) (node (lf 105565532897448) (lf 864776894657298456) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 14630715482) (lf 778331) (lf 778331)) (node (lf 909407) (lf 7969741112153366380552) (lf 909407) (lf 909407))) (node (node (lf 8191210140627507527822) (lf 107214061633582) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295801989) (lf 95667980976156) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 14965571596) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 118753161773068) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098951421956) (lf 3539279) (lf 882798990016725028) (lf 9740061028098951421956)) (node (lf 129205167055019) (lf 1008926176385433690) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 7822239238048180518958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695729) (lf 1004418176765280294) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570256915) (lf 3506557) (lf 801734195516145706) (lf 5570256915)) (node (lf 7852154917) (lf 8264961079325340647440) (lf 7852154917) (lf 7852154917)) (node (lf 66526963769431) (lf 138550948364346) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 1062958370959122502) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85232590957988797898440714) (lf 783715955829489692) (lf 1044953867785797680) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 927837185984806936) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272225) (lf 8855419053356566134862) (lf 15101272225) (lf 15101272225)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079))) (node (node (lf 1008911880453062800) (lf 864793393975787578) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 117658213859356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 111057050353676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 134148203970572) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 81367081975828) (lf 286725)) (node (lf 1368227) (lf 981886984287633466) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 138548935098396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789388457) (lf 122610042732556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 756683911430455428) (lf 3293523) (lf 1098971775351734308) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 123156242038880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 9297978763947629002798) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323209264) (lf 105014769352746) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12013707411) (lf 3441023) (lf 972870983906361386) (lf 12013707411)) (node (lf 7852040213) (lf 7822257235954015617040) (lf 7852040213) (lf 7852040213)) (node (lf 66526426865689) (lf 963872582892437562) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 1004421477716131914) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 10940022812) (lf 134148203970608) (lf 12550627475)) (node (lf 16980123835) (lf 1080959575597105176) (lf 16980123835) (lf 16980123835)) (node (lf 843843) (lf 8043744303011894837332) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 1044909887320719368) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3424565) (lf 828743699055116308) (lf 1597579)) (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 7084333443002902364200) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 891794096455729172) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820593553129611) (lf 3318163) (lf 97862709297188) (lf 909820593553129611)) (node (lf 26941189316623) (lf 981863889643962384) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 7822347324439237607470) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 122608834625584) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 878301992559493136) (lf 9003074050948594499626) (lf 5704491029)) (node (lf 135801968320663) (lf 119856431841296) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694811) (lf 8855392024062220468288) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 129749620613212) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361557) (lf 11275624488) (lf 7969939303522319876164) (lf 10537361557)) (node (lf 1564847) (lf 14630469656) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 9298167939321234718810) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 111055640756236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 7969822183543728963604) (lf 13221568645)) (node (lf 57728185999399) (lf 16912449571) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174932113) (lf 837761897721184296) (lf 16174932113) (lf 16174932113)) (node (lf 16980484331) (lf 122606955348004) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222795) (lf 3309929) (lf 972886377069330468) (lf 11745222795)) (node (lf 26941189333009) (lf 702640714760290320) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098997070629994644) (lf 1080959576134516782) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389566549) (lf 122607492628530) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 89619862323216) (lf 1062950674377408560) (lf 5838921751)) (node (lf 4362543145) (lf 8265123208911926280208) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 123159530176596) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050861) (lf 828737101985251336) (lf 17249050861) (lf 17249050861))) (node (node (lf 1564833) (lf 13087653934) (lf 1098997064119582808) (lf 1564833)) (node (lf 1614019) (lf 1135030259721961496) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 882780300131205128) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 891806189405683724) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 9003074038853966594068) (lf 11208417415)) (node (lf 128105521160329) (lf 1080980471888609364) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 954855488033030184) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 129757338239012) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035244966473436872712) (lf 3424633) (lf 1099008059235991588) (lf 10035244966473436872712)) (node (lf 102816619585683) (lf 95667175669776) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 954863184614424630) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 107758515617860) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 117658683621400) (lf 972888576092618800) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 85769960259608) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827031) (lf 16107110512) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 8707628889501600137224) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 13087719478) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 9297942725255005323292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 12818186252) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 97862709297164) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 891794094777729044) (lf 77978150488493595035746308)) (node (lf 303109) (lf 102265521111098) (lf 303109) (lf 303109)) (node (lf 14698537163) (lf 8265096193911231774748) (lf 14698537163) (lf 14698537163)) (node (lf 128108541542568) (lf 127558314950668) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1138699) (lf 3408215) (lf 108856349163556) (lf 1138699)) (node (lf 7315267627) (lf 131954482544752) (lf 7315267627) (lf 7315267627)) (node (lf 64327135158341) (lf 105564793733166) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 860288695306485802) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 89619861889040) (lf 1098971775351783466) (lf 12013756563)) (node (lf 1387172460662915092) (lf 837748703581650960) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 123709622509781) (lf 1080966173204283450) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615731) (lf 1062972121162809418) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 981874339434151964) (lf 7969822200036403380274) (lf 14698373275)) (node (lf 16913006778) (lf 12214255640) (lf 16913006778) (lf 16913006778)) (node (lf 1892581) (lf 9298140914424935563348) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 81367081844748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3424567) (lf 945837291111579668) (lf 1089541)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339913230) (lf 8043564134837543878696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250155) (lf 945837291984273428) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3473761) (lf 972878680487821348) (lf 1946296333)) (node (lf 131403384971431) (lf 1134986279256260624) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530389) (lf 8855392014166615818286) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 6376095792) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 878307490117713936) (lf 972875381952888880) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 138548129792016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 8855446067257749012544) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 74769206706184) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 981891932425502760) (lf 9002983993249698086980) (lf 270359)) (node (lf 11806492703664705568800) (lf 16912449560) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1135039055815180400) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 127550328438796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7748515297854340235284) (lf 1006706695)) (node (lf 57727649128485) (lf 954876383787122766) (lf 57727649128485) (lf 57727649128485)) (node (lf 16175079569) (lf 113260972589096) (lf 16175079569) (lf 16175079569)) (node (lf 16980484325) (lf 122607492284452) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892968591) (lf 3375473) (lf 115454895603748) (lf 13892968591)) (node (lf 4362477609) (lf 7084306408210998558736) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 105565330604086) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 1004411580903374904) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642887) (lf 107212852920344) (lf 945863679390810160) (lf 14429642887)) (node (lf 8120639529) (lf 8855446040869469945872) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 119861129461846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056887) (lf 972852292208590856) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 954870335063883822) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 6862945485923151052828) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 1004418174752014344) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 1098971775351734284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3260747) (lf 828753594659684388) (lf 1122313)) (node (lf 1044936279962468488) (lf 1135023667417153620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 981877085797302312) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 1004400584578973734) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170760) (lf 3187075) (lf 972868784883105830) (lf 87970662170760)) (node (lf 1089973376620322978) (lf 8855220860888101011472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 1008906380142968886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 1099000917779185732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 131952334995480) (lf 1098989367538040880) (lf 1269787)) (node (lf 11585104751532957843482) (lf 11274616856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555800609) (lf 8265096221399022469198) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056431) (lf 909801896485978120) (lf 2056431) (lf 2056431))) (node (node (lf 6509830161) (lf 981891933365026870) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 8855274910680699322396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 122607492284428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 1044936275599491084) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1062930883167944724) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 12886237248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 8855401011470265925660) (lf 14698504331) (lf 14698504331)) (node (lf 8255283307) (lf 122605478903828) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885804043) (lf 3211609) (lf 6174408740) (lf 2885804043)) (node (lf 3288637453) (lf 783705503086870544) (lf 3288637453) (lf 3288637453)) (node (lf 64327672078421) (lf 113261375242286) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 1004413778987139114) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 107212047581200) (lf 7969822195638356869162) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7896071233846752313360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376788) (lf 119859653066816) (lf 14564376788) (lf 14564376788)) (node (lf 8255332443) (lf 122609640112210) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129505521677) (lf 1080971123422527516) (lf 9003056040948131495986) (lf 51129505521677)) (node (lf 16913006748) (lf 102262634922008) (lf 16913006748) (lf 16913006748)) (node (lf 1876131) (lf 9298239993616737894484) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 1062930883167813644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 1062930883168043028) (lf 4630585349)) (node (lf 26940786663461) (lf 15033720928) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 9297942731852075089960) (lf 16040714439) (lf 16040714439)) (node (lf 7584194667) (lf 81370236551188) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301739535) (lf 3162467) (lf 1098979471933243428) (lf 5301739535)) (node (lf 1071961176664260774) (lf 6862891436130552741904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 8855401021365870575662) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 129755190755376) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 954852740864573456) (lf 1098976173398310960) (lf 954848892909928580)) (node (lf 3825655849) (lf 8043735258429244735504) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967331803290) (lf 117661569302606) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020102025499227619420) (lf 1062924286097981448) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221199) (lf 1080971124227833896) (lf 9003074065242245660740) (lf 221199)) (node (lf 17248559289) (lf 981901273039798296) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 122608834625599) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 828753594659684364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 9002902902068126203924) (lf 4764917767)) (node (lf 31339370061833) (lf 1008919577168183374) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618214931) (lf 123156577386536) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211047) (lf 122608834625572) (lf 7584211047) (lf 7584211047))) (node (node (lf 26939175854093) (lf 3482023) (lf 1044953867785797668) (lf 26939175854093)) (node (lf 7583834161) (lf 8043537100045640073232) (lf 7583834161) (lf 7583834161)) (node (lf 119311441748167) (lf 113261912113206) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 1099000916973879352) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945346069) (lf 100066497314840) (lf 1062957271447273520) (lf 48929945346069)) (node (lf 66524816023577) (lf 9298239956233342550032) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441811996) (lf 138552827412566) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1007711) (lf 1098953083654012936) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 1008913530592428078) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 8855193845887406506012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 81370235961356) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 108856349163532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 1098969576328445988) (lf 22541666230281)) (node (lf 3959808043) (lf 117658683899990) (lf 3959808043) (lf 3959808043)) (node (lf 8043744303020015894674) (lf 1080956277599633448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 1004410480183771174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3416479) (lf 8560118003799113007142) (lf 5570207763)) (node (lf 3825623061) (lf 100065222246416) (lf 3825623061) (lf 3825623061)) (node (lf 53332287348821) (lf 123157785346106) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122665) (lf 1004421477447696454) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107127827) (lf 138549404860440) (lf 1062964968028782640) (lf 6107127827)) (node (lf 12550758555) (lf 837765192095219736) (lf 12550758555) (lf 12550758555)) (node (lf 12987084341976450695200) (lf 8265105228598277226574) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 1044909887320358920) (lf 2023647) (lf 2023647))) (node (node (lf 15100813469) (lf 1080971125167358006) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 8855301932278463594524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500754985) (lf 122608700391436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473695) (lf 1062958370958917644) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 7969759133148945661972) (lf 1335431)) (node (lf 127005338443943) (lf 981890282822516800) (lf 127005338443943) (lf 127005338443943)) (node (lf 1941707) (lf 8855446047466539712540) (lf 1941707) (lf 1941707)) (node (lf 7181262891) (lf 122605479002132) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3490139) (lf 828760191729549348) (lf 11476787339)) (node (lf 1351139265060618276) (lf 9663873040) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 64327403610133) (lf 123156980039726) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896979) (lf 122607492284464) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190542357) (lf 878294295977984016) (lf 8707836073776157229098) (lf 46731190542357)) (node (lf 135802102669491) (lf 864770301345923088) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 138551351017536) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 122610042765400) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 783718705078321192) (lf 9002983986652628320312) (lf 10478164982626875818004)) (node (lf 516143) (lf 105561169854488) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 8855446079352376918102) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 3221520396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 7305712375291212873748) (lf 2483200005)) (node (lf 31339370061863) (lf 16107044931) (lf 31339370061863) (lf 31339370061863)) (node (lf 1843407) (lf 102265856147496) (lf 1843407) (lf 1843407)) (node (lf 8389501029) (lf 1062972117538930708) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956875) (lf 3309923) (lf 1044942872669356068) (lf 9731956875)) (node (lf 3288719401) (lf 7822122127965194256400) (lf 3288719401) (lf 3288719401)) (node (lf 1098997070630109380) (lf 981880384332185646) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867093) (lf 1004410480989077554) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 981891930814890000) (lf 945857082320945200) (lf 1677910023)) (node (lf 35737953558553) (lf 9298113855443775946768) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 13825409102) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 747672307484622856) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614215221262) (lf 1135014319756378152) (lf 972892974407680082) (lf 86441664369572614215221262)) (node (lf 565315) (lf 119854821228568) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 122604673597448) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 93461709930508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 972858889547218964) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 963886881576763476) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 102158438002440724053245970) (lf 8855364989270316662824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 122610042732580) (lf 7449731119) (lf 7449731119))) (node (node (lf 26940249612297) (lf 3277173) (lf 129749620588580) (lf 26940249612297)) (node (lf 91882494649641645491159056) (lf 9297915697060171284496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 12214796342) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1004413780731969604) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 1335320) (lf 972886377069330480) (lf 48929945329673)) (node (lf 12886417590) (lf 10469212184) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 138553095848026) (lf 778327) (lf 778327)) (node (lf 909375) (lf 8560036922513145774088) (lf 909375) (lf 909375))) (node (node (lf 2214830105) (lf 837769597188259894) (lf 2214830105) (lf 2214830105)) (node (lf 15369543813) (lf 7822203199355556839452) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 122606686879756) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 6174408716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454791) (lf 3162451) (lf 891806189405683748) (lf 92918464454791)) (node (lf 129204361715851) (lf 119859854639194) (lf 129204361715851) (lf 129204361715851)) (node (lf 1744981) (lf 8043600166933097791534) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 1004421475300212774) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5570453523) (lf 3539325) (lf 828755793683021866) (lf 5570453523)) (node (lf 7852154901) (lf 8855256889685120040976) (lf 7852154901) (lf 7852154901)) (node (lf 53332287348761) (lf 927843785873408058) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024345) (lf 1062972120894373958) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 1062968266563715120) (lf 10537361555)) (node (lf 138001260109979) (lf 954858784151683096) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564909216) (lf 8855446074954330406990) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1827007) (lf 8560117987306438590472) (lf 1827007) (lf 1827007))) (node (node (lf 1335331) (lf 12483584058) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 119857237147676) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 122609103093772) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 1062977062656868364) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3424553) (lf 801722100888141844) (lf 90119)) (node (lf 1400995) (lf 1008908582051905594) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 8265069172313467502620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131957033582820) (lf 6376095756) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 92368171745412) (lf 3342675) (lf 97859890708516) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 123158389522528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 8264979110216524578862) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 93464864096298) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3473791) (lf 93464662769706) (lf 14161191059)) (node (lf 1387139474911428628) (lf 8043618164838932889616) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 66526963769369) (lf 981886981401952314) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 111057050501194) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 13087506460) (lf 1062977062656868400) (lf 14698111123)) (node (lf 16980074653) (lf 95665565057048) (lf 16980074653) (lf 16980074653)) (node (lf 843811) (lf 8265123246295321624660) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 8707908112678497615880) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3506485) (lf 882786895388868628) (lf 1335443)) (node (lf 127005875364007) (lf 13825761358) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 95668786282536) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 1004411578487455764) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3375457) (lf 1044932977064558628) (lf 15944059559947)) (node (lf 91277957943850287122169870) (lf 1008885487810838544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400518164) (lf 8265069182209072152622) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 122609103093808) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 837759150552727568) (lf 828760191729549360) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 123154966773776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 954868682172563520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 129757338239068) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813397) (lf 13087604776) (lf 945863680062013508) (lf 10805813397)) (node (lf 1581121) (lf 15033171992) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 9298239996915272777818) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 115454224138252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 828743701471100948) (lf 13221666949)) (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974497) (lf 105564391079976) (lf 1974497) (lf 1974497)) (node (lf 139104396091621) (lf 12818186276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3342697) (lf 1062958370958917668) (lf 13892706443)) (node (lf 35737416622097) (lf 9297861653864642740240) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 9298239972726016966702) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 1062972119552196658) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 107212048367632) (lf 1098979471933243440) (lf 12282159251)) (node (lf 4362543129) (lf 8855419019271705673744) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 131955623329876) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549869) (lf 882780298319003656) (lf 16980549869) (lf 16980549869))) (node (node (lf 1826977) (lf 927848737299611694) (lf 9003056061838852423768) (lf 1826977)) (node (lf 1630403) (lf 131949449314328) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1004410478170505224) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 972870983906312204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 765703198936973348) (lf 13355901063)) (node (lf 101166412513416) (lf 116556286296099) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 9298113868637915480104) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943823) (lf 134155384815652) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035244966473436856328) (lf 3449251) (lf 801731996492890150) (lf 10035244966473436856328)) (node (lf 133603213631667) (lf 7822203192758487072784) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 8855401025763917086774) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 122608700588100) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252196339615170568) (lf 117660831105048) (lf 111056849027120) (lf 84628054252196339615170568)) (node (lf 11584834533905444192282) (lf 1134992876326060056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 138554572243056) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 801715503818473480) (lf 2105567) (lf 2105567))) (node (node (lf 4362346521) (lf 927841589735833654) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 100066027552796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 6375735308) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 1062947375842476044) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 972858889278357524) (lf 1106053)) (node (lf 827429) (lf 107214866939962) (lf 827429) (lf 827429)) (node (lf 15772278987) (lf 8855392004271011168284) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582760) (lf 129749620613132) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1812045835) (lf 3424599) (lf 111055640854564) (lf 1812045835)) (node (lf 2885984269) (lf 138551552344184) (lf 2885984269) (lf 2885984269)) (node (lf 46734814781461) (lf 8265006131814288850990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 1004410480452206634) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 92369916026920) (lf 801734198334734378) (lf 14161240211)) (node (lf 1499191) (lf 9297996761853464100880) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 113262583201856) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615723) (lf 1099000918181838922) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 9002893911361545863218) (lf 8043618171440365453450)) (node (lf 138551351525532) (lf 1080963973643681816) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925349) (lf 1008922872817385556) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 882786895388639244) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3506487) (lf 972858889278455828) (lf 872488965)) (node (lf 8486322021408760414342) (lf 14362894422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 8264925063722461151272) (lf 13893198023) (lf 13893198023)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 101161244229668) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 6198808649475800924176) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 954858786567913518) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315699) (lf 14966030384) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 10939924496) (lf 97862709297200) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 8043708236831480463376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1008911877701107776) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 74770012012552) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 1008898686447255592) (lf 1098986069003305028) (lf 270351)) (node (lf 11806492703664705503264) (lf 981897974504865816) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852597349) (lf 122606687084582) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 129749620129804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 7969876226739257507860) (lf 1543577607)) (node (lf 31338833158153) (lf 963883580894396494) (lf 31338833158153) (lf 31338833158153)) (node (lf 131956429406352) (lf 116559507521576) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135039063399416036) (lf 105015708942372) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 1062964968028782628) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 92368640737296) (lf 3288670225) (lf 3288670225)) (node (lf 103366625961301253300994070) (lf 7822284278442500816950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908754148) (lf 909828286174543928) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429905047) (lf 92369915805720) (lf 972885277557686320) (lf 14429905047)) (node (lf 8120639513) (lf 1008885489422041104) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 123159664394326) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056863) (lf 74772964999176) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 963877534318641198) (lf 1826971) (lf 1826971)) (node (lf 1459221260487139394) (lf 92369446043676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 1004421473286946824) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 97859890708492) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 972868784883023908) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 981902379597906006) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 9298140890235679752232) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 860288695038050342) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3219847) (lf 1044926379994775590) (lf 1204243)) (node (lf 1089971177395601554) (lf 783705508053106704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 1080963974181027894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 909835982755938374) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 131954482479128) (lf 972892974139195440) (lf 3959660571)) (node (lf 12550824107) (lf 1080956277062172696) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450695256) (lf 8855392031758801862734) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 945830694041813000) (lf 2056415) (lf 2056415))) (node (node (lf 6510092321) (lf 1008906383028650038) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 105563585773596) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 105015708942348) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1062950674377408524) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1098959680723779604) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 12885450816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 8265123215508996046876) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 747678908379611156) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3277145) (lf 127550328537124) (lf 2885902347)) (node (lf 7315267621) (lf 819734300642705424) (lf 7315267621) (lf 7315267621)) (node (lf 51133264076821) (lf 116559910174766) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 1004418177033715754) (lf 1990771) (lf 1990771))) (node (node (lf 1677893651) (lf 734172510832263184) (lf 8707691958588081111082) (lf 1677893651)) (node (lf 93696104730989123407757334) (lf 8043645186436697161744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034163414) (lf 123158187999296) (lf 15034163414) (lf 15034163414)) (node (lf 8255332411) (lf 1062964968028889170) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 107212853674012) (lf 882806688208945208) (lf 51129237020685)) (node (lf 532543) (lf 12885426200) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1135023662652391508) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 1098959680723648524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1098959680723877908) (lf 1409392645)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165199) (lf 100066832859176) (lf 13893165199) (lf 13893165199)) (node (lf 8389501035) (lf 122605479362580) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301723147) (lf 3195235) (lf 909834881834975268) (lf 5301723147)) (node (lf 1071961176664260750) (lf 7084252365015470014480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 963865985822670894) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867123) (lf 129749620613168) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 116558702747780) (lf 954870333050617872) (lf 882806686598234160) (lf 116558702747780)) (node (lf 3825655833) (lf 8265096187314162008080) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 119860592590926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553884) (lf 666607514057605128) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778267) (lf 92369916461096) (lf 9002956972751445442630) (lf 778267)) (node (lf 17248559265) (lf 116556286296088) (lf 17248559265) (lf 17248559265)) (node (lf 7315693637) (lf 122610042732607) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1044926379994693644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 7969939277134040809492) (lf 4765048839)) (node (lf 57728186064937) (lf 1008919579315667022) (lf 57728186064937) (lf 57728186064937)) (node (lf 63228026183699) (lf 131952670539816) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211023) (lf 111057050353700) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854089) (lf 3506545) (lf 1062968266563715108) (lf 26939175854089)) (node (lf 7583703057) (lf 8264898028930557345808) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415315) (lf 116560447045686) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908639444) (lf 891820484734795844) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 18143619751945) (lf 107214597963800) (lf 1098986069003108400) (lf 18143619751945)) (node (lf 66524279021593) (lf 1134986279257047056) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 123159932829786) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 747672308155727880) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 1080971124630487086) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 6715398554930970476572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 122605478772748) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 111055640854540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 93461709930532) (lf 9740061023700435124228)) (node (lf 7181033515) (lf 117660831383638) (lf 7181033515) (lf 7181033515)) (node (lf 8929188018558074372242) (lf 9298239969427482083368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 1004411579695415334) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570224147) (lf 3441021) (lf 8560262118987189125158) (lf 5570224147)) (node (lf 7852204083) (lf 7822239221555506102288) (lf 7852204083) (lf 7852204083)) (node (lf 66526426882133) (lf 131953878499386) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 108858027245638) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644171) (lf 756694358065217564) (lf 1098993765584617520) (lf 3959644171)) (node (lf 16845856939) (lf 864786790262095896) (lf 16845856939) (lf 16845856939)) (node (lf 12987084341976450662432) (lf 963883578008715342) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 1062924286098276360) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 100066497855542) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 113260167282716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 108858027065356) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 1062968266563715084) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 8707628896098669903892) (lf 1597575)) (node (lf 100616656707719) (lf 1008911880586788928) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463941) (lf 9298167905236374257692) (lf 15906463941) (lf 15906463941)) (node (lf 16040960235) (lf 1004400583371014164) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3178845) (lf 882803388063301668) (lf 13624270987)) (node (lf 1351139264657915916) (lf 927820693310210064) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 64327672045637) (lf 131953073193006) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 105015708942384) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677893637) (lf 783715955024183312) (lf 9002983978956046925866) (lf 1677893637)) (node (lf 101717107859607) (lf 113259361976336) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 8043708263219759530048) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 1062972122102333528) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164982626875817996) (lf 878297596123529256) (lf 1098979471933538360) (lf 10478164982626875817996)) (node (lf 1581247) (lf 13825064984) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1080981566367072342) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 101158828146700) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7969795161945964691476) (lf 4630683653)) (node (lf 26940786663433) (lf 16107724912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1974479) (lf 7822257249148155150376) (lf 1974479) (lf 1974479)) (node (lf 13429788193594314408036) (lf 1099000914557960212) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3342691) (lf 1062957271447273508) (lf 9731956871)) (node (lf 4362477615) (lf 8043483056850111528976) (lf 4362477615) (lf 4362477615)) (node (lf 972894631594852500) (lf 8855446057362144362542) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389599349) (lf 1004411580500721714) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 972878680487821360) (lf 3691192343)) (node (lf 66524816023607) (lf 8265105194513416765456) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 138552290541646) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599021) (lf 765686706262540296) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319067) (lf 819750800632234030) (lf 9002984000946279481426) (lf 1319067)) (node (lf 581699) (lf 1135026961187029016) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1004393985495842824) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 801734195516096524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 9002983966861419020308) (lf 13355786375)) (node (lf 101716168335497) (lf 981901273039798307) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 8043735271623384268840) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 14966030372) (lf 16175194347) (lf 16175194347))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 134148203970596) (lf 82208726765350394861289480)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 138550679928886) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 945863680263340100) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846101) (lf 1597464) (lf 108857825738800) (lf 48932092846101)) (node (lf 12416630952) (lf 981870486713761816) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 131956428636256) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8707610875103090622472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 878304194132918326) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 8264925057125391384604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 105014769303564) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 127550328537100) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92918464454789) (lf 3195219) (lf 972870983906312228) (lf 92918464454789)) (node (lf 837765199679471754) (lf 1135026963804553306) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133264076883) (lf 8264961095818015064110) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 122606687322150) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 882798990016774186) (lf 82814444134824463330082835)) (node (lf 3825508373) (lf 819734305072136208) (lf 3825508373) (lf 3825508373)) (node (lf 66526426882073) (lf 8855392020763685584954) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 1099000917913403462) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 1098997064119550000) (lf 10537361547)) (node (lf 138001260044443) (lf 963865983540641816) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 1008919574282502222) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 8560172030501967134728) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 13087752250) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 123155772080156) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 115455096930316) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 1099005860212703244) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d42be521380be484a904c209241148961cc9224a33b0efc8ce522d8ac648b28fec3a523f947c62e291f0856b0e9415a42bb874a0aea21dc567087509fe103827e8507081c1414281840e0a02297c5630a5d10661e4841899a70824669432987460ca2196c3a306590cbe1d1832e88e70f2c239438187420e02117c205045d08ae102822a846308141184285840e0a12175c20905d50bbe10482ee88f70f2c23d4475879611d2114c20504510fe61e383f889e3159427844ef8aca13ba276c56509d90c9e1d1832686570e8c19542ed84120bb2178c20905e10a1e103828687f70f1c1fd43f7878e0fda1f9c3c707e50fd61e383f488f30f2c23c44e98aca13a2275c56509d514de2b185368a67158c29945318ac614c229ac5630a694abe1e392aea5030f2c9405273840e49ca903c565240d487e104921ea4230e8c90851fb840a47ea966c5c30d9d4b2e0b292c991561f7647387dc81bf077c05680df036a066215bc229045e179415b52c780ea3dda962c1d90efd4b0e15980c901820202960c03f07a94afe2e18609257b1664367480791ce201a448c8b1112120b6473882ca57701840ed52b98cca1a5295bc0751ed14ad632086470b514ace0c58136a5631dfc15881daa55f01a42f583faa55b0324062802a87ab0ef41ea52ab8ab21e542b952a9859e0b4458d43418682120c24e849920990d061a08491091a413a1a0d057094a469219dc34106762db419e8c3686770d4419d4341972e33341a08c4688ef0f2c23b48998922469a446c78d0aba149c22988991136240447a88a7111a49540d684d0a54f170430652a58f1a14042a3929b2547078c459819d0fdf21343f7452782f21c6422985268aef15642bb43df808a0f7a950c5e10c194a7e330865f0b514a7645588e591ce239294dc55903c6151c2b95299a0a646b424291a8a52f41848d7848f23814a563b1876b0e9111de358811108ed4a4e4dc897300ea251a948cc59251f2eac03a8b2aa51b1e5c910927f0b514a2e1e4862f0b514a265e18c7300ea2d3a943c10708f14a162b285610a254a0e02e822ea503158c2b28472a4ff17a42f2877ea4fb0f2c0838476a4431e5c910527b879611da19dcb8d06762e5a93cc8c50f7f22943df5277865a052c04351f5878e177c1fb480fa3ea203a93ac0b3055149ce31780a3050949c63c186bf0e690ae61d282b8a4df16c42ff526d856a49ae33686690b51142e264850a87a30ef41e8526989fe13f46b043b98f420ee2933c5b107a949962188418a4c73d7c7bb82411f0d498601d83d6a4bf1b4435284be87af16dc1eb4857914a215a92ec5c70e8e1b3a3ebc83f0fad496e2cb85990e5949662c785910e59477e2f591dea4af04940ce52558a0215ca929c659073a0b2c05982a6a4a323cc47a88cea49f196431d8682a49b1e241d6524b8ab21e442ba52498b8242fa923c3c70ace15941fd51b5a48e16f42dc91b4a48f42fc2da90c0a48b044423d431587360c523dec7bd10a1489e1cb9226a48700d41e95241878e018c06683faa47f00ac8f282e9065548f62b291e7005605f40ed523b908248e6480880e833715642ba819b246f22a491ac8f50fcd48ce38e871b0b5148c63138670845b081411651df840a477a917c39f077148b639184690a6548ae2ac81ef244e15d4914c849115f22c4457522783de0ec2912c71902f20daa911c3a10e52488632f877e8afb15842be521f8d620444177521d8182486e0fb80eca4331a84369519d8bb2015c1f5519b814216742cd8597050e061401547bd91de1ef28c6c7210efd44563cb8748a08b466c8ce85950b2242b418282fb1fd641148c6828f020a0bc41b79114a42f1c7c3a452158f4e213a909c5930b1a0fda907c37503b5232642988df1191466e85685c7241e466a908c6ef029e0caa433c86711da213a907c29b1fd5483600c80110105482e2dd803f094a0f5a904c6af0e560bc2903c6ef029e13b23eac8cb0fa948160a086df02d21c1c901c7e1116223a2900c4b9026147fe0e181c105721dcc19651fd8cca0ae279ac8291202238209bc71f0a6504c609b80130261022e0458297052a3cd2045cf2d05323d4a044c08b001e02228fdc5e104c20c7c032822ea3f304b4081c1030202076a8fbc3a5056d47562b3866f0875200e10491d48f731ee44014863914a218a8fac9011199236e46d885b91da219a3d3c7a710b5220e42e88688f631ec444148c38ba60fa23d5c7ab118547ce2ff85830d8d207e3d8881e90bb1eac42e486f887a14623fec8ef0ff90ace1d282b28f6b1ed443751f1896e47ba3fdc8ed0ff547be1e283dea3db17542ff51eb820e12b409a51e9915a1f2e46a87caa3cf05240a6802aa3cb052c0a3802aa3c71c7c0c18532a3c302cc16380e4a3bf01a4117510b9066240447843af872e0eba669c10505dd1b5e03e807f0055037e05680de8da31b5c2c886d0973b442c5c5cb9d069e0ce45c54b9da216334c19b8b9ca2170d24199834717213ef67e58fbd0536442a7e5c297052a0a247e551dd9f3a42648edc29320ed476686b909305323ea28ebd0e521360a647d851d5820a1a9c17751d386320d728e8c347069225ca8e7c06100ca076a8e6c481092641628e5c3bd09360f42795d1cb1e5600bc0198f8a9e57472c79b80391e55472e0188037007a3cb28e4c1ef0759) (ReplayFast.packedGroup 6 0x4d0c1d853a5808649b401553a38fba21141d853a18bce0fe298fc71f263d4b260f18503023a4b2494d539fa46a067a9cec4bb23dd4bf60f792fca737041409953998b1e167c36948fd850609fc31788fc899f13f40a08577099e4e5e44788aa9137226c4545395875e067c3f68848a72702d40715391816a49329c7c88b114e15da9c6c17d02fe1b5a9c5c17d02fe00aa9c4c18503b51fc63e587f0a70f1d5c341537b8aee4b26964816a8f9f1964059887b10e61f3c40c88cd26f54e1632c80b3114e22b491c87cb11a64dee929937b01c54e0e373877ea7031974215537f8d561dfa9bec65d054d4dee1498682a6f321249bbc8af0aed4dd63da87f2a6e7017c04153718c5a0a1a9b7c0b30cb249329b6c0b3058e038a9b5c54926d31e1c2ba536782de1c4c1b653658c4a0a029b1c5cb23dd4d8646e8842a6bf09d41b65311816206d4988535d8e3e4d6e0c1931ea6b34bac34146e38c66108a055c13f07320b5c0f687910ab2195c05a924d0d0602ac05488d7119a1f3443c81bd116e039421681730dca1b8c037800d10ca0faa9abc577259205a29aac7610eca14d4299927308d64ab48fb5353825606a2969c79125a6492a9a8c0ad26914d3e15982b90cd20a129a6c7dd0f914c9e2b29326a69747a42bb534985ae02cc13a80e324a64d1e91c87c4a68b0eb49a1d2e902d14d0605d842ca6071524981533f8e5614da981c1e305ae02b49259303115a06d43e580e2a67b08645ce52f98cae4be299dc2c701664ce61d7930b01c54cd632c82c926694cde90f8380a66b4c3c999c8d90d0523f60c685348fdf1fbc47e533182f21c641b6532f9f8e0a6c88e532da5ae038a995c05d04594ca69698574a64f1bbc3bf53258bc208b2991c14102d14c860c18534a63f103429a531d8e8e1312981c1e326054c6e20880a4a5cf1c4c47f865904ea233491c883325ce0a9a98cc40d262f06343958534a62b04740ce53138ee613ba988c36d04e647da987c1e1261b1e4c1d7530b8f9a2122984c0c123ed4c1e3ca83aea60b19343658748a607492c980d237033d4bfe06092dea5fb1e541d792fba45215d297cc0b508554bde2e1860ca5eb234c34252f382de067a978d2370ae94bbe38f853491b3212c46c52eda46a1f6a975d2e10aed4ba63f08848a5cf06d41b652e5a4da0212971c6570d094b8645788d6a5bf19948fb52dd8cde47da96dc65d0551490e07292430d094b6607392d78f961faa96ac7b110a949469288736a5a71cdc958c8dd11514aa61239096a5330e7c1dc528d916e229a93bc075015a039a93ac1f3245d49b602c805b03b5499e3d987f2a4cb17043045255837a22ea927c1df249b038c34192438f9e236291fc0b501c948ae84585bb213548864698682a40b199415a51ff82221ac417851f3840a4a328f0c3a52561472e1e49264a3930e8c91f490b8b5e47ca15bc205056d223636f888c92130e8c93b4907874a49b20cdc1e30335241627f920492070d0494c49018f1a495247fc785249d23d61cb922a91e70b3495445278ab6149a477c03524cd23b638e922091cf0e7493a48df872e49321ebc3bd07ad23561de9242918707148ff48b1877e230a1d8c39707610a9e1ce82a688170f0420548a583d647822bac5590ae90f961df83e487d70efc1f5431787360c5a10bc201042d0856100821485530e7415444078782101a189c39b06250da61cc836885c7080c171489d872e47221d6c39707590eae1cb83aa87530e5c1d443d3877a0f4a426c03f23950f3e1de83ce88bb0f0c22e43e7877e0f9a1f4c3bf07d10fb61df83ec88b30f0c22c44618786118222dc3c308b514a62ad85288857157c21547e3909a1f8a425c84d109520f6426883c906321344184819909a20623e7c84d0f9d06f645881bc8fdb22c43f64879916221e241fc8b111391f3645887cc8fc322c43f0400d907e00323e1c83f0f851f0641f87c08f6722943d94885914a2212469c8d511a521de46a8876902b235440a488991ce2222412c8e71049223e473888e81ff23d407f48dd91ea23ca44dc8f5113520d647a8834904723d4411480b91ea202a45bc901116d1ede48087b6911724044454873920221ca419c901106520a648088289197232c46e48a39196228a44bc8cb112d05ee46f817a9143237c450486b91be21aa40ec8df1039225647788948fef23b43fb47a591da1e9243ec8ed10f91d7e483875e917f242c3af48bd92061d7a45dc9090ebd22e6482875e916f23fc3af458b9176162a45ac8b90b151fe645b858a8fef22d42c547f5917e162a3f9c8bd0b1506f63fb81bc8fe31fd40de47e38ff206f23e8c7f303791ede3f881bc82f71f8c0bd40ff8fa203fa006c7b700191ece3d9800c8f5f1ebc00647ad8f5a00323d4c7a900191e963d2800c8fcf078c2ac8575115223d43f3816f033a23cc3898735114e240441982fd06d54b46217841886cf0e641b3436b87320daa1b6c39906d913462ae84d0899f157426744d38aba134a216c55f085910161e0840488130f0420444038782100a22fc3c308bd15ce2ac85728adf15642b745718ab215c28e6c49b23994ace2b192b2a55707bc95543df878a0f7a09bc563026d0ee60fc83b8a5070814941528b840e4a2a943c3cb250d49262e29248a49707b492552278f2a489a922c6b12489482e1de920aa59f)) (q (ReplayFast.packedGroup 6 0x189414153bd83de4c1a9d9c4bb0da54e1e0f592530f2648e442083b0a6ab05c42a092568c231c6465e460f8c1e16343085329816a077c988d36b25cb47a407147f18fe2038a96cc1ed0ab203943e287cb0f6e22b40aa8576a58f118c27640d7a5b2066206ac16f0732077c06b819901aa036c961c7d10fba058a06bc7e90fca1f743db80d702c53416682818705d54a4e2e386cea523014410b52898cde4ef2931c1d1065d341690f8d0505d948963168284a44306cc1b64d718e221cda685c2cb0d05341e3f0882e8fcf0bec7bc40ab8fce02ac68d4d058d5e14ca680c043010533b6159827923c921de17292ac877321dc456422582fa4f82055c22501562d4c59d8383161a0ee45554c6d85c248921dcc7130d8a1e141cf812114d22d3c1dc83310c761ccc47b882506160c34170820b15fe0d6456d4a698a8a07a463640ab870602aa4dcc145137102ae11280ab0e5e1b446b28a6906b20b5c31d8d490d8a46148c5842122ae121c8bb921f278e44d2674c2e119f129a616b80891a921b149488f7894cf0414175425d829e13ba055d22f0f020e7c1dc872f0da233a412e8d0505ae341c0558d8f19da1b1419b9146815718ec3b092210a8a14ec5348a671a0233946c5871326b602ac6b84d0797862edc2a2922084bb1d8416b863b04ba341c36281212316461481b841d0a8a14fc0d285351b45341e68092e7195d34161cf83b90e5e1b449df82d71a0a1b148c2854526aa2f0a682cbb71a0e3192674cda91a1a2f1c6c981ed0e2615143628c6d8a0631162b989f7a5621cd2112c225165526e62ae83990dca0b844dbc315100f20c445f42258706359416b822519424b9c67c429d816a02cc654425d972a4b9c5c3422584ba0e0c1cf83b90e5e0a740e5817d02fe06949a78205100e08941af821b04be26da112c20506b2089404489b78056233e1ed8048901711ec261480787960f142c985a50d9e130a14ec39f04ba0ee43d092cf0a1a359431d838305ae15843979353053a0d7c9f082eb100e202c52192ac9017076c0a8801904364d3a14ed353073e09741dc8d650c760e0c16b85610e5e0d64044880b27c20a742ce82050b4616544b889b70c1e193c03a9262853b18ec39789f7255a4f0414e480b93724a4c10592e4853b18ec3c281db063e0acc15c82730ca21a0c46688cf1066202c46e829d0e66082c17d83691889097612e8b2a941b1e1c99448098572086c112835e84bb35949ee8c6d10120e0c63683310f0a0e7c68587130c762834639820b05ae342c5e1928903ca4b940b681cb02fe32f412e8cc0941b0b5c6858331073e0d645e18ced05c204fc5068da3276644cc682818319d134166858cc104ea4d9487d4ce9a6a62a1c54293e319d1283616b8d0b244a20dc41c882d11a64e1c18a48098a760e0c6ad8183245a0b5c31d93e305e24d4c1cf872f10120d7c4fb8d0525ce2e545068c449a0b2e1c6198a0d841601d497249f7900a4f7c10382050b4616544b889b72586193c9634809900a18ec16b81ed0f0a0e7c3978359100e33a44048b9519164e142bb84f309fa34149e284630ed614ca404c2d725ce3282403c5a30b2a27dc506864f05c244ca402c3cb079214c212ed34f042209744048805100e1f3441988d101ca1a0c3289310a5cb4d4c72592e51e814f7e95693dea7c7060c9f0c12903514f7e2b181db23ca0c7c9ea93c38eda0ae2674c563255a076c674876d0cd24f54015828500ca0aca674d1f7057249cc10d853108c60542636d3dd070631b468582d70c764b9c6608ce917854ef606682b899d30e0c9aa93bf19d14d566838c7299d3342c9e18cec997b09d492993bd06d931b691783830f0a07b429d82d719d24f8416b92e7070648bc65e8d0718da30cc4db89b927bd341e1a58cfd84164222674c2d70ec228345078d0703064d6c29a935319fa0ff49aa80b50cae10ac3e78c8a997b18ec1c1922f25ce32f49e18ce9190627e44fb93df83064f7a9e1c33705c24514893842105d60bb490f81290d4e130a65ed22f0ec21d8c1c193bf13b2276c65e8183245a4f54299935323ca11ac9e153e192e225cc5ca8bbd25ce060c5c393dfa6a64d529eed22127ba1e141c18d0b05ae18ec389873711e220cc9ef835918e6082c84a53df9a1633b41709225225e4ecc6d153dd8f0a0e0c68582d70c761c4c8a0873711e248e45e18337069633b463993bf198209d492953db8d4e49729ecc1b901c94f5e3728314a78b118c29884ed082a479a3f3cc0316561f9c9e28d64a7ab10549e9c18b0a694f460218083279f006c09653cd8c761ce29e2cd61087a4f12976d2ed03314f1616b93c51a7a195c9e5c78503be18ec9e4c0ad24994f1e67c82e119b94f1605a8d3c90f71f8c43d534da69a058a9e1c2f106554f0638987111a0d4efe1ac922f0ec61d949db47ef8fde067a9dec83510214b4e3ee87d0a44318ec16b878724964b4c456875324414eee3f787348fcf300c3c3856903c615249b587e7115223749dc8b53161a18ec39b871116924c6422753b983c64dac45492350a924c0c05681a302362f1a9dac219056a0acc3b993b4a6eb10b421585d326ea10229dbc21905724ed60e8832ca7670bb4175810d24594ec62319206a75f17ac03483f8a5bb033496e53ad8f8621629d5c5ff27531eac42853a780da08442f7826ea687) (q (ReplayFast.packedGroup 6 0x5436051862f08312ece35382f0909b215442640b98ac2159c5d940b7816e02e43d2550391961b1aa7fc8e50e0d2ece5d884fb176553ee9b087329d630dbc1c64e618aca158ca824bbb977639825e2c36f07152efe02384b702652eee14a8eb096bf2d7c5e28bbb0a922efa5e2c53d0a862f129bec0bb26f953de325844e912b2254428540581ea1a649334de39bc60ec297ac79124964b86970868498db1c6445e8c6c9bf31e4c1d54de3a5ea211a6dcc1ef0f2a1c4429d88df26c21cd237ec5610aca141ca0241d58aca159c3198e0d0b625404702950d2a22540ca8a94f70dfe1bf46f894fb07aa213c3fd8de303aa36e4a7f8df9255e3774a67830f06bd53fe42c87c129fd07560ea877500860d7c9ed832f1bd301740434de39bb621443d58e0d0dfe37c42e386332a2e097c6f48ddd051217546f185fd0c4a1d1ca87551790b21f0470686fd0aca159c6dc826b255e37e4a7fd4ff292953dea808e052a1a5454a818e0d0b6253daa8ac47d0902542c7005503aa063832a88d5011c0a383470884990dee5442a89c10708f554462d8950329ef53dc462885729f60f52a86cdd72a1a38441828ddaaa1f19cc327550d9bae49743538ded05f2376aa85c5650ac6541aa84c6a52501541e0838474aa0b0f2c92255039bb609346f455018ac2159428b54ff90a21eac42c87c1109e1e9c2e994d300a617f403b865705ae07949c854fd9bf24abc6ee54fb8082376aa7cc05f07e953de2d885650ace51546fc92af23da3772a7ac7870e7153ce3cc92cea9e3304c29d8c0aa9df08141344b678ab2151435e890116c34a743814b5f96be2d9c5b054ed895e0f7a8c6c797231953ae2d8844f0ce653a61e794e7a75217f2a72d3f5095649eaa41d4852905538e02b8214936f1b844db4f39906a0daa79bcf3905f60bf479b4f399e720c147a154e18b12117aa6fc36f24e553761b7831905d5536e38f852ea9b30a0c2cb822ca9af096484d408f811e1e92a6ac36f05e1534e2e9805307d1534618c822ea99f175494847f58f721fd2a66c5d30bfd1ea63fe87a8a9970c641774f338dde500a40ec03900663cca3ffc81d0ffd4b5696a83d4a83f0104a0f54c98f1e0eb4a63d4bb0e05531635286d2a72b07849ca54c381fa1a7c22f54c1a90222eaa5fc5c70da952f63c78703076252ee42588eaa9731e3c1d854b78b3e1b32a5ac7b910b152ce96a845ca963024c28e84089cdf39bca485307857e4c1aa57c2c105a63242a56c5d30bf952ae02e8d009107220c2034e6f9cde5284a558e85051e3792a55ce6f29420a541448ddea9531a9493d54a7897604caa52cccd0686346aa51c03507aa1ef403b54a187420e8c1d29477850251dc13f549f905a1f42a4ec14127f2526e9018164a9330b2c685880f11cd525e118805d04e152461d1839f173a5242a4ac05300f1524e2cf86cea9230d74727548f801e006c099548d87420e8c1d2948b85da0bac2cc801b0461522616b924ca90f18742035377a6ee20ba430c7b110c1521627f8507167d520e5a18aab09fa2d3aa40c55f017606f2a3fc85d0f5151f654b833f153551ee37b8baaa8f317ac0348230a8ef165c00c8230a8eb174c1f2547389aa51c602f83f8a8df026c30e8408a8db504c09f81dd28d720bca34c7e102c947c602391f0a8cf206445f5465963a0b04649546387420e949b254618d4e0bb2a2fc02102655176023939ca8b71d1c36854598b861b4aa2bc5d300a60faaa2ac5d324dd514e26a927ca8a31a7c07e845ca89f041c099544d8b9612d41ef539d8b964e72737c3a3073e0d745ce8e6ea89712eca24c04723dd511e2e583dea88b17141ef54438d4a4a1a685c6591a15509627f9424a8830e6438988b6a87f20a4420446f8b320fdc237543d840e081415a446f88de13c29bfc6af26fd50ee37082e106720c4a39bc7130e6d50e636486cb24d550de2be876309dd4e0605d9380a86b1d8c3b9869493ef14ec388878703c627dc9b55433831a1cac2994c458f0e3112a18c0bd017e00aa985d30b076150be376832ea85b1e1c29d8574a72707b49c9542b87064d3aa14c27526cd509e2a4819ea84b050436f84d0a84720b441b48bd906a22f27c3d1871f0e092c8705421849e425aa0fc5bf07a950769588738a837506ca0e90b10496450aa0ec25904a64222a0dcf691efa09347a254198a8615046c8541789e6141c27d84e917454c060f181710a7a4c042b953f786864fdaa0ac16d0a69504e1a1813f28231b8418b540fa81e0a6c14c9096a81f3f7c14b8faca81b50347e882971f3d503614d82992111502e7f78295216550268709187052a3ff2a03cba7280b49a46a753efa7de2eaa971c5f925c547668ec940505360a5c7ed5405a2fa0a547fb5403829e13c29abc1e926ad2d9e29d8b66a8031c4450653ff83d205a29fed3fb1aa6141c5d153fb89f613f45d553f98dbe1c0a9fbc13f27d54fd6087810b03b54fce0228086a1bb0a6486e53f18a0635229f7c50117414fb60088019010d4fae3c681e90a0e4d5a9f4c1e70f120d1c1d653e7874206040ed53e58306104c29a53e3a6a6089401553e18f2218ec388853b0e6d4f7e10c82baa7bb0a3c723531b82fe031c98d53d7828a4f5a998c27526614f1e0d38102a78b0db49e283aea60f09d438c8179260e0db49e2c83510854eae9d583d2a783) (ReplayFast.packedGroup 6 0x2e60e381cf01ee02e471b8e2b035215b471f8e371aee1d9c71f8e371c46127c2b184510986350a3b3c5650ac61d9a6bbc5650ac614743b3ce2f079649143b38e1e981715942b385d50ba638649578e268ecf0bec70a456d9c7e2eec2b087671c661bdc2b6876f980614f46b044cd899a366a3b3c5af0ece38bc34c84891816389c2e9876e981715942b383f30b9e1dbe00584210c2e38f23b3c5650ac612a49404455802647ba05cc0f708aa02e4605876710f6545c52f85631e2214746ad476788aa03dc05c8c0b2a2e2eec43d87670ede16bc37b8f110d3211f45dd8d8b1b2e17546bb4d8b8ba635de005861708423c7a3b7c5610ac63c8478c851d1aae15942b184fb1a991d9e2b085650ac61d9c7908f1908fe363a3b3cbbb0ede1d9c2b186f71e22122428e84210e92547c78f4c0b97763c3c6bb86f7181535de52f8c0b90f63c1252fc5610aca35849fd8d5290f712dc94248278aca159c2ea85d31cf24abc77847f390f610aa0cac03b032a036405747b580220a123d7c0b503da4d2c07240b9aa0202e2371d469104d002e28e83c1296221b43da87b10fe6002c22f46978aca159c2ea85d31cea4abc76c442987823a2c07e87ae8173115407b8bbb0dc63b747768ee30dee10a473a80b91dc615b62b085650ac6366c6d184cd89fa2ef205cc5d504021bdc2d783c10a3a3b8460580b90d2e1fe43d585ff0476394a214ceed1dc61bdc6d985650ace4abc76c85610aca155c2b185671a7a35846ad8d530852109c2b6856b0a46148426684cb24a91b8e07b8455177615842b385b11b16297c37186f90dee3b4c6e985d51cb2373c12380511aed39660218e5d05f63b0c7308105097a04ca6e9cbbb1b2e39f474c8db19b9e36c412c8eaa9b63014c2e985b10ac2159c6bbd4eb01a2528a371c03b0b62362c1ea88510f5635dc3714d978aca159c73e92af1de9297e5dd8a5f0baa174c6094a5f97763c8401d85b11b160f54427885b1e1e297c42887ab10b21f043d383bd0aca158c37186ff1daa365c60585991b620f2c9228ec904061fdc72c8e831cce1bf474c8dd31d37094ca4a4e9980863a5e12f8de89cb315842b1919d2a5a13ec1ff8d569b6315942b383f31dfd365e79085610aca158c25e8f191b1f14746c384fb1b09362e24f84931e4135de01d85b10ac2158c2c185d50ba6304c6bb849f097a0f546c58d8f10aa14eca814d778aca158c2b383cb248a35dc9578ebf05f639526bbce6d05f63902609c5650ace3a0c9578efe8dc700ec2d883bd0aca158c3718f0f1e42124c1ea884f10b6297c60983cb248a3b2410187f71ab602e62b085650ace0ffc6bf8d7709fa02e2609c563097a3c6428e8d8a981715942b1951294bf15942b185890d2e52c4a898f188dc700ec2d885610ac6127c1ea885511961b8c25e8d8b1b1e14ec29e86c71b2e304434b869b0d320e1c7478ec08dc7127c2d885650ac60f2c922810708f61a5c2cf85910d8e1cbc3988a5f05f61b8c7634a5f8b623994371d50f0bf5180602385c923dd115672f82951d5d0f8e2b285670baa174c73f92af1df103de5dd86012a12302c72c80f71e2a3b9c1f1848118250f8e3008bbb1816396437180f71dce00ec2d895091e2a024c1ea884f10b621f41f18409298618747628ea31d310f8e1f195091e2a0f0422a85651a81115622a87a514be3be42648c13a50a3c7252fc04b0aca159c1fa43e383fe397a07bc0f707c6121c23f92851dc50f8ea8485610aca3b8424985111e2103de371950901ee14741f1461b8c4a193a07bd50901ee0f8e72d82951d5103de21186e301ee158c2b28d8514be159c6b585c701260f043a38e530daa00e42cc86a71d7a3a2c07e8887001a012c1f192471db103de2b385631ad615846c384230b8e18cc37180930d6a155c2d8803b07aa213c42c885510b621f43e188a329623a2c2c4861b08be03dc07d8c130aa602bc3978787016a07b439986d511f61a9c6d881bc982715842b18d87084606442a4874718251b8e371945b1e1939662e594489c3b1f0c0574c0baa12071c0e785631c6e38ac0d48e2f0a3a396470e8c0a9cb338ac71b95091c5e14742b085631d2e361c2a48d8d0e8e396471e4e97aa1238bc70ec47f250a38ca300c6011c2a0a5470e4e8b8a3a530a72cc29b1c2918065dd847d097612cc3008e8b1cb20a3c72f4e59977611f425d84b30c023a2c74b828f1cb13a5e74b828f1ca53a5e30e85b100760f54427885b2962396c1448ea89d2b1a9c747c10505e13a2e7478e951d2e3a642d8803b0a3a0f54427885b10fa530c7538e8b27b63a6a300c4bb0c02108a753c61729620a6c72d4601896612ec23e8bbb0c02394c72f8e5b1cb216c401d83d50a3a213c43e94c31c9a3a8e3538e0d820a5352300c4b9096612ec23e8bbb00720a542d986250b8e15842b285630e8e193c3398ea31d523a9c7558eaf07aa14744288d571a9a1eac10584fb0c012eee5dd8e0caa67239445c553190aa0f42a97c19717f554b602b85d907d154ae28e87311ab954a628e8bfc8f5f1ec43d75527a53a1c1aa92c88f0fa124161ab8904aa47219c1eb552180be491aa8fc7311b194a0623a9281002616448f7551d895e5422a8dc5cb096a5122a8cc5650ace53e2a8bc4b12a15545625483de9b231cbc3674c138ac2158c6098d8d0a7a3642a88c5630ace)))) (q (q (ReplayFast.packedGroup 6 0x1bf40778e99009a231442b83e300820f5428184f91a9d0f8e6de8e5b090223ba026c5b1009a51542fd85d10cf6370472542b78902124c78a41558bde01ec6eb950101720564401831901df381452f86ff1be101ee03d95010f4a056407795011cba0bfc0aa8ed280f70adc04a807b009e16c401f83d510a21eac42a889710b21f5c1f085610eea161c34e8e6107c6505c5d343e3a8aa142c1f1458781e60be42c381268d3b3a7472682951bd919f6352847a856f0564077805d012a01eca80804f0b6200fc1ea88510f5615942b182b70d4a11ec009851f0dfa021c11994548aaf0174041451f8ece3aaa15bc09500f6540402785b1007e0f5442887ab109e21f43d386b5009a155c15b8db71e2203d43f9851f07ca116c22e86570e2a1a7472e8eab0cfa093445c85ff05fe239438147f3809a17f472e824d1d55147e0a09501056e3c4407a8db7012a01ec02785b1007e0f544278115077e15842ab85630ace3c7425f8d451456350c69981e90a3a147c32b80b70fe51d9e72e82951c090ade03d9501022a12fc2b08565104d03be04a807b2a0204542b0856501de1d9c15b84bf104f350427e8d448ecf15942b183cb248a1d9c3d2cec305f239723b3c5630aca0f2c922815d1b860be46de42b780f654046d8804e81df540404a807b0b6200fc1ea88590fae15842b18ba1174a2e9c0778561174e15945d193fb1e3903be08a85650ac614f425f81270d4a03bc23d4095aa0215842b28ee30ece025415b8dc68efb097c04340958ece025472947678bde02e46fa46978d4e1b3a2fad4f11819174673282531ba1161e6ed81971cbd16161b7832a87c7396c1268ea883ab1474a7094b082b30564a808e7c82b317bc0ac81d4856f05745d393fb1745075605c8ddc82b304542b08565038e073c2b18e7f1bba06a40cb8bfb17fe2ff427d876e82ab017412f831929a2166417683190efa076415b40958efa076418282ff05f202547418ed51d92017412f831929a216641f1409585f20bfc04a944d1cea3b2c75e825f06320d7a04ac2f905fe07540aa8e751d963af412f86a70129055602782f905fe15940aa8ebb1cc23b442648ba30dfa354a0aac5cb008a47bc02782f9095e161435384af009e055473d825f012905562b285630992055404a8e7f0836353428e8e78812b1de40ec805d012905563bc81d904be0ae46d78e7f0aca155c2b185671746326469a8d4d02aa056405d865d0a3a147c3f94585822a15940e381cf1d8a3b0426481a92a5e37b22b6c4c90a3a35320eac2f905fe1de40ec8ed31cfa3b0c12f805d0d4e025618c822905da0dbc8fb407b88fa4a1423e807b2a120254794849d1e39025625184971e4101ee03d849709163c4203dcf15090a3c72027c04f0aca159c2b6404f80f6304c04a85ef052e161417d830503aa013a2c2c5650ace362a04ac5650ace3a949578e6a80f701ec17f8e450aca159c17c804f0d4e161495780951cd5161673b8ea506320bb41b782891d21160e08281348aff12aca8443e385da0ade1b782b6812b0a54708407b8bde01ea026c5ef0b9e17542e9804d1b7e548473b83e31bae15fc02780951d3239122bfc5ef0b9e17542e9804d1b7e54841f187671bae39b47228e8918261a9c74a925d06de373c1488e9087c717542e9804d1b7e173c73b876705f20bfc0278e691c8901362ea85d3009a013c2f7876705f2390204ac2f30ecd013602685d30baa025472281611cb1055e00d82ee812b01342e985d5012a05740ab947b1825055e35385d50ba6173c72a877903b239dc18c82ef05da006c1b791f7046102562f78e40809b174c2ea85ef009a01ee05c8e10809b174c2ea804d1d02304a027c5650ace399a026c5d30baa365c43d8697006a36d42e8857f0b0616142c385650aae159c71b8c0b00f611f425583d507c6372442780f510fa117422f851d0a3e209ca88804f02ae054c26988930fc601343d280951c29013e2ea85d31b2e01ec2558dc907c6160c23e8e37181603d443d8697006a15fc1ea884f10fa117c28f845d10b21f043eb8db50ba215842ab81270a7a013c2fa8bc280f7174c2ea92851b2d013e03d807903be013c026952509a53a26180876690f717bc43d85cf1caa174c2ea8e81182612d42e586d30d4e3afc17c87669d030c143b3487b90f6375a738c0451d2d36d62b285671b6a4abc6d74e6daa3239dc734c25f00ba5342733cebf255e39b272cc6ff175537262b285671cf64abc7794dbf8aca159c6e492af1b7d39562b2856707e539162b285671d9a4abc7384e4181722eec2ea85d31c2315942b394fc83ab38bc05c81d51c2138fe12f92829c7b1fec3dd41d59bae04146eb80b9177607546fa8047026612dc70286f714bd1d9e2b285670ecd38be05c8e3d1c5d370612682531b8138f66eb85c7289538de25c92849c6712cca854e2f83aa37d2715c05d27e5375e05c8dd69c4f0c641764e2380820f4a70fc7a7233936ce1a38da382ca4ba41d64c239b66308a05cc0b92a22368c722828b1c9538669d4926e9c2b3a449578e689ba71cc43634d958d8636526e7c5650ace17542e98d8a9b6714f46d54da3852a02e4a88828f1d11366e082812c9b1f175402882470429362e77e92af1d01304660880ad167535de31282848ecf17542e9856d9c824abc72a40f783de1e541d892292555) (ReplayFast.packedGroup 6 0x157c0f2870311d223843f08879037a510445b816502d210ac07880990e22046c08f806f02f705ec3d6536d831a060c1c9536ba6d62b6415e8aeca6d70b041678c30a6972aa41608b84a677019c26e83f8a6732ca41608c9e99db0dc4178487790ee074467648778ef61de43b981db10ee0cba99ac5071ac94c8e72293eea5cb415466d52819a320afc64f505583d241528c6c2c1198a32045c2918d197d2c6ea578b1b057e2bb28c6c1ed20ab141c370813f0f1a4a026cbcd9720aa4632960cb2905a63462648c2cd057a3242957cb29059e315a765cecb11e62b62942c46309794a062bb88ab24f31f7441688e524f1490638989b89b1f00c46c7518d8cde1dec3bc83fb248200648c652799b8e059417e8702a4ef1eec03b526f85c2371a6cbc66f1b2d4156337877b0ef213746d7801901924152930c1f11db1418e09086c320c619ec832525582421b0c186524b9dda0222923c7830d7e1c0a922c6e1027e495291dd1fb03b5478e02e805b065d472e3c681e90a0e15da8e4c14705e141ae17e906aa32b09943075191a88223828c6c06720ab4d3c90782b29b2f36bc1f980190192365c9a78375056541064008863233940f627983e29e3f021c3bd8779003249b478f8ec29e530c7c1174f2789fe4c8a779c1ef1de53c8621a806907ed3c7e1ba934e9e3b08641ae4f19a82650fc1d64f158892146230ac7fd0c2a1fe2788c37501424d3a787c37505093be60f38ef89e1b1dec3bc82ef05da0dc408481da9e0b4b2c2bb4eff870a0bc277ec1650366066277cc5071de53b6676c8ef583a203b2779c79526f22272778d27900ed3bb60fb922e9dcf1c649464ee39d860304076835d038207c45e2832e9dc34fd423d4eddaa4e15da76cc58f0b1a1dec71e80ed0ace03043384ed58dc21c1a769c6e129fd3b4637088069d9300d47644ecd80be47d2765c2d3059e312a764c0770f7b1ef446a4ec7a53a15da762c47d29453b0e06082b29d8322b4469867e9d7f0d241a38bc69d7b0b541618c929d770ab433842038126080a71ec1bf039603b26c7c0511b1e38f403b4eaf80be0fda755c66f1b5d3aa6a7383d29d4f11043384ea5886a36ba751cded296a363a74ec47d0da13a6e22082a10ce13a5e21a92129d13163c2c68e889d2307c407641578632055ca684e89855a08b400c82829d070ab4140442985ae2b32101c20308513a062d893aa8aff15fca724e7f89fe527273ec1e926f5202606488089cf70b2c9b747cf85ae1f3a73cc2d7270939de0f593389ceb077c93b4e6d8c4e472a735c5a5239130360f58c0c82b314e40ac4dd38b6a374a5b3c78316cd39a629d94009ccf1964a4c4e65a81e5022730c7852799397e0f1942694d31e1c5344e5d8f264cd272dc1eb2675223627d888c9bfb0b046fe4965821a2592413c1e3104d1a760f6869c838f14f40e3404f89f6013a72cc5b1258139561d0918c9ca700ec1ea4e4d873a5202725c53d2831391628393f09c830b6c9c34e3783d64db2480c559120123fe16188fe9c4716fc7114dcd84c63732719c79f245d36160a58d8490f71bbc43d4e2f848e533a70ac5cb29d92076020881c9c2312b4a294e0983c64daa702c3bd24c123be1de88ee913b1e5444e4e018966510a2b1c56323c537f615e891a9beb06041c04df1802a005c94f4ded8b6223526eed41b0492095c7a84ddb8b760f526ebd34f04fd374602181329b9f010c9ce425d8dde09726e6c5c3254137262ed85dd0efd2d9e2808b669b8f1b8418a43b98aea0ee42164dc388c637060c185329b7f01140414db58e4636d26dec06707e936de0e481c1035136d60c1846d0a6511be00d814908dd36c631384189b5f178c1fb4d978ef61dcc2b2814d09de362e03181da9b0b087c1964c9984aa096ca104c139ac6352c2818bac981b0b1c1d4923b11cd302e09981a894eb07c405f81da94bf175410a4a2b94560bec17c9054945740f4182919092cf259c8ca83052081259e17d82f920c525960e781cd11eb4dfc17845678ace030c0ed489383ce059243dd403029e12ac27748278a7a15ca401c96512ce16a23f9c1e103d6079c548409589f602523d2c5530efb2284440477594ea13f454247678a06151c82e471583ca07a45a746fd85c20c2a333c6670b511a7616580b325ca492a2e8c79511e9161e31d87850d0513d605a865708590f8e0fc87a10af90ade3b2876d0e91071e0b880b882b313d4293889b0ae105560f1819c81df07b4a1640b983c6067a04ac78d27f101ee459884b244d013e3c681e9271e5092026c1c7039e17bca80804d2a3a013c7028f11017204540d485ef01723c740cb8563083654a4782404f809a013c7048e5f05361084793404f809e01342f78095099215940e381cf01de2fec0d48115097602e403d851d083637f2077c4c90ac215942b18d4d0a7a353a04ac04d2a3a05640e381cf0bde380405c8197022a06a404a805d008a03bc0af877d1da103be0e381cf0bde0134a8e8e01017204540d4819716b902566e6815d16b901ee2b28563099211fc6c2404daa0217bc03d80b91c0a05542f7807b1bae38cca808e2f012a17bc05c8dd7009a013c0ac83bf01de3a6415b8e4d1cb60f8c264869f01fa1204a5942b78b6201041e9884f10b221f43e082b71d3637346e1850b89925142026c5b1009e05641df85610aca)) (q (ReplayFast.packedGroup 6 0x53849d482971f960a54744811f15b248bc7f788c317352b662e582af0ef61de41d981db02720cc43378c5d0abe2f5456c876d16de046c06a8f95188604c425982790a6636c421154eb824a4a92a72c1b3033953869b585cb08520e0c7e594d1a4e6108a9b5c2971f960a549b5836f20020bec7f3536b8b22163c14b8fcb052a0a14800802105f60bc47f3523791e21cca730c5491c124ac47304f9b8a1a0f8a765c5491c1248dc0d14ebd8cf61c02755c2d105ae2aba2c2c3f701920aca12bd44b00d23aaa06ec7650ee603747cd8257245e3bb40e084611d3616141968ea68b0b163c2c6877300ba0ab4741858504612f1e6d48bc709fa367a753d3cd05ae2e3a12bc58f0b1a4b0475392c1089203747cd82571d7a098c7658e9726d6015c11985d90542085440088630b86475c74d94d1233953562ec805720820852a68c4c70a2e476437d926927f62f0a75ec4611d7a09a2a00cd1b05aa35928e4c5930b221dcc461832d10ee472419453ef85aa0b5c58e524b830a1b5a12bcf9b01ba1d949259426847b095c11e9070a32b1e3c9a24f9b81ba163c2c687650ee63e6c91781c1232a099c23082ad1d060a0c1b78019065608c2662ccc505822d4a9e6d3cd069e0ce454b53cd95fe0cdc55551959f361d947769299284223ca859cadb05ae31d27cdd42704ce118475ec2ad24c13a6ea0690b298732ac408d8a94971f30e41a78339171d30e66778337178d2e6e61c833716dd2c6e58d82d505ae0b0c571488597360b54161888497372e6c15f834919892e6e5cd834f1a61221675e834f16ed1b8e032822e8cff19fc7be82411eb119fe12c823f21e911867cd93cc81bb03748ca80dd0b22163c2c6867f0466097c37180d100fa01fc7328ecb28020e9c1d983591d2e03a49b58f0d00ae118474d8a5f0fff1ffc16e44619d96015c73285d50402163c2c6877b0ef20b0c9f7867b14be42a440087fd10c6221423086710506109401080a107da076c263815088c31dec3bc811f03b611848ec83eb098e13240a893f5219d11861df85930b56533c26391e709b20fb405190cf219603f434f846107fe1fe2a67c4490a2d500606e867f04be3b2c73286e300fa08cc2d594cf28014d160f39344a99f498406e8e650cfe097c7658e9726d6015c11982c314be1fec46082d50dc603a407585d500da0cc42d5877b0ef2047c0ed8139172e17fc9f594af8892345aa00c5d51a3249842fe82bf0cde23046d787fb26d6432602b8a5ea01b432480682fd21411b8e06e867f04be0cc42c792c107660d6490686e305064fbc99c5385998e0b045aa46e3a41a163c3bd876d0ef219bc08f940124da13cc0418d01008a06a42e68423083214cc25586d1070a0a149f78cdb18022ca46a38d65175204fc0ef86e2a5834e14960549da3fe0cbaa01d49d217d19fe06e867f2806509aa3dc17f03120e4aa01ce9701d251eca2991d91e3e0044021940306be35945d4825d09fe3542a3dce970b1e16343b994af0ce2110c28c851728f617349f984a92967016c27854af9d2e3c7c1af80450b9a112428c887b0a2d527614c8fa0a8074fbc744942b05a2500ca4ccb6d02362f3aa40c1e91cd14dae7d18299218d3b2e83982991f3123ce9b582d705860b4456444299d9623cc16a8428a8f721ec1af4f1f81820ecc6f48f1e8cff022406ec58f0b1a037433f8ea6a8d30cc49308359282e0b0c6b28ba925ca357aa0bcc9d19422de4940d05518f149869408c9185aa0b0c646467f81ba3244198921d0cfe346493084491abd4986a0b8ef28cff170c2f782d51a36112416a8d170cfe141c5cb467f8f160b543b687650ca2498468b8bef03c615dc45688d30cfe18ec3a48d1c9897312c16a82c305a23092a29d43f18ae0af464f543f85860b446135427a49250fa9f8c2d1188d324606e93f11921505e99a8ba8a7e3163c2c68ea704d64fc4198821919b611246af8ba920aa35929f8c58f0b1a3a9c9f8826aa81306341c04c9181ba505c64894091895324606e921d282e509ca0b8c569897324462582bf1861512e034822ca8873cf41208f50a87f315ca13c2cd1a31505e06e924928130ecc76c4f2980ca3ca2924c2d105aa311a06ec0dd282d46367a6823f20dd037692480dd06620b4ca048d1906b20f8c8c694218cde113aa0ccd650a0e357aa0bd24916515026167924918ad500e809867b202950061f1844ea73b19bc57240dda4922ca406e860f24920cc42c7858d273a19c458d8359087a46329cec0dd0c1e170c92483310ca219bc22782b70f5b1eb496040dda492500499c8b2905a609ac27983310eda1d94328866f04320ab4227939d01ba346466d80f1175235943a486cb027e1b8c6a35401a55e4926a00860f04c2170c16b82d1056e492431d8b2ca49316ac9248f53270e41caa00c2c305ae4eac1358ae527e30ab49f7ce650cf64f36841828b1f5d4eae16893a985ae2b3a9cecf53051a3cfa7cdc299051a3e6a9c7cf371ea93c663c781e71e314e1e0288ec8a70b0b5c16a8b10a6f71b0c090850520bd1b8e92a81210dc5339e0a0813f19cd4de608f835d10ee0e325b0c6bf16c215da9b7c6bf27f140f60f48f109b2b1afc6ca4f118dc22d9a3d6c35901e1047e0e58f11056502ae0558dac81e32ca46b28cdb175228e451e8d3b1ace0e6c09f86e1207a026635f8783016a) (q (ReplayFast.packedGroup 6 0x14ca43bcff5175240341698ff510ee506475fc4491651367e6b285051a8d21de80682d31fea2ca422490130cde40347fa887700da01dc3b98fef204244446d48d9f0f2a050475f9356a2231dcc03b88771fea4034809866f1fde4084036878f06aa3544864c141268940862c68eaf09de04e46b2806d0f1e0d549a24fef8b1a19bc757806d0ee6145c7f78d6520424fdc66d502186aa33ac09f9194a027403415f8ff5193d40367fa8d18917b22f41b44ff585aa3fd49f84ff9a1b20a547fc4ff5a58211247fa4ffd822a130a7fad2c105aa345c43b8ff500ed302e010817f18153fd616a92611fea2e5c2c6866f1d5e1e4416a806d0ee6545c9ab813f0282344c6668fef8b8208647f782689feb49842e08331267a09a27f7d4fd1d85066e0d9819a9eff42f41258f7e9fcf04fc6e34fb983c64bca43bc877284d3cde3ca92fb11393c363c682dc9de304fc674c11b19d13b8e36f84d285bb07a416e4ed98f2215da760c13f02c93a5e4b39012945728ac8064ce983ba4bb40b24c8fa0420a2480b4877a4c201dc2e087ff84d6110e10c835d04e10b76a09850726ed03760a6823080ef16542c8877b0ef21d9406e87ff1e6e0a5c14a8077088601fc16e80c110ee3bb40fb83591e1a2e347f382e105f22e4c7ca838323f121de03b886390362ea2221c5951e6e0b7490e859501ba1ffc14b828905ba110c79b87732a163b8a40dc2d5172d1eee08f81da888709c413385c3055a4494180911685bb165479b87650886547203bc59501ba0a5414b8f3701a21ffc119858d00ee1eec43182a10cde21dc1d382dd10361fec90e825f1d5e3ee456c8ff490ef165479b88630cde0a843dd807701ba0a5414482970ffe08cc2d5858d10ee099412f8eaf1f7243247fe48778cde034411985ab1d8209ac108821b055a3a5c6d79123006644640298ef12959218e3dd84438b1e163433885951e6e110ca3487fe8f771d942ca8f371dda01dc06e829505120a5c3ff87bb10c609a41568219222e346419e8cda90c7170c7f7830120011eee3b285952a3a3cda03bcce923920b0c2ca80dd052a0a2414b8f3701a21ffc11985910b1a1dec3bc887703ee0d646478ed90cde0304786807700fa097c757811f03b63ee47f38ff515b2200443182f9233a3e5426385ff8206054203bc2330b5616341358211055a3c8474b91232222446401980530ba601dc3dd87c10f4e231ca2b85ff05f6131c27f82f9224a447480f84b90a293b6616185951e6e163c2c6867108863272647c1f704ca3b6243bcce923920b54161859501ba1ffc79b950f191e49841ae80c104d601fc2ca85930ef61de4075811f26d64de40ed88770d96051c605838a991f0b5416185951e6e1ffc78e8c8eaa1f09946478ec184c21dcc7714ce9a3920cc42ca80dd052a0a5c79b87ff0b2616443bd87791d82543c0fb83592a220304786951f04d63b0c08f807f03b604e4a9093fb0a0e33746a991e704f233a47f3552180da1e449ab551f84be3b62a88d1c90b2a1ffc79b8ec12a1e0d642b483310586505aa87c1e90f220cc416a858d0ee6545c2bb9261115619bc3ee8f1d04d63b0c0368eaf27fe04fc0a08d1329fa3332760d1c90b2a037414b8f370ffe17bc1328ec1294b07dc76c4ec183d20b5432895171d8147263b285951e6e3bb416a82c301ba0a5414482970ffe543c8e482692a3e0ab410c94a5222d47263b28eed2a2e544413191c9294a3fbaa8bc5071a35543e16a82c30b2a037414a8289052e3cdc3ff950f2a2e09a4a85951f8eca54767769260aa2f1d94776951104c647245ce8feeaa271b841a18706a39301fc3b28eed0b2a1dcc19681c92392323aa88c7651dda099c64782ad04322e7488b4c8f8b1e16343388443191d543e3b28eed052e19440f48ec10bde09a4930950b855a3f2a760c7911d8215da969d2d302c94e76417813f2739542608681daaa07480c0b454fd84be16542c98f33029e0cbc08891ff04f21b5aa78cf1d04d553b628c84630a2d538e2638516a9c317641f64f3b831a061423c4f3781ba163c79d866f052e3f2c14a8b1b05020a0c1c1836f002200847f3812d1e6d4e763f081689e7703743ff8f3b0b1e163433882971f960a54156939d0b864004a70826506023fbaa70d39d089e170c15b82670f5b0cc432887aca73b3ee42c7858d0ce20a8411985ab1cca09ac75790c99fea43243fd88c129594bc60a7832c9e773cec2e1936a9e770b5c16182951f960a5c960939d0b22163c2c6877b0ef219c422782ad055e4a640fc826b023e0d64786926d1fce3cec0414f7b808a155a7b2cdd11ebf006c0414e979eca0ab47af4e89a45e07cc1c94ad98bb2538a3ffc0dd15b2509c7bd8295052e3f2c7448fb9046a07dc76c8e971fea015c2ec83a701a2163c2c687ff054219c41408443070a0e0c1b78c7118ee2f547f381e305f23b2a3ffc7ff04293dee14a82971f963a240fb8ed901d21d94776877b0ef250fc78f811f1e76076c1af831b1fcd3cee0218f3785f23e52676c10d19d91fbe0b887ef1ae13af679b8f3b05f23dea62ec1e30a7a4bc40e341a3a6da14d20d0c1a10356068a39cc6bf0f0a1fa43f688e511f649c439c87511d792b6606e8ad9046a0a5c7e582951d123ee2621c50d259d2e6e231943282d71c2447487e102cf05ac0d6816695b323cc214876526d6) (ReplayFast.packedGroup 6 0xb9c195554d8a1a4efaaa5c7830d7a1c0aaa4c8e911c221e4414842d29aa0c5aaa3c3471b4555162348dc0aa87081c1028209023e0e026d1c1e71b45051647281450d6a4fe2aa0c1210d864ffaa9fc21927ee053c757832f274e3cca6d1c11b1b454fde10c826aa77f119476ac4ed09d205341fb4d8f87960f1c27442dd827e4fdc16e8d8f1da94e9e10483cb0d6216a2461c2eb0d651b961ac93bf0432230a268c2dd27ee4e9c76a41458dca05143b68773111e20b426854ff8dbe050427e81e90aee4d5c455825929fd428e17e90a2a597140c0f4811d25964a6aa9ec4650a314f5e12590d48e9b081c1028ec282d704842fc878b0a0a1b0c0b54709a3ce13ba268c4d127ae114416f86b28e0b1c243a68704aa771194274553988ca12f26eecddd04aa506aa9bd537057e54baa9bcc8d05822c42a9ac18308f154ce35e8734aa5b1afc3c6952caa5f2b941698c8c917b0b8445e4c339052371a56dcadb059e0af45774adb98660b0456d552d8ade54a645588a911ca2374381875124e1549e04e8282aa4b35a43618d4a9a0f341c18a5521839213c2a8fccc3199241546425511842209a2a87c71306d1542e47288dd25f53be61aa8ef8a5f71afc97d54fda9fa0b3415e8c8ca9fb309c15f8c46a94b093411a8f5ca8d31e1c9ab419b895213c203bc19b089601da7e5c259047e092c83844619f961182a0ec6cb056d29a60f48b670d7a1d44534419ba83a066c03b866528d1526e54a82bf153551a658882bf15c9068608e81a0a83b066c03b866505a60b0464653ffa9361c0a9bbc36f0501066e0cd8a9d26ee066c03b8b2b0c0a111c32486630ee64ffc1ac8d851b5e2c9c1a78507208a145c28c83d910f617329ffcb27201b0d3c80653f18ab631b29f0cc7f05c2321a9a2c11b1d954b261a7878d0a0e4d120cdc2c100ee19945bc8077088e0b043328c9d00ee4ddc22382c10cca1d940cd81f3245e0cc41ac9416833701dc33281e505821db43b28bdb015a046c7658ca3260a325c0cd8ca0984b141c571c78d0aed2b36010801b019d26de2af871305c204fc4db4571a59615c20cdc54703ca0d3c3c6819b01b64b220cdc11b069e141c3c6819b1e092b266128ac9059a0af45714ac9984a2b2415f8acc984b0b3c16982c118494e3e57282bd159d4dde03b866526ee0b3c15e8ae4a6ef01dc9bb8acea6f3053c19753778cca0b046134bc989e609725decc3505822b725cac78d0d7e4de25b2c36f05d91eb68928c7080ef1eb403b8ba890ef0b441618b6880ef4e3c224876510ee4e3c9bb8eed058601dc3d686330eda4fc45e18b870c9a52945e4825f083a3b0c0d18273177a39a49f087110356078c4788b6510660e0c1b68b94a7e301dc32687ad174e156443b938f0eca4ddc776835900ee1e2c3d6876d0ca210740d193f1171a1b845ae8ba5070631b45c953f19cc22eb29c7c2d70f5a2a729bcc549283a38229bbc7ad05a22db2730c6bf1cc149a69348bd4a6d731dc1678b54a67b046c0908c0e9f2f405c14a8f969b1f363c78248078dc20e6c3288383071234246d582e10e261e0c4038dc6a46f04fc99e93fe9fff0a547ff47398ca20e0c1c48b0916a21c4ca2086bf246d0676370878b02e231b4584838516a2150c39c819ca68b07a42bb88a9246a046c7828e7d0366036c0cc4c6d873631b2951d2a30ae949be10c8268a10b42141458fb0a4d30b3c5615125859e2d32859c1e903ca2b5a75ec2d121653a5e3c68c7492cf259c74b912521c5365e75e938e8f5b365c93487ad26713fd683c82c119023fd4644507995fa2c2c7fac13f24dd1eb643b8d9724d23fd494c807720f219bc32687aca67b1afc3c187db0fc2237447492fb8e661d443815079a4d2365c9574fc198ea0b3c5a94f9fa0f23e7c1448fc0a0f30a541459078a5e72d341608cbea5db2b0c1608be0a4d311247fa51c985163e827fac0771b2e18cc3b68d5f03d2193420e8d67034639a46ac4d979b2e3fd49d5519585a231627fac4491fe9449617e8305214d3fd66cb80770c661db420e864d03460b446298c552902316a6cbcd971fea408288cc2c305ae2bba7facd971fea01b443b80770b821d943c59119253207e41988359222e19bc2be84f30c9a0b5c3288af5163e2cb4370855f0d7e1c0c47488e10fc251040b38b0302360e0c55c512385860b5c56f511980da446416b8af527ee2c9a88cc35904d2086488bc2c305ae2b926cbc4490eca21dc0fb8eed06b23fd412f833100da01dc319858d0ee6445c6b08cdd05861e440f4813f1942365c9ab84f324d239146a984e908c6356c734864d1ad1445e3b2887703ee3bb41ac8ff504be0cc403f806d0b2a164c2c686510ee61e2c161911707361b8488c84f30a0a141ca038d45193a19bc6cb8ec31a7213bc274855f23ce118c13c8d5718da33d288ccff500da21dc0fb87651dda0cc412f83590586445c370839b0f1601dc9fb8c9d0cde34e42af876d0ca2193420e8d6303461afc6ab87030e2254ca88bc77b0ef231e466c80c12027047c0ed813927d53fd67fa902110ee404c0fc8ff500ee1704135821104e20d6419887650f160b5c57a86e1282615f441484f311c21c0c35f864d1659444616b8b26a0273fd403b85c110ee09c41ac83312026408616b8b2aa0270b5c593900da0aa2bd27fad4a510ef21dca134fef837e))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc328844919ea358c66c8d39073226da3dac0770cca0e24aae876507063bb4334921d08c21ed478f47399036067439c8145070a1d343c5807720261124337876d0ca21dcc67a8a3719b234e493594390dc2157c6368fc11aad404e3b28eed06621e2c2248cd917fe3514370813f03ba1414aa0481b903611240ce4c3388d250ca40dc7390eca067477683310e9a1e2c0a28077103619b43378773146e33645ff8d6324d61b8409f81dd02361afc9ff84f3277e501a40dc1450a3204c4368937b1a891ce63b2819d2aa2051422482d118a9067616b81450cde1d94328819d03e60e241c1922f06624eac37287390f160b5c40d8c4315ea2cb459192411605206e16b901305ae2bd4370878b163e2cb45908c33160506760a280772042067440d838525320cc43c582d723220f8c2798af50dc204fc8ca9249056e1ad4364870311c220a418a82e11252249c93552498dc219bc3c586510e8e1084261892f163e24c4581855f24d631b42348b24a32b1db43b98a67240212b4359892f126249aa8c8c78b05ae250416e90138a0a2c8216ec13f05ba404c55a8abd1b8e1b0c09090639056208c37e494185ae2bd240dc76d028a01dc3329553204206741c995432aba4a64198878b05ae206c1f184f3126249ac57a86e1165a18ec35f870311c2238c41488dd28261ccc1088711023e48b4592481b85ae04c43689063157a046c40d419d85ae19bc03b8941127e2bec93583430339408616886e52751404e16e82e1156930ce2af91912a951ce61c4878b16622bec5a8855f0dc218ec39c481b967a04c4368863b0d7e419216ec1dd027e1b8408d954102ca2c143ec82e1186506763c582d70ca21dcc5988afb1582157c0ee811b05ba13cc2829485166e119427681c9033a48b45a242dd827e1b840b2957d0fb21afc4148b51062a0e141708b08828b0b743328ba9028a0b7440d414585ba2eac16e8665028a2ea27e0c4691a0a1aca0a2c07705ba404c1688b6d0e9a19b4337877312be49ac0a284f326464fec9df8ba2828b1d344af926b0dca2e343c6876503ee3bb419880c10cda1dec3bc921d00fa01fc71f8ec3023e076c7e08151174600840a2934f285622ac1c28b5d1c122eb27e0cb8d0dc2257c3378b9f0f1a1564150876d0ca21dcc263846f23ce3f0413c870305d62e4c35a86c318da1acc5d084631749404e33282dd17520b744d5c2d715390b7616e86651aca0b7416a89ab1a354036a9e84f093571d944d58eed06621d3416e91950dca1e44337866d00ee1dcc66e8a43027e49ac806806d1d5e4d5c279932327f654ec6a9500da43a26ae81082dda49226ac03b86652aa64b9416e833106860d549378cd085bb4b9411989ab201a034433282a120260b7466d5013a5ca199480680c100ee554c93793f701d6404a972d2490cca509a924c765201a3bb419881f713561d3406085070f1a01dc33286690ef61db43bc877325ca0d7c51f926b243a01b478f8e7d27d60044009813903b6047c156831908c2193c3a38389070a1acc99e8469031d26ae03b89ab24920b54332955326d60cc41a1926f19994dae4d582d505a2403406882a126d6563c666536b80ee26ac92482d50cca554c334866d0cde1dcc9fb953f00da4fac0a08d12935726ac972c765201a07dc77680c1243a404e198877b0ef201b412f9012935740343b28eed06be26ac03b833103ee0b4406086650cd21dec3b687790ee648740368f1f27d6004400981390282076c08f82ad063211843278747070a1acc628846d0712063a4d5c7651dda0cc43a6807724d64dac4d5500d8cca4b04332900d2b261b9475392e4ab271994957900d85ae4eac372900c85bb07a461288ab11ca141c3c682dca8175034a055591a0aa2fa2ac7c1e9184a22ac47285070f220b72965d2cb0366563aaa4c8a911ba22ac4729548a44307a461288a7106622ac4728825069e141c361812124aa1c0c78282890ea24882ac7c11d2549552631d92faa4f30d0c28381e90f1a49a4422889ca0f32bf41a1811b20f255f2268c34309a141e657e813f0d7e2d541c48385158641e408d946aa4d304fc37092789f8323a44578577035e06b4aa449e192b60d0c4f049ab85a226ac0a093eb00da48724dac91d05ae26d2755ceab24d13af675e8fc0a6d71dcc0a7936b1e660f1c935820504120cba9b5c6690cda1dcc1e593a724d608141974adda6d60b4416b8adca9eb07a43c385030a8a15cc45488dd1156209409086c529ea0a5c186558d8ee63614908814f1b5e4e9c27846d58e8e1b52ac5c87910913c862f18f20ab1300741fb558783da15daac2c24b1eb5560e090957cab0316642cf8670aaff55c494f557d827e1b849ff557b88da158aabcc32b0652052c116557788a2223ca1255758eda1d94ab655738f0e046c2a494e4a4631db42318f330a5e178c2069230aa7b54f427754c786aa4fa435f94c689a307a4612929d09a155c6325956289a3141c3c684d0aadf1194276556d8c961d22ab5c1e92ab555a63c181e32aad559e2d08670aacb0fdc799525782de495aab1c76d0eca1b243a4556188a25092aafc1dd02364ffaaaec61f0c9d556e09f86e12a8155661028209065153960ee8573115622a43ee923529ca0592aabc5490d7e54a6a948572aaab176c30455538bb6181aaa8c3591dd9199e3358666aa9f) (ReplayFast.packedGroup 6 0x7cc1c1922f16160d643898ff51da22bf23d6c28d057a1ed405580770eca1eb47768331167225f40c8876507263bb419885070f1a07a43b6811b2aae539429e89bb2aa226f44df929f123e30cc6ae491f923e36324dfc2070412502453f49bd879650cc54049bb937a26ec6338c6f18664a7a4bec1910eca0e4c77683310a0e1e340f4876d0236555ca728c77184655446d3891fa7aa0634a1988fd266d1eb616087b50f5a0d3c16080771672247a4bdc7650ee60d64173922f03820caa48fc5070f1a07a408d955729ca2cf44a4894b0a7a4a7c5a5936d24591eb6283878d03d22d541a79556851b1eb41c480ab123e2f7c0ee834f02360a3463f813f070a321c9f0816f1b8e20bc41587ed1046066414a8306851b02ac48f87b5197e198c3d6838917be046c03b89d50cc2197c4e985a90eca1dcc4bd8aeb2aa20e146178c85041655c465581310d86400c647828d0e8e40524bdcca70abe0e245ef811b069e0b3c61783591b0a48bc0e083850656321c9d380d502825594659491f8f5a0e24055891f0f6a2f8403b897d0cc2197c4bd85a9070a2f64ab8878d24422f7248fc91f015626fc3d649c982de2676170819c923f02ac3da87ad123e141c0f48b8f1902046c09f81650fb220a41c28dc705c2322248fc38900ee1d9448f8eed2aa20cc41c28c851392141c3c6876d0236539429e8a692ae237c4558929f004e267409689ca95630f2c1e4852f13a129a667381311397082c801864b051a40524e4c5070f1a30c4612811b29ca14f465d923129fe32d248fc91f137f0e14642864b08c1247e9648aec8f5b02ac3da87ad123e112c03b8be12aba24861c18c8508c1247e3b287ad1dda1ed4055844b066227223d6c34f0f6a02ac03b876d0ca21eb448f89211396198c4df89d313aa330c5ef8ca718fe4a7c3c183830abe1b84aa28c8718da32e24dfd51f0a0e2f5c82a876d137e270494f95452a5a14ec63e49cb997e2f846638c810ab207a43c6850707060e6c3708c890e26267e93488b89243247c64e89ab2a3d247e3b28a691b062ac40f9922f06b2247c57582cf185d247e0f4850700ee1d9455881f3070648bc1ac89cb0eda1afc4cf8921123e2b8494f87132a8a311429d8ae8933f1db4167899f133a4a7caa2952d0a7630b2558c0770eca1dcc4be897b15624a7c1ac922f0382553c1c94a6980ee07744e4865f0cc619845348aeb19860b3c3c186bf023630bc73f83592b1a32ca534c1dd0a0e06443b2877314d20d6491781c107260cac1b78f9e94d31e34aab89cb986a0b3c57849c9997e331c4d5c5072ad11eb63da80ab0ca21eb45348663139214144d58aeb198631fc0f287830d7a560a4d5c5050f1a26aa4e4cae7195627244e58cb118f63294283839b0dc204fc04c4a69997e331c656903d19011eb60558765185630a43d68359245e07cc5f28a6917bd1eb63d682cf15d653d457847ad8f5a30ba558cab1059e2f2a614cae717ba0b3c0f98c911851360e5f088f303e632461ac922e985702ac0c88c2b023a1b4409886c31f2d30ae0ee8cab19621e342839556984b32fc6568b398f1a4b2a3dac0ab192202ac1618ca10156445c2248b390156445c16187b5184a1d94aa88eed06620e241618c2b17be2f5e82a8bd698571d94aa882c3070a3bb41988c2b190e31fc9f0816f033930ae3b295511dda0cc416192808f6b1d9405582d10586445c59c83890f6a1e2c77683310ce630bc1af8bcb03d2141c08d94e50a7a30b49188c2b1adf050478247b58f163bb41988ce72aa21ed4282850719551ed63c587b517be2f5cab58bdc8f6b1e2c0ee87b52596047463f86c32af91ed63da8caa99cf30bc61492cb17952ce605582c316723282642c62905012ce659c80ab0892445a59cc673015649841618b39184b141c64e4b398eca445c77683310f160b0c1688b39185e330caa88c7f0dc204fc35f870311c220a418a93e10706557c5ef4b398eca445c776943f2aa20cc4161951f03d21d9477683310f16552461249ab83d229a4aad8c848f6b415463d47ad985229a461a473991222122078c01901924d3a055c0ab089203c20a2c1410dbe14141a79540815702ac0a286651abd02ae16a80ab028a52bc078c0ab0cca4b02055c0f1015605142248ba681e3199407880ab175103c64d580ab874e051433280f10e7236a40fc87ad0712112405547ad8cca051407887391b524a640fc866f1b06157c61087ad0cca05142248da88f5b0cc41d38b531d7a1b9467780ab027e046c1c280d51a191ce639c8449028a03c46b0473985ae03c4595419d823604fc0ee81651de21f6c14a8823060d03c60a2819d0e721eb4224819d0cca1ce41c487650ca219bc0a287ad0f6a07cc917833101e11ed633286e5255d1eb6332866f1afa157c4038ceb0dca1ed43d648078eca07cc9178331027e201a39ccb3908922ce494c83310cca067433786510e7235bc3728c0107c6143466d86e119ce13cc0ee811b02ca1f64414831505c203c440dc38519ed1ce659c8665033a19bc6cf87391ade1b946008385267a4a6419881dd19b604fc0b2881b0fb61b0c41186fd19ed35be33292ae96730514332819d1abd26de14b82951f29206e59c8cff1ade157c06a473980ee557499e8d9502621b4480b829720c906760ce87390f6a1b940a2876507060e2477683310f16)) (q (ReplayFast.packedGroup 6 0x2e241528b5903e60e0c7198b7512520cc43898b7313721b845bf8c6d1b6a2e02152c1ed0cc62dec05a895112a64a7c3b68651015a382476588a7115221cc91a842b038e397c1fe8b8102da14dc234812516f90a76a4d82c105a62dda0a2c0ab0f6a54dc1528cc5088e01dc0a280ab2a6e0a9414e82c1128a1ed46628947253e2d5c3318b3315b6194438a8b4f0f0e10b456281f3070638cc586892906621c4c13a8aff137204fc1708b4306d236d441d8b4902f23932216c145015654dc152829d05822d5c5a7878700ee25143da8cc5128e4a7c56d8549085a2cec281811d25365394453883328522c344bd93cc8ae350a48858736885b01dc1608b4f0e2a25144a3929f1c12229c4199429161a30cc5a49345053239a214ec0ab0f6a0514a9b82a5198a2b6c5778447015601dc4ec89db253e3324660829d17c607cc71989290662505a14ec1e5015a4d120a2c14501560a74a97414581560a742168b1b05820afc0a284471631129e00c83f6828b01dc15f82c112562c6c496929f159208cc3d68ab70ae20d3c28381e90f1a1b0c0908145162a55ec58b8539120222ac3ee888911ca05940b384a70e0a04f42d88ec88f5b0d3c59c8571aae22c4a216c42d15de0b4c649442d85820afc58e429d8f6a02ac328877307121eb46628663100e1c544718be315de32a466080ad02360a742af85711c6607041c28c8b073205bc0cc87e510e61edc2168141027e0f8465b8c83242247fc278457195b60e245f1811b00ee27644ed929f06620d64641813f0ae255c465748e38f5a22461608b2a8ae3140c2a38570900f02ac3da87ad088e33123d6c3890f6a02ac1469299070a111c19888f325da0d640ee811b1fea20bc41587ed106a1eb41608b0b15fa09d40b782e106cd1eb66448aed02de02b40cc42a5851a111c15282c10f6a2ca216ecae5059e309a152c28d0f6a02ac2238c9e851b0b7405587ad054a0e1464287651dda0cc414f8389051a01dc4038bff11c6224467a48e38cc2198c3b984f30a0a501c76a8a371a8a28d4232929e912305bc13a811b112226744f789f12afd201e1c28389057a01dc3b29551135e26c45e98c41253e046c13a9571100d203609c832e900f201c63042dd81561eb41528385190a1d947768331053e0e24146807705ba203482a8be6901b141c3c6876d1672064c08d94e50a7a203413a88912ae2238c1e583c90a5e27b2471c9e3253d22460988519203920364ef89dd2afe332a16ec385190a1d94776833107120af403b955105ba2f344bb897904ea4a7c40681212ae22f42406d57117a2201e09886c32006323c14b8747203d0b76283878d057a1db459c811b29ca14f416e8275101a55c440383cb079214bc4d648079be24a7c013812d100d20360988807a006192c14b901e85bb26844d1957f187d0a9614f86630f5a0a3416080ab054a2cc42af80bb07120b0456081dd057a2b5c1ce834f070a3214584827502de3e7c1ac8afb027e0b840de883b06cd0a96283878d053e1eb41c4828d058201dc1a782a5070a201c5598917123255fc16e4807869e0b0459c819312462494abf8af6854b198432f838905820af403b877b0eda1de43b28773054a0d6491781bf03820cac19693a7100e24648f986a72ae9201e1a785070f1a1dec3b687790ee62ce408d94e50a7a14cc49e8b352ae247ca152c34f0cc2197c557891b123a2ce42d4957115a10a7e3d68389051a0b0415e87b501561d944038eed06620e1414f8c71183a3424aa8827502de33ac1708fe728460d9a151c5591dce209a14fc5070f1a07a42ac83850eca3bb41988389057a19444be899f19b61b84934883703262fb413a82e118da3f9c1b38c19105e05b4448813708a2118ca128c14832707a43c6850724d222ac2b9880d027e1b842ac839d0236238c0b286b50fb20adc414863328263f9c15182a505f61f440c9829e933f141c3c681e9133e1b8409f9541181e272467f499f97d22ce4671497d8a0e1e340f487651dda0cc4aa88bd51672046c63194e50a7a31ac9188d6f18d1201e97985070f1a0e2456181dd11e61d943b9834f0236539429e9079168e0d6491781bf03820e1409b91ff06551eb6403828d0f5a112c4be48e38236077438193ff11d2238c0d987ed1046066414a830c92fb0b0459349298eca0d644bd8e88900f1eb414682bd0f6a02ac3b292f318e23bb4aa8833119d624a4403855f088235f2494c7b51b561afc3c18c1d03ba046ca0c957c923f447c14490d88f5b02ac3da828d0f5a247c32f86630cc2112c494494b8d7e1e34a9449298a0e1e340f48559058201dc3b687650ca225f4744833113760d644948ac71292252c5878b010b521b8409f8c6d2a822d2caa28b3c9253141c3c681e90ab20b041ce94f50d7e267ca9485070f1a07a42ac853b137e1b8493488b90e262c144938929137a2c1a4dfc923124a2bdc57c89bdaa8a16a24cfcab515661c4c370899e9377141c0f482c1057a2ef4a7a86bf155e246c568891d159616a43899545188a14ec56a497d8a0e1e340f4855905820af41ce86510706245c5638aaf12322aec2d4834f29ea02ec4bd8abd15661b8409f926911721f44388816d245a2afa48fc78d0ab21d9448f897d0706321403b955d08c125f67768331057a2f54aa89590923f0b041ce87650ca22b0c5aa88f3069e) (q (ReplayFast.packedGroup 6 0x47741488fbc984b3e1c611cf7704a642625c1cb8320fe0a4c7d44c21a23a3fdc14790d6983b178c21a8670983323649864c15893e0f525a4cb431a2d236646c8b48981f026ca434bf5890a125c8e04bed893a1254241905897c73e7480281972129015e02b926684b73f2ca529442849f16ec87142438486093c7a88f3d048a3d12127c24f04a208dc7ae424f97c63df2121cbed04b6090c127907097db2fb4836824721612fb6129823921e92fa62db85b121c12f962d985b90b7e46c25f1c23b1eb12f8691585bd0b7e455a5efc32d06752f5e5ee8f7517ae3d025eecbdd255241a25eec253047243ba5eccf7504a23d025ebc25304763d5a5e9cf7121da2f3611c9092978f176c9324bbd9e66145a5dccf712126094c8bd4ba3972e140c6884b8f98b2315427d8c509713316462a850716d92e0e148932e97030ab414647a981ea1ea25bfc05300a243aa4d6c44b13592b163588ac496fb16dc8da4b7b8f224b825bbc5190337066c28b4b75a3420a6c8584b69868655f241cc839102a4df2584c78f16120ec24d1c27526f926864d089a31a9213e46a94b61a0b21234828415582e214f40aa4b599fb6424c14791048e6f4c8c39b8ba696ab1e4c1d84b4f89de249254bcfdf0df23f8a4f0ca9706aa27825a4c7930d052d1e89f917b0df245fa5a1c79126b11d9e08e8766967707bc3ca857724524ef259cc8d30d012cce5ff850716b92cc628c84670a2d2c7608386b295d313cc5744b178b8e1a5a58ac78d16c102563c684fb1d8e0252576c01b031d20f65768dc690630e64370833905c222fc418883d1627371c1b5c1b306d52c3e35e85010a8a3112586d2b124e12c26a5d8704960f52ec9234b05810609aa57fd20d04d502661a784ff0dbe050404c4afba3fe3cca10bc057042d2be60a0950327f12bde2a59314923713fc48d49ab869e26aa577c11b027e0d0c170816f01aa3f9c3aa8aed9e7220aa463c1c10af91f5e3eb88c695d31c244924ae784e20c7c1354ae5a83a558c94f4adb888e2c9a56ad4bb27f12ade0f381dd156d2b4e0f785768ef71dec3bc8145257608c2565c78d0dbe13ec76e4ac5822211e2561c34f172d2aee15284f0956b015ca704ab3956651f41aa834315e52ace58e8aab067a2bfa1dcc7870771250e4a182c912552ac60ee811b1df92abeab48d66954b1a1c4714737a6461cdc2828d44953f041c25e4a99a3fe3a5425f4a9793c20cfc4ab4a8186ba09a2534c77b0ef20424a844a238312492a4efc32b04be0cba4eec519208922f645e86710bca09a24edc50714692766104810d0dad274e2ce85a30ce1272e3c783ac93932f1c4e589c91781272e28384ff1b39272627d8bb8937f046ca7249bd863209aa4ddc6a705dd01ae05f806a828b01940a249b183de078c0f48b5a935f176400549ad888222f24d1c50509fe35024d0cba1174613dc5d5499f8c520a1a4cec25d124925f62e1955292f71714aa949778bc60fca4adc1c11de922262c6888892a7007400c800f043e47940354951828a09aa4a3c78f03ce39fa496c14d029e0512494c77309e240341e58666924b4ff4a0349219b0a39aa384cd8f0e1124768e88a23069e256a48dc1411b45246609684c292031e3c3c98d6491c71704aa948bd8ef61db43bc87651b92554c444c58f0ce122162cd9566828b1dec3b687790eca0512403ce6d08451eee3bd8779055a0abc3dd47b598d20b5c5694715a7564aba29bc77b0ef23214a93920e885b003c00880ce85bb04341b882ea854b018c1fb429f85ba0b049c7428d8c520a0a0cec0a103b5051693f823081570514055819d05862de20cec145054a2ea20c9d323280d0516152842d057a1ed40a280ab0326312c1468c74832714dc15280ab03260e2493041938a6e0a9421682bf0f6a02ac4038715033a34c44428bf51a5a077408d878d0a0e064ca728cd10a7a34ac9188d29028205943ec888b071650942289432833b1c5429b82a50f6a05143b28eed2aa20a7c1c28331184233bc6868da902de0b8499a819c900f0a9421682bf0f6a02ac38a88071a6222145fa8d25167234b2403c7150a6e0a943da81450eca3bb4aa8829f06620e146108cef1a1a364c6d4816f05c2140c0ce4537854a02ac9308077054a557405589210eca05147768331054a1ed429b8dad184211246d493352ae51f9625f84c50d4a1b3a3dbc3cb078a12f23d6c4bd020e04b239bce451ac11c5622481448ae3119428b4537851a0512234c20704122874a0489fa885b0a9405587b5193d0a36224828c854b112c0a2c0ab00ee051414e82a505820b0c5558913122a2aa494f842d0a6e0e245488385153205bca759571154110b6152814505820b0c55480771226245494f82bd15262aac055829d155a11a4548842d0a6f111c5534469955a1e0c3318a9f0abe0e743288383153224a43898275152e1b8445e442d828a0a941608aab0f060b0c5548663153e157c03b8913122a4a7c15e8a93073a02ac14e86510ee6078c2168a9912f62a5c9e695690dc23c4427984fb15422a8c619846509da2a9409c81710e225302216c549285215c441d82990fda3ee2152c0ab028a2e1c54a82d7170a0a942238b82854b01dc4a88953152a0b5c5c2929f059e2da414e82a507122d641c28b7502de53acab88b7c854b198c5bd878d0abe25444a9929f0ca2) (ReplayFast.packedGroup 6 0x3bb2715c27f0502008471552718e7e3302933c73f0efd067613f809d033939d61a5807503ca046c9a68e74a4971e449708e1e9cf31e4473c8e1ea31f077c9a84e2b8b2e167c17895789893059c5eac1e7274517fe2ff81da979b4eb40574bc18b3a16543034b6b9f2e463c17c9052849f16c41274b138b2e163c3044a818b3a165430448378b2e163c3034831a53e1a52410c0210faf004409646fd820637421b5c4c30a210da6264919c80af080402b431384c638aa184c7890692237c422950b108508fe34c845e847708fc5e641ad96de046c5ea414386720b8438987830d7e2c4c41088f106121ccc0a1883705220da20a1c6bf0e261e0c1708339162623c439986330e6a1b8447087010b5a17bc41086fd248e13cc184803d06d606b446f830f105a0c4c6528dc7047617540dd81431062194433a87d716d62a045cc924917812a0610885ef07c62a025b5cc4907c62daa3ebc4970a92049c3eb85fc989331c462492498f3e1a520d6c33905c206b2589c82910662c4a3a9c54903c63112340c7330ea61a02920ce1f2452397a293c53f0a4d48ee0e0922e8cdb0e94336877ea463177c1f9520f8316483a885d1dd221614d2916c5c30c0d48ae39a93611395489625a8518a4432ffc08d8ba6882f47742d484170a69370635186a51b812bde2a593bb15ed442e1e485c72215483e0c3802a88db477423684130b5111b623686e71da9104e209852ea3e7063499f4f35aa263cd465251dd8e461c9c2d451d18f2e55b28e7c55b0ab2355a8d8c6632aa546862af855b0ab235e42868d6aa32b01149b95191808e12c48f74ea19be63a84728511f832e21b488ec8a30a9d442e31185a8a1eb00ec82c840b90ce0f4a04dc55f0ab6026c30e840a9d6f0a5475b501fa0e2407c83c4ea1852a3a82877c55b0aba1354877840d1a9943be2af855d1a6941662af855b20b1433624c849f1e3541e62ad855920f142162ad855d0d3211623bec55b0aba1a6424490850efa1162842c55b0ab21cc4244854ca0f31cc42a650718abe156c30b8402a0cb157c2ae9474a0b3024c202503d832e116c3be854ea077065c2a7445b8ab6157407a845aa043101480fc85b113d40763d39456a027157c806c5591a71402e0e084eaa007014c1f34ff78c2e1022269ced9272e134a79bc1ef1e6d0c5e36c8773062e084415c490583ca01d44824fe780d23f9a7e6d085052a0a247e64ff5a39e08c27cbcf97060a0bec81d4fe59f560bec7f24fe78bd60fda7e0c6eb09dd3ef61e5846725593ee61bb92249f2f402c17e909e9efb19948fe8f1f9e3e0ad27aec5970b1e18327add37f05d93d66a9286c50d7e3522547cbcf00ea2d72536cf5914da1b0c5474f598d8a1afc5354f5786ee0e4a7a8d23b23f91ab635686a90efd3d16373877f0d5a13c279ec48921713ce624690cc9e3f03141424f11a3ea177c152806923f93bf62f0822e9deb1a8c350877e9de309849504ad583d61e3c56a83b0833f077c056819e9dcf1c841c04ee383be4f2276ec12902564ab2768c1eb05a60eba765c0bb25b5084e32e821311cd3b1e2e086069d77195c3414e8383d63a0a744c6df09fe1c1a741d30b01c9397e16d8b549c9b050427f8ee29c8b4ba45aa4e1f8f22561a6f8c7570d0936d61aa92269b5707c40d44c7b89c6019c1fc425180360fda122d17f230a124c8ab423798f608dc128824520d136a61f989771b4f179c3bf4da39b92181a6cacd090c1d364e32b86591929360e9d782b90cde25da6bed43d00564ab402e82b8849308d412490f49adf07ac60c4d5387920f142114d318b1a47ba33ec4c50cfa12fa696c1eb075d203e32c8683101e0aa2695c55f073a1974a3382a89a534c2c0714d258b321b4a686c5c7296e193a684c26719ff17843034cef8b32181a5a9c2d316a533ae429855499cf4fbc6984ce38b3a5622665c599054930866109151230a12948184cc98b1a165c3274c7ba28631ec8444cc7a2a245c424790308fdf077c05687ee907b188432741ad835a06ac41e436b908a2104416883306d60c52661c76d0ec21a52660c76d0ec22eec34a4cbb829e09749038c87293932e615f82750f26196465c82a7035e06d49e24cb9902248e441a884106da06ac9864cb7a6fa4e0443c88169777180c3029232809b01345dd4cb58f264ccc1d54cb184c2183a657ce33038647f263bc3c718ed32b67ef828f221132ae0f7930699530b0c973488d8a722232636c46118d930be3148c2e97d316fc5f44b7d8c662df255bc1e5156d329e373956e994b0d0c7f34c938cba4d02648c6291d0511be373846e991f1c7c9904c8b8dde4bc2643c5eb289531fe39393e4978f017ca594b7b96f63b6211bd0ef046e425a12bc5e504ad1a1e3438bc698fb357c6ac853d180131ee11d90e898ef178c2d44c75968e1bec37f918898df004c00d80868eeb31bc3ba897098df31bc4b484ff14e131be28384fb100531b68ee8c291f7a0a3c7f04c6b802a00740434c6992060d0424d848120b5318e1478fda98c31db43b984f11883072429948a18a9a214e4508852987f387c4274c21984240dc24f90269843128c250915697072e0c6104c358f1639fa619c0c101d92f5e2f2822a84b7096c5eb4c31988e31641aa8b6c91b323645aa4c2f8bca3aea616cf692286091c8744c2b9f023d6c11d8f4c9853)))) (q (q (ReplayFast.packedGroup 6 0x413227cc4f3231a25e427c518d89e64634a79924509f146364b584ff150d43b628190eca2cb1e2474149d58cae196452b93e513a913e64af84f9145929ae5358a62a1db14044b9501d85b60b2c06a89ce9f8f4f944e6496394d6258a6a9ca2f09fa257a52cc65914b131a608d898698c70b4c0569394985330a47e38295220930a61448c62839f073c3bf49a7808216fc96a8e8a93374824297423b934e03544e2823b05820b0c4cd49a784760b4c16a899b9262112c51f4947a03a213a11dd093047644fc1e49165079645bc2d2802905e644b41788363185108ee7b8823b079245941e5916f13361ad44d3912d05f2251c4f282e118532c5428e9178928f0cc41e383cb1e660d645178a431432251c4af49a78662169401482ef06320d641358a431432257c2f781e71611266e1e5916f078a453c8bf848d097a28b211dc593134e424c11d825321da4a848bd47bd8b6e235211ad18d046a561203cc7bd00f1085e2ec821693070f141e58341235a25be82f848f237d08f63198c28846f08f411b477989e631a206ac77901aa354c4b7497f9306266c0a1897e92df11244b747799aa6035450c93ef070a00942d0828526121de4060934f0f363bb40fb83a50052166c0c781db1e52097c90e4d5381aa28641c480250b420e0c14292ff1aa5490e3c580b50cae0b642fc9242a5af0c8411752c58ee60ad27fdc14109fa4d5a58ac3c9079627fc8f98a32951b4b5c0e341d993e23ccc53940d59262286406a838903b129b65368a870f222a32536c78b0f1a2a0a0ecc805258a42bc536924509e6354c3728331074a169401285a10cca111c3cf8383050a1cb47fd91f70c6607643bf86d914962c545048a872653050c4f84b1583da39a458a8a7ca58b42bc40283a50b4a007c01285a10b36354c332879f07060a143968f7d23ee08bc19092c4a48b16942c983c507961b3c25e50af83e638cc6a950a583ca49127fdd2b904c23df2536c3890b4a164c36680250b420f141e484230c9e111c1c187370a3229b41428fcd16b1035606a8a1892f300a41e2801707964fea06ac98701aa269c4bc93e51ff6111c1678a4b145228dc05693289ff725e46a9cd530b26168432749058f1617e44824fe5a1be429417b90ae936b3f947fd497981aa354c9f7864b0b4a00a43a38eff136a25e2897d12f230a0bec84a49b5815a282c16789b494173f8c7e782fb1f3925e61e483cb12f23aac4c7820b212a423c28e909093eb195c5a14995859e02b41058f9c81ab0f141e48423282e1b949f280d5088e192c4b7c5a50052164c1e28017079604b436784c30a3228b44c38a370ece257a06ac0290b26168400b89f514b22654327855f070a04b44b78a0b280e04fc08d833701a9505e37286730b4a00a42c980250b42005c6a9864f05de04b41c2828505ae501c4c1897f05c243ec7e7828f210d501e2d2802905de02b47e78f9d05f23e329fed3fd0a96152453153fd931215144c953fb825a12fa9f7c3c90796536a9f2c66f078e0f24066843aa7c346f48d5848d238920160c1880494d7141c53553c9819a47529e2c9eb1e6629729dfcbb323fe043409b53bbaaea1a529d6c6bf1f994e5ea8b8b96a6b310fc7f3506da0da017c9ac9397011136be9448daf05714eae3bf852b24cd4e8e2e3937aa72f11047f35359a51236bc15c80c1011141b68368088a4cf1ab423c442d886e10b2836c05f27da321c836938924ce11141fb859705061182933d267190e41b42229388a4cf4fb49e08c8720da53e41b08c8b06763e7a836c0ab073e41b493385e7274541b69ac80ab20da49249cb5359a7da41b464393591f2d4ea62f386ef28e1499ea8c93a924ce16349d153a98b2e4e8e2208eaea4cf499c225864ea4cf1e6c9335359852a0a2c14c935921c14e5ea1f8c5697970b0c5e552a383c614f4951506d8c1e111476642498a92078c506423d849208f48365359a782419c12090809f6f017c9f94f979f2e08d49ac4f979f6e09347cc4b6b9f2e2daa9c7c61f0c421dfa9c4cc4b085240fe055933ea01f417c80782fb207d4e0e15593891aed4dee93585a90c4a47da5b1d33d024a2d8a9bcc9c905a22e3a85fc61f0c4a4c22673c58f292519a67dc83b50efd09f613e866926112fa6352847897cb2f945f490bf0b5a42f2641c33719052d4e67393ef16a54dce377835ea6d7414c24a9050a1f30f3c2ea94e6a1c34384120824d20e54386870823521f14d8615c91fd00ee55729a0c62526814d661208faca6a300fc1e951a38b7616c48d1534d807642c62d885d51d5141b6124906d048242c2124c24d04914d1685886f721694d066bb8281013a0ae299fc0c105714cde0f1853d0ae92b8e0f68ae2a66b192c999c79725714cbe3779378a64744d417c90369c3338646f64b6b96d6430298ad18b1fc60a4c886530d8f3215f2985c0eb24194c1e2178fe6a5e716642c88606a5e310bc1fb52e984320ae2973c13f293e329257dcafb2421497e92f86cea5cb127c729404d809a3bd2970c56527054b6e2cc85910c19308623e813118414b2e16d8c189be3053c377921108d70cbc10c8360835f061c235853081cf040c09940e181c206bc073489b8f16211442388e511a637c438345298aea226c29452c984163d0295dc2c10166038a958cfe704b94abe17e909aa553332493252818f3e) (q (ReplayFast.packedGroup 6 0x20143f18a4302ca0d4c530853b03b2050c4f5435394861f8c3c18713025e1af42a2873508a623ea171c2e314b2271a16dc7e314864ca40ecca430fc61e0c389839902ca04bc1e383cb1e66262c0ec82db14c629840bc8427149a114c41d8849117619744e680d5113a0d4c1b68331135209cc9da4453915e15ba213c12f27ca110421f89cd126e299470f8659251907661e383cb1e66262c52187e30f061c4c2d2859302ca0094366839907921af43a98a7303b229ec2938453107e46ec8db88bb084e275452b843f15051d4e3f18a430d7a0f1c1e58f33061e1e0c389880314de05e4587873503de23c406a883326be1d4a401c98b0fc6290c44686df0d7a1e0c3898b0f0e6a07b40f788f1127a0354a20844113a21974529401f8892007a3f1c025149519de799850e847700940c88363072500969f78025089219dc00fc165025e007c00b8515047519de012839914661c6433b844702f2156c52183c707963ccc4af8a3f126227943c58657016a4292379c43d145119de514843d00490ebe1aa81e71cbd0b6e5218165078e0f2c379415985b62362012ca4302b200941d78a7a8a0b1dcc27843af8f1a10fc52983af089624f21d7c12f2b0e229c459923910963b4406a89d104ea0b049be42a3915a1f2c95d402582b228dc0b28a2d0c960d8c0b280250b4214e41428519025e446c86982912385056651f8a6d02ca05645308a7b025e0a8c4c781e30a8e4a6c454923524ad0a8e6a982d5025e2b4c459884b03de0eba0acca3714da290c0b2812f02b224c422082a30cae196452689c7111a14e406a8959067e4aac07b88ab0cee3b4a151ca6d148605941e383cb0a0a0a8c379c6df0dc24f12151c7190ab60e6409788b70546229c4c48ad31aa5141653687190ab60e64521812f111a14e42b788a7116e1b640b285191b1e28ba0acc1790e32156c1cc8a4302ca04bc0f68e1f114e141436f81590de514160978e1f114e156c5218165078e0f2c2828a5d1e6627ac37086f3916e195c32c8fc7149914160978e1f114e156c29c8505203a1bcc37088b70cae196452893e5139d1bce0978e1f114e07b440f88b725ea1bcc920830901aa1d4a282c12f1c3e22cc45381ed078e0f2c282881f116e1b6427881390fc602cc05a8802903f195c32c880392b24f943a94505825e387c45381ed0dc222dc32c89c501aa0cfc92042e38cae19744eb420d878e0f2c36f86e10a0905960b28a4282ab046c0aa416585c628dc0b2895f239622ac47283c707963ccc3c6812f078a279409f83430b360454370820c8f6f04bc38186e113c901ee03d8ad28b3707a4782416585c604bc4a685a10b3605942c985a510060b8c51b812f078a0f2c03691cb11561f7428b84bf022a0d3c0b342e382ca0b8c3cc8a2f078e0f2c286900b0af91c163c688268477020c11d420f8f363bb20b2c95f02ca286436f814103ce1e3c1a7812f078a0f2c1d68db3108a0454472820d8f6e1c0a0b2c2e3071231a40b281dd130d05961a78141002e00a4096847d025e0f141e581650fb21f6c3f0888b104623a4a128e4d09861ad473f87050f16207c186820f0416083418583c5079252b446088c510fa215c74583d52095207e2e983c520a240442d8804107aa21443d5820b0bf91ede35a84c285c70b8c52546dda21e0bec89046db9f3e27e21ddd0fd21120a448a2430983da39e2171c9ed143224742c985a50d9e04bc171897327d2211442487dd115e0eec4cb8309100a2a1c53e853b25550eee01483c5002e0f2c0c88918861304bc1e283cb0f6e130c286811514ee050444942e38f1204bc1718309248e23ac425889d1da2258c4b543098b4a164c2d0859b078e0f2c36f86e110063ccc4ab42e38d7e1e2409783bb078a0f2c9f481e7298e211442083090ea21b6c36e86e10fba2094419863716fa130c08a8893061a0c2c0d9813b03fe0a442c5836d103e0b8a4f6c5a50b261b3c01483c5002e0f2c4f6891893f343f4844828f1fa127b64f690ae93e3193c63649ed804a16841d380d5050649141da8c6d0b4a164c36785a1100a0e0c39681f3074e03541cf801f004a0f141e5864f088e10fc26181a50d12112c28b80cf0aca076c26f877e93d31dcc21d41d9878e0f2c36f86e103b127061088eca931715742ad8a6e92c7112448a4959878e0f2c4f48f3314a1253628b823a8ea70f1c1e589c11e66273a282ca6f1e6627b218ac12f0ea631140f4894c825f00a41e28017079613cc282831512c612fc08a812d079613cc1e28505062a258c25f812f24890c568768504825f13cc09783c707963ccc01483c5002e04cc25e83870d6a0c541c48b9c862b13cc1e383cb025e13ac6c781390db23ccc4ac89f9141e0b84831831492b3141427983c7079604bc27581391e66141c4ab8d9112b1141627983c7079604bc27581c11b1e1d8c2be81391e6600a41e2801712d62a1c4f88505068629ac25e84bf0d6a04544c58a8b025a0e1c5048d9185c2418c6e34d53871228624c5c3cb078a13cc09783c709d607046c787630afa25ac543850514d612f42d285931b21121624291a689f3195c965412f89e616942c985a10b36354c27c880314e604bca79924514ee141452e412f89e600a41e2801707964fec6a984f9131616842cd85930b4a200c01483c5002e0f2c52e812f023a4734828897988fe) (ReplayFast.packedGroup 6 0x1e5472d93bd10921f34452802f108248e443c92fd167619749c08c9326fa3b2c04983110a42084e10988708623014c1e093bd10961e540f685590e1a02cc1ce81fd117e132c8ce886510be0034435946f02ea203418889e291f71c3450d8a25070e27ec13a8cb726fa0ff44088c8f106a4cc450e45238a4628d450a870d0412081459d93bd25fa2124420853b0f9a21e491c88a510e2279c997896109fa293a438c70d040a081c9c08c9326fa3b2ca3788710f72085c47d874d8d1e31b2291c70d073a253450f8a550f12157c32e8e5b1a5a2124420884310f248e446e938126fa29ac503874d05c61c2c53c8293116e35c4291831094d751043708a84929b1c343c3894d16764ef497e8e5b1092210429d87cd10f248e4452802f144e084e9c08c9326fa3b2c109946f10e221a43e0885d292a13f48ce494d83da1c3450d894d13f60b8c50e942d1cd2229c45692390f964df41499392929b0d8c397838c928b0afc51d8a650e1a07cc3cf894d245e0cc41ac82c1127e244c4a29055124516867ce85a11f9d29962238a3a94c732a449341c5839a07140d446d58b8e1b52530c1831b5529762e0864e94b3019c6c547ef8a861fba52bc0ad14a70b4c73b4a51934a06a2526c1f11497275c0d44a43814618bc1414a3f819600aa51bc1b902d128ce0f68b0e946314ec629452982e2078c29446e789d2097437382ee945f03d422f406b80d600aa1bfc9ed06fe063a516cafb1fce322a514c50d0afa07049634a23808e041c25881329443410410b4a198d4a12bc93d45e38bc6369a507c349160e237a00bc01726f5282600b93a293ff005c93849f9802e442a236c01708d9105e00b841693db005c8ee4831802e20c24f5c017241d279600b8d7c93c3005c66049d9802e3b724ebc0172715275600b8bba93a3005c57249cf802e288a4e6c0172719254e00b8952938f005c4ec4667802e199a4e2c0172871270e00b94309353005c9f149a7802e49aa4d2c0172749265e00b92b49327005c94f4907802e241a4c7c0172479262e00b92329313005c8f24987802e479a36bc0170dad00ae00b802a8b53005c2d44983905e20ac3f68823106a0664183828f06cd25fe88c8cc492e725cc8eb4297852a0a5c7f94973852a0a5c800496f979a0f524b5d2af210d258e1048205060a41aa498c70d142a28d46558a30839f07340e743ad892a0eb248dc487134d0b1601d83d0809b39bc0264213858a084a3ddc78f123514de3dd85369243169c490491d88ca24c248ac6e712390b962d38914830b0614172495f8cca4ba24acc5bb25c9093e2df824e92af07ac72f494d9bfa1c324a1c01705421c34956493d8f064bea49cc33924d124de1988c7492370d5448d45378c5214da490c6e9124124c62cc9564923b1664aa6416b86ae05aa48cc34f24a915fe352857e922b1ba47354903893a2fd247dcfcb17b91dee2f2877a91e307849aa48eb867a3c6245dc34f20a92276103888d8c9631b231fc5b70c7d18460bc8610858f1c3444682c705962882446c9430e19222e283830883b31e440ec4885803a081400a8b04901b1564386839d041208143ca93bd109221040de880d116d20fe13a89fc857f1c3415f82c1125520ee41f8549107520fe4c6853b132120ee2a18a788623210491c8849073a02cc0f588e7062206f2406c6d91019209e540825a903f16542ce8609103d1dd61048205265e169c2ca85a30b3a1dd240fc20504b520161038c6c9007132c49c47e3840a081c90247b79dce0e2a3bcc0b51d051d4e32b88d88e9b08241038df48e6b4cbc28a470f8b4e165436744f983d613e2386c9c30e0b1d34a1e8205040e481400e8595040a0054aa980830de7096c13589a48b4b18cc63645a185f206622c9c11b00ea059a2b9d23510860ea2194c329064e1d8c91d456f8f0a18ec399454183ca01d40b142e3831a0b8a293c78f1d05120e0fa81a888ff06041c644538a0e252a172c2e50701109e26a93ae8797195c11d43c9848e094c83743c78d121a4477a43c59ac62ffc2a18d5686830d04481877912dd0eb624c8483234d0d4e24a849308fe46a219fc5410a96151c6d2431583c607840ef8b1885c70824103872b070108ee3c98de2841b079c722889283b307b473d416581660b04072407b8f2a01ea097c43b089d03561638eca80f31e1c2b940298d860d2456a401f806a01e200bc017130e04bc5218029146e007c58a8705115248d40f1816526aa28b200bc017003e0e1c4ff402992be112400b801f14860f141e4893113fe111c37981e5070e28fc32b80b5130e1e2c21182d7015a18cc92640179496005c06a853f003e2c5200bc0d514861af406a85a50b2605943668029078a005c1e58133252d04d6387870d0ff103560b28a2c804b1b8419f8702803f0594516802503b204d422483c70796007c79984470b4a16841b188050e5a158452187e30f061c4c1cc86bd041a035450c839f0f4210f417188850efe1b6411d82db86624a6211dc7b711c222dc2ad8a32841b1c4c1d389e1041a07ac0f38914841b1af43c1812f075a48ac422853f11ca0834aa541359486059411d89890b4a164c01286cd06c604bc0148017078e0f2c09a898312fe3ccc28a41d98fc61c4c11d8a4302ca07644c9898927fa1af418a41d98fc6059440281d914c629ec29f82da83b3))) (q (ReplayFast.packedGroup 6 0x147c52c45e38a3e178a487c51f14a10f1e28f83c6921b147c7ad490b8a3e4e0a47fc51f271d23ee28f93aa91eb147c93346698a3e19a22ffc51f0bfd039e28f80e6833b147c0ce466d8a3e19b237ec51f0df923c628f8f4491db147c47a48cb8a3e368a452c51f1ea11ab628f86ac913b147c77a488d8a3e36a2445c51f1fe9221628f8a7490e3147c6e448658a3e3952430c51f26fd217e28f93c6907f147c9f3483b8a3e4fd241cc51f1349209e28f926c9033147c8f048178a3e23b240ac51f24fd204628f9222901b147c8fc41038a3e040a3bfc51f0efd076e28f81da90070cc464c8ddd17b11fd63c195328ae707842b988f08fcf147c3568ee08f8b147c52c83f68eeb147c102873b0e82191493f85a88ebf18941408a43262d18262cc86088e331eaca5646098b2218222b2c5c70ac91c3e01082848dcf2a9c55184fb15551b1e00793ce83ab216c43e81d48d8313241b4886128a11aee5d28ba70a762eb21a2c345172d1a6e021812c8d071dbc6ad45658c4a1d1c327456184162e3a28fc5610aca5404492851e8c7b064470e423f9fee002411f463788fa0f3a2ebc517098116865638abf0a762b022bfc85b28dd14a605a86570c765222291c1ef09f61b7c5074521966a15145a544cb8282166a234c1e9069e0252200c6430c9216a21dcc39f0f3e1ab21b6cc8704b90d8e69c8d3d0a0e2e7a188c26901110b8e373814909d50afe2e1869684ef1bdc1e7885510a2232c3d5890a847b24c44fe401d815a4c42006c00d087e0072013c30520710076497801d06da0afc01341fda65e0d7200ec23d003902e627f90c8803b02e41b682bf06c200741a782e2817302e4386800d03fa27cc4aa888b087a27ba0fec70d03fa25b400e835925321dd41848968803b007410280150102209c4a741fd81720db415f80230e1a082400e81fd040a081c00a834f05c60d640408a810622096c1b189b3121e426c83b90970d721b0413b85f10fea38ba1b6c2c10e1902e638682c101720ce419b897081730c3c15f801d002a0b8c1af80830171008e10482050045009e10480270b2a168c103801506c6426c83b908705fa1a6c802813308fa3e74149909908422f8484583cf10aa232c363872f0c9d0d8e1b1910d051e3f8a1b1c2fb21f60a3c7e743118412048a171c2090597451c84482fb224d0b1e3a38c6c857f1c3c3a38804847b16542ce86071109084e82e91cd20a105ce0f680e282473d043f38f668047439c83482fb21e50036011800d0ad219cc22740238046003433980ef8b2a168c10389f081731654102859d00af181c13540238046015c1c4898480af015c01189850e5e1c3400682cb0cb2081c47d85a51add015e011800d0ce61c3448b893300ae25241c48387058e23ec4938275197232dc385871907fa4c8449d40578ce602e4163805681731c341c18a6280af1c3432c892b0c7630640f3891280471c34150800d0ce6274c011801d019e015c05c8933127e249c0b785610e1a19641618ca904ea252465b937d0f320ff44089239106a2104466836d261e1d2c385871912561a0c49d839f03f218cc297877f07c61d2426b857e8173003402b81df0e1a02cc16580ad01c61f1491c9253107e1c3204cd03720460bec8024057801a015c04c81df0e1a0b2c17180ad25761f1c91a80b914fe05c40cc811b12e902e610482071dce05b42d040998ce61c341038949070a0b1c495823d1cb9015e00682e30e1a196402b82cb01664f2a02bc7850e1a24ec38885430c76494447f400d80ae02640068a650172048c4c281ed0e1a03bc16080ad25761f2c45688471c124ef451289fb0e4211a2091c70d0166264450f8a570f1e2a1205cc05701320034532870d0172281c4c880ad05c60e140ef92bb14f22a243e381711076046691a819e817300343868057013228ec10381ed0172260416082e3070a26344cc823d1cd102e60f6879f0e1a009c07780ad25761f143e387cb10e648d44568e09023228045088a0527021c7c1fe80b90a8e14bc50184630c96485c50c842281731c7ca0a80b882330b8c1c28a7e81df07b438680ad151a4aea02bc099001a2994386839d122e24cc486893f124e078c2af80bb0cba0b8c49d81710a7a03bc1c289491c121e1c7348711077227dc4538529254618f431b88b70d76258c20081230232175c02b40ef857e4bf44954099801a28ec1b1889d072500361888389148e0c441c1894514762994386839d041207f41028521001a29544888a070cba09d49be8811106a543c17089ef265e29c44b48099150900361c189fd144e1c34006881713450036386865d0e261e1c0f6855901660e7445787cd10f203bcac39393247e4e04649802f00a600340b984cb117e20641094173a33a0fac2eb8d2a801b0f04049870d03fa219442f800d10d605cca37883926bd1486386839d04120814499893f124e157c32e87870e2609d49be8817102220544578879106a1d7c649950f26be0b840d589230aee4cbc4014311928a28ec532870d062224cc49f892b0abe19743ca8b3b277a4bf4424884110f24e0464983fd0a4225242a2853b126a24ec0c182e30a62249c2318803288114863868387191e249c655893a86231c3429188fb06222a2452a8387140e09d465b937d07fa20446478835266229e2188c2070622223452d43118e1a) (q (ReplayFast.packedGroup 6 0xed41d980ab1582013456191f7107a2a340ed894d070a1cfc1c48d7724e624343bf85350022008436c8067025a47547958a2b16d6259c6cb8aa70ba62a024a6d2c107660e948fb8a8d03b60ed430d841d07c6113c8ea806718f62534334897106ee4962561cac101564b041d281cb019a0aac20e8fcd0d7e29941c2873f07124bbc3bf86d9154e336c5d48c0116522bbc67b4aa785ae1e2c57a8b1f164a2a9c581404d809a4972560cb2b05ae359241ec3b3076a0a8438683a523ee18945468a4f03b62afc26f84d90cd21dfc13c80a30e7e20f42989258957f076c28a85ff02a220ec2614ab389be145a555cafd15523c345a64aa78cae4fc2551c2a10e1a0e94142898715152a861d9947b04f206a41c94a9190be069c0d28a5a951b0dd40508d7695170dd40ed4a8984e22a1e1358219243a0d72394c72905ae2a1699e8b6317412a0e39f87450efd2a0612c8a1e94ff136c3bf496980a2080a033c06712d129f6645851694f70fd475784dd2336076a53cc6d71386029253bcab305a62e2a53ac0ad17dd29ce2f492d694e31e5c537c0ab0d2929b61088e6f10c20c8c47f85a894b3056c5af42cd859a29624f2c01b13c929ae02f8fe71b5d021610b80852511299659682d71acd293e1d285c71412293c3274a63883a10ea042c263042e41b40424a5b82a2076a166c2cd059e2c424fdc6470f2e0f1c39d89fa94b3311c1698ace94ab351c16a8d1094a3170467f4a4f8e822272523c5d3143d1efe02085b3295a23143df8857292a04844774a2781564c22512c47d28b1287e2d88ea8943b10fc1f94a1b846209aa50cd20d278128561a3834f28c928465618d1a940b205411849fb902a16a24f9d20d04e125ae082802a924324945c1487f90fe25aa394c7290242049454847299542046c55e45d983e206040d445d793161d22193c2ff0606426a189c9ed13c5085e0af84210bb20cc418982170b8a112c1938e33241a070c2eb87291bae0e14367859c8e5317142ec8331121210840af86030896003419385d71326106c2d48e3303e618c438e87290725175e0af85d906620c9c71981c1042e04543cf9445088e0e7c766868b0772227447885d6864f0c4c0af844b008a27cc18985d9121210840af844b001a180c19885c5008a106c345920d01062e7402d8d85064e24843b585a90c620dbc13f48db93f6426a0afc8db0626057c21085d9066211245ce8c8b1303145c4aac92523b1236e0af85c50bb20cc4189804511b62e720afc9550bb225ec21089090626085c7669445140a284403e933f083603a40af84b50b3b0bfc18191d682bf1714303859d288a011408a8a4d073e21c41db83312532165c4c0828327aa47640af8b5f05fe3eac86e9094930317143038599142a16742cc883b0056260405281c91f81285608a85c50d9e1302508c5d90662283e94c844e940f27ac2994a058bb20cc421087611dda4834500cfb918d925562ec833125321e6c776844e92131764198808912aa0c4c022890892ab4a04307490992aa1774484833a93df27b429749af90fa3a2a46dc8db00b6020a4d2d2991739236e19685dd0c0d17662ec888784ca26923b8c7710a6921fe18293228f73543436d45d9884216d674d85b528163f422dac295099350348a24459a16a0a547f84217842e17644d282650842502a10bc421288a280425d85d912e60c0410b436998da27bc9394217842e1764210841b1f4a0a648654217a88a280425884b7134a098c23e8ecd140a085c7d48fab1f323e9c7d184c90a3a1a641b4421794022814a2284b1096e17644d28263046611f4766842121ba085c86290c721861bec30b86991ba6236ca584217842e0a6486742178d32085c86b906f0c2e16d44d742178d32147404984c908b20bdc44388810f7221aca378ff7210641cc8548217061e0dbc533436988b221fc42e8368940b511425d85d9084225ca500c5d9084226de4db8a008b131624309845f0a361062501c98709d5280680a82991f1527f63129376931b225c28445d9a88a3b344d282650836108413189f1097611f44c689fd20d24014258858b0bb242324fec30113f5263623e9025096226324fdcfe30536462a4fbc3bf0786456a4c6d13921d2451410085d9228e26348a049f193e240124f9d1fd00b2020a4f8cf8d053640d24f7d4332a19279e43082ee93c718ac20c452d8a5a073a4d9c9ed0a6926964c2808893334c5c1c74991a12640bc17c912c931b44ec11f913c930b112c30748b58c2e52c22c5d09b211e426483490952122080411f43c1a3fe4c5ca82423f8b6a185c1e0851d0d3222d42c5886b0f6208fa4c0c9c3005611ec4f58415014925d6807830505f2464a4b8c4150a6125b62a4853b17f902162e2896d008a106c220843b019602124b6c6632aa925a627393a092c7472c9148db492c307c441f441388c6104a4aac5c50c19248e491824b049a3e224a7c36f23fd25363bf89111d492526032806103b5251608886b1299524fe2d791ec8bf716c42e9945505a217ea49dc043101924d61059096926733641a18ba6926324c4499905b093e4132499c4870912414a498cb6120c124be4c3812b1b6d24ae1cf8321063e19a4493c0a103b5248e84d918904a63de248bc1db13ae2032489c6cd0a3e1a84351868b0d261dfa28fccef0d990ee628f83b89223) (ReplayFast.packedGroup 6 0x1c341d284430f2e3b9c95c8861132d110e0d18067240a110c96f8061018a070c0e592ff05421c341d287bf0729110e03381a308864812310c62104371c942d4406783464cd403381a30cca086c37292490c4a2c14572821b00ce09e40d1866513ca4924210844715a6112c5b349e5801e27925b3c0830086497c2628b6295a72b4c0d14b639eb21cdc7fc4b1f9ac628ce5198d6895cb068c332821b2492019c57286250dca2c167be8d77043a38fc9858e3295cb068c332821b249218943cf844705421c341d283770efe145c3248ad5a5c21bac2d44ad38cca19249244a33975a22ec66f47ef8f061fba4bad00f12ea428c86c421b871a0dd413c83951466019c0d182a10e1a0e9410d91fd038603243dfc0830026243a10dc38d06ea0e54519806700da068c10e8219043638fc0418043008a2b4c24181a3160e19243f28b9d0c6613cc3df82d3172e345c68e8d1b246e3332569c4470a322e7439b8ad4958f167c1424a338896068a234c5190e6e47621a0c34108d22c1426244698a3223d45d084eb1a923d646a284691a810d0623e851911ea0d024ffc1ed14661d445b347bf964e2a745888b2b24f22bd2033c1a30cca0a8438683a504d609c410e821904361ffc924879f0766019c4ff8ad280cf068c33287ff24922a3413582ab04e20ecc312821b0432019c1c18d77158e004401081a90706068c332924908420e9413883b303b609ac108879f009a111c08a81330f7e1dfc5598ae48f7f0e940d1866504d608643cf9249084209c41d981db0422013422383310f7e12f41dc84630e591efe09c84f30f7e23ae67a8cd91ac6050c6b047bf8f7e2eac6b487870b351efe3c6859b175a2e4c0a18b8c80cf068c33287ff2492108454683a504d60aac13883b303b608443cf804d088e086c10c821d0ce608cc58f83930efe019c55987bf098a199492483a50f3e040c32488ea967b2ae45968a9d13562caa3dfc1310e6e3d648d691b921b23e0c82f87bf238d2b4e1c28ad3132d148629085390a762cf2506c54514192d8628b91d8957f15ec2868abe969b14542bd84df03b52c7e39f8f56961f1ab42614ac1a6121d94776494d86720d244a64aa1907649ea544ca890942128c8cc4a89a32e12948cf4a2b893e411a4f5c4a5094646aa4b2c49b093a125c8d746e98bc60fda14bc6ed0dd216a20d1c1a315122c3c14b940b10131b9475346e7a9061b9a14bca89034602ac404829704be4a2408f8083008626dc227848311c30dfc08d8c0105ae2ae214bcb0f1512068c14b91d915820dfc28383e3222250621bfca9d05ae2ea214bcb0f0dca2a244f6826b03461184155821d161e02ac40483b30dca2a241d28729052e12d44b9837f11c200840508a5a91c30ed47dc87490b9b2b0435f8a6486ff1ca423080ab07660e94286837f014602840ed933b23aa113a1bfc3b3076a3ee4334874909be2a2c1c9429783462a24587872908fa09ac23082ab0116399410e8211015620241d986e504662f9414b8ac112821c6437088e106fe01242e648e187660ed437283a511c200440108279014220344f3839303b64cec26f8a2b0e7a1dfa470c50d09e60ecc1da83310dca0e947dc866913d6137c26d810303b60dd44b28a2b0d6a23824f6c38307122b044a08a65028633dc16b8b0293d7135c26f81db06ea2c7c0c747e79e9e0a247b145cd87660ed437283a50b9a227437886690efe1cf455045cd85421c341d284c30b9a1ab43f3928b0bff27b44f5853486ff0a8438683a5240220342ff8103095a17340088375031e0dfc58fd2730a5d1ca63948131136d1c6602988ef2946214416b87188c5718ac3bf4b1986d2108a587d2c115132a240d18b0f0dca02ac99f821d1c7e2bbe577940a962b09e41c54297852e500a587ca89034602ac99f821d043238fc583cb9d28152386587870311c22c1c4148b8d28762e4a587c78b0f1a357a583c8e911c222bc41491cb28263362582c51709ae130a475c2a10e1a0e9413d83750b52076c970815085ab0b5466d88eb1a310b5616a8f0d19992b9627284bc95a74b845634a55a6820ad24b3c6250b51068e21081a2907b345c16a8d5e834720f4150870d0156068c9608ac10dca250419c896704d24a6410e8ae50c4a0aac52784590d7e29941c2920d1aed259e96086e5158202ac11983a50542097c1d99289023e0ad4413920d0cd235dc041836f070a010c6648a650c360fdc35f85910b8e1bc451584c729aa41d414a8fba9283250466d41a3815620f4036863305421c341d2933f018242fc984821d043238fc5278a8d14aa4a640fb8eed03b61e043b087450c9e10740d18aef15a641144b38af3975635a46b094811ab52b4e57784591eb204e4279851715a613647fe4aef95de337419b8baa95df0ce41a78b8c95a711645698bab1ad251a46b04ad38d7e358c2cd8bac94ab0a8438680ab018242fc52783a5173a500422c86c312ce1afc52a8aef0e8a2b4c25e90450d5a005a569c0ab15a52bbe6b382d51a392b9696e844e95ab42b414a8fea95a71cfc3a280c105421c341d2864d0892005c9708516958f0e941558a8d1aee076c561c02102a12a9e840828b1f59259e4b386ff0df63ffc8714a8198523ea4145907e92cf4d1414a8fed0dee3fc24a6caf305ae334241ec42104d6086c10c821d042209c41d28a892582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d9405247e181d20e4c49d89cf058613120d1c1a305120a547e243678a322d8a183c45906b2289a161c517029e076a0d5c7970d29058e026806d00ce1c2c4bf85cd10ee04fc16182e1194a20bc41587e1104620d40b1830703560d9a4f6c5c719ce193a0d6c9b702362f2c0d645a38c9a191414b428b913a4a4a120c9211f2e0934120828b20cd0dfe2d185950c9d0b5e03389ec853b285414e404d80ce0b5c1bf804d13db02ac9249536809b019c16b804d053d247e00c8ac28d8b3f3449086f90db503f690893ae809b09c448f835907660dfc03382d7001a111c21f841d0c961084344879f073e08cc339826b04223f9c58f804d13da20541248401151a0ee44308fcd0d8a03f24f6c37f123e1e7c03382d7001a1a241358211009a192c1ac84470c86108458f83b3046619cc4f685cf145a24847e685af0d8a17f44628857079e07560ea8289052a3f0a516c377050127b6321864b0c920e7c310840111160e4c14083b9034a3f342618f5892831ab493d4921954e0a2414a8fc8923f019c16b953688a707a422948e19a3a1afc68d42d788960dfa161c2c316160b0464442c385ae0b0c570436785120d9a43bd12315251f9e9c282d705862bc21bfc45900ce247c4798921123e11644f68067123e23cc22c892106fd1c2e9a582d705862a522e6ca2d14c90dfe033891f11e609c422c85cd123e019c753897f07661f9c98684f300ce23cc13582110e1625041bf88e128d91f9e48f806711e625fc135821110ed1736033891f11e61164490839300ce247c47984590fce1e840fc85cd155129969a5811b25d9173648f84590fce4a642e683928fcf019c48f897f0e161f9c53289ab06fd2aa622c839f00ce09ac230837506ee09222e6ccc908b20ed41d980ab00ce23cc1cf826b0422222c02683750b9a3f32549cafd05823202516c2d7058630e248fc06728a611641cf81f700ce256c5498383033a0e2407680bd017e11242208e3d144e0d64a778a2d1352143c3688f590326247a549c44900ce289ca29845900ce55443cd870b0fce2a4c1618ca31cc23282549cd65175226ac6b34a278892283603387e7141a35945d488bb19b528361618b7918f222ec650492186b209c243bc87715560b0465f8c811e1a2e1243bc2d705862bac54a8f0d15bd1f9e64e82c31abd1ed643b8b6e8e2b145c490470b97b60b0c600445980ce49821a0c76b06e60cba124c815111501dea5081c32a4e165c445406780ce092403b8a2701110b365c782cf0dcd092612483410e2a19943259248849301dc03382a10e1a0e9438a8665240a4bfc96f81cb0386031403082cd088e1e7c9248e330c6629cc3bf870b08b22b3c62d8c5503da09243f389a9179d1c56033871500ee289a22cc20b154e0964796828b1e7d0b4633282a10e1a0e9432087970c8e1cfc040c2970efd01de03387b520da0d0403b8a0d0156279404080c10572116438c899d23b2145c908836f15f5020605592491d7a02040088043136e0b441c18389050a2b746738a4f8d7e25ca168c2d102363aaa168ca4f059e0b4455449e58032279214ccf9705324382506c06700ee0d7c57749afa16a427417e900892eb315c62d8c59179e398462a492ba512033438c47b58682487403b80670156492438a4719876624aa22cc1f912564a621a0c0670885051e6238ef318a901de03b873f0e8a1894033864d028e0e146bb8019018a02ac150870d074a1dfc15c82970bd208ba0a3c0770c96019c21480c1028e0e1c6bb93ed1d21051e1c5836f00ee019c312864b0852112432687470e7e1d14150870d074a02ac9c4877f102a0a5c2d4899725c21b1c9bc851712e901de03b89af0cca019c0a381f3070638cc6bb9341018a24ac1af414780ee19244d7879f00ce199421f8421083a111c31282a10e1a0e941c98377262e1dfc14b835f1c6607040e193610422265c7f3804d00361b1c1a040778c3601dc6648147135e019c22c871903e60e0c6bb9341002200640628081045e24ac6ee4719859e0b44105861b0b8e2b747558ebd1552046c0ee834b0f061afc4d590171cfe44940988f9b1681116630d85c700ee2b7466483a5149e1c640f983831aee4d0400c80c5045e24ac75e86bf069e116238cc61b0b8e01dc56e83931d560ddc527811b03ba3af43c186bf13560d3c5068e7f0e321e843bf86ef0f69293e54982d716dd2836753835f08b1051e22580c126c20ab454683a5135e07dc0ed862500ce0a84386921d1992186c52792831e5217240a3814f2532145c9f68b63107213124d7c38d151a09e40338395135e112c16649af85421c341d28cc9085203040f8936101da25240ed822f028e243a4cec4f31339265e40a822e8fcf313c62d8a0d18a91c6656b82d718e1110e166844b284d03f62218aa7034616bca5680fd118242e485d909f135e42da171d21f05c507568e4907a81fb068c553899703aa1c6407e8f4a88870a2414a82fb1f7d075655381a30e3252b43f38f491e5a3d2c0ea88c083473e8c145907c80cf068c33284432492019c90282110f3e4b7c0268fcd088e08740e892dd05421c341d2864b080210847f383b911e2145c25e8f58932f3d0c8508719214d110e0d18443132e4ae43cb838c932f110c0d1864b07191efe25089308e4b24c425292968887068c0339205043a4b7c0e586650542) (ReplayFast.packedGroup 6 0x1360b1804d0512021212ac13f28d6504a0b1c1630109066e3468871254d057e1cf83b9113a130a089c1d123f60ae2045c0a11e1d0216042804d0c1e0b3423080ab053a044c1d28085009a111c234851701160d7c495814f0dde3c44334819b02b7028c211408b82260a74223804d059a145c04292db02be022404584612816095431b89b702b62db231bce33038647f40f986c71dfa383490842cd810a013430791d908c202ac14e8113010a013422382cd0c6e0d7c4958f1104b918de0af80850112022c8ec8447281609545c442cd82be0b32221cb3d164d0c1e9b98516853f498c8fe429d810a110a089c08502be0a7a042c307053a1e840268113074a1184055929904c20ae40628fb910e219a43728637010a057c41b88cb050a16441c186f10a1a1ca231bc307010a0f8c10d4307822602140af804d060e098416045fb84f60dbc2e6c297065d0c1e183808502be502c4048112860f044c042815f009a0c1c13182c0860f502c0af808516a6044c133821912990b06944844e853b021410dc15f2581044e0af808516360e7c08983b3076a118410d8389070a067413f81d1002220342e689b68437057c4bf80ab16360e7c02687e707d6293a089c15f010a25fc183870a810b111c14e804d0226098c8fe80c50386047c05589e502be0034042804d02260a7413192890c060994657940b23fa0a940af91d9133a29da042c08513521462042c29d009a044c042826304ca32bc9449205023e145c10d950d0845044e223829d074a013405586050c060b042fd826123fa4a2408f920503a203141528669022618dc28b84d7163118de23491d9124a329c9458422822711a40e8815f07b6250c31b84b7022518de23491d90c6e24922fdc29d05821b945774459974a1e3462e42c1853a0134301815f05821164130846123fa4a24152811f2512003428b85190226276443141138a32145c0e8800d119e250c7de811308de3ccc5b2445985820a740558517160e1bbc9db42c1853a013430182c104c247648fe9289124a0a9412e835c85834764160882f01150ca644e8b0e85a71bbc1ae42c182be2e5c1698a9c853b0134160826508c2502c14e804d04ca098c0af920d04fe0dbc1948458853b013416082652816057c14e42c1858220442238461105602ac2fd839f0f3e0e0c0f9877f156606723dac1f31c650b0622388110a2e13cc2308a431056022c055815f2a6e1ed41cf879f0efe2acc37784d710ae0ecc0ce838523e62c7c59e87870582036c64d930117b5218e1c5835d06de4cba42bc461105602ac0af940b04ce0a7422c94a10f3e4c9a408d1d9088e057c40887b50a0e22423dac15f0f6920f63778924905f0584a05445982be4f341608459069e320a22cc459170d18c631885a89023057c54e82c116f11ed659382c119390b5e16b82668bf754dc0afc44b02be17ea3b3c0a1050918de23384ea8bfb487c1b345fb8c1e01320eac78b0e0d057e02681d50156057c90e8263267d057e0ea804d08960e7c16a883703ee1184521952701da11040af8422889b16ec2df8b7d21c911162e1873d11950fae2e1889d0d9d0e464b2906085af1784445428985120b562e08ec719921d1439f88ca857b02f44d4429988922602120c4d91185075622481d484371464a768b9b026e0e420eac0ab0896500441e886324c24cfc10c821105a9074e2ef8fc0835b0e843bf88110435068e3bb81d309dd044e598811282c71a3c026405596da31545e78767189d0136026816300aa0222033ca8b0339015602a8163009a019c63793ed18d61184141827f0b2e0e841ba932b0532112c62587b503ee0e0c41c81ac80ab058c026906d00ce4fb49e0945300aa113454081a3001e2e244ce82290481068e540804d02c637a41208b8880ab058c026806727da4f0449082d7008a07542d8802d20da514ca7e9281066250fc0d185d300da113428b8519098e11f41ea884f10a21e9c3d583eb0bf617f402a82bd193a4fac5bc42d782c6019c026906d27da4f04a2994fd25020cc40fb839f088a50fc0d189210ba601b46f480870482012c413844d184e31345b6816d18aa10841ce80bb0abe07a40ea85b1295a230446287a710ae0fac26381410a224b0c23e8e5882c7058c16b8797105e013403386370d2a2834230463782c6192c16bc637105e0b5c0b1489191223282506d20d051918de033804d105e28640b189210ce608cc21081d50c6e068c02f8083087e00b475788778b9e287a31bc067009a20bca9b839f1432058c490842103aa16c4344879f0ce608cca5688c510ae0a2c7e686371eb10a26a318288905f112c0b14289905e0a24a48482f9c860a546ef482391fe193a0b1c16300ce445c4114307869e502a0b1c067060e058c94c926088b30ce45b9416382c62604183816308b207dc1cf8461105e0dbc9088a0c906b03a40ed482f80ce11841349477029e0672415c62d1459208e03393388fc30e8c1ae46c5870a0d721b3c72b2811058e0338367163625fc3f0874707120e149b2870b069e1b141ac81628fc3019c1b3804d241a4f043f0897f13da1b123f0c06706ce1f9c58d839f12fe02ac1da828b27590d9e033830706ce1d14a8e4367884227b40338cc9009a01f418382690462116494c82111cde53bc20e804d01d207dc03e806706ce1f844e683831352)) (q (ReplayFast.packedGroup 6 0x347468b853b1a29298618d837103b528363a0873b010127de39e887092e7112c81f8c4a9263163495e47bf85e25604476410982122b7a2f4c5e915063322392c4010cc217b22c4c7251262128c3df4299869e2db2004c04d001108de2e388ff0e76193a004d3ed0011021e5058a0d119d002614c8043010e017c6378133011231ac5308b8d046e12b44fb84b9177e11f434d81911bd203444b9860f068a3f448a1913921d244dc89e91470ba608048d1803b07a2283434c884f0012024c220887d0fee162489d423794c20a6404480431bd225cc3078345227e112411b8b8894c30a64637869b011203ac021808706c20e7c4c8c1a5104d2476819918905fa44c2462d31723fd1dd68148b8722c51bfe224846885330a640448f150532022463786ff0eea112439b8fdb22fa26441498bb306de44123bac5c70da61124353873713211bfe14c808908921cdc5ed429981121dd437f8fb708424fcc257944d00b613ac14c46ff98de1dd4044891d06be26ec37f88c5177611242208423068a145c1078ce7083229845cd8392918b31bc4dd835f12e62eec1a2820f13d91bfe6378775123a26ec4b9860f118a1bfa48ecc6f0eea022455384ab17ce112422084230a2e053c377887b178e24745db4be78eea2a9c25583a30112112422085170dde21ec5e38ea5123a2a0c9494aa78eea0224462844908822a9c5eec99d23b12a9e04480e914d653e44048bd3161523162e387470fc904360868109118a0bb23bac77506be2e423bac77518d63edc0448aa717220d845ed83e313392f6e817917f17b30c1484947758eea2dc25c8c32721124094182914696e3130c90f80988eeb131404483a301d603a422484c30a2e136423281db19da026237fc35f23b216d43ba86ff17b22dc419ac33517212f661a583371875142e84690910a16421a5e9c36f18d92e361cf869b03e62e325e6cba102362fe25e5c5e1267d2eee844902505f2449a53bc79b14ed2ede1fb8fe70b2e50bc20c8b9b05e118aeac0889c8c4f189c3154b8d834a243a5c5c4c5189d0ba6174832e806f00dc01f803b1f190c9e1939005060240da5c3c30521192c165828f32970b423c89582fb22d9026643f809891e34c4c4784039808200e25bec1c3087502061d1808096e74b7493993c896a701045a94aa7808a26245534b6f889224924d4c5470a8a301201ec03b135100e601c803d1f1d2dae02f8ea496cf1dcc3b686b30ccd2d965218c6c892b121c8df4245848a12548a7849f22f1125624c849522a12d8e31b8a82968f16443274937926e2d1c8a186f7228d2d864d382b8806f3f4c01b902696a700ec7ce4345868a30c25a7c60f0bf2450a553c44914b528262d1832e81731e3c05c49eb97120a524b9c44b01111dd6819909705f244c227ec97311b513de3268774899713f426540b986aa02e2014c4f70051005e382801693c31c14504449d893a27aa03bc2ab00ed00963c780248fc71f8c4f04587809a161a483c705120d25c63578aa688271c9c209418b831625c2200c40108960032323c6470c82112c00685a8902b084440a4af783ba2bda5a0c04d1dc52ba64ae8ae88cd30e7c3344b3d87364b9a167c2cf1ce92cc60f38db2914b0e9445240df809a037a587c78b25c52c2e3778cba960f401480d828f1f192c169088227274d2bf6845915505363f4a4f8c04d13e10e46249839092cb2bf44b2936a95fb46ac8d684a3209d2bee813908b05f244a2318c44b001a18c21c8c49907212bc68ab908b060a409a577d3d71f0108d699282348f7f122c3df91a8852b3fac89f82952159247628b891d0a312bae28b8b311e652b961a78d2694830d241a38bb693b70d1c5d5495d9482276c4ae4ae189e62d3a56fc10d03b519fe33f8c2c95bb11945e341438286300a237c2eb08de0bb246fc78929f6237a56ac6ad13dd2b4ea3c826a9587261c2764631932618c244cc07f0dae261c41d84f082872fac602814317cd1c9694b8725113224c2555c5690325092e12590da906b03ac41a4aa995aa1dfa43fc11510fd29a653482ea954f0dcc1764a95929208b211ac23517a52a4e12c824d1e992a2e28b8519095a3cca4b0c39512c20e32540c89d28b129de38f877e879330ac1e490f704724352532c14126850eae3c783aa8f6f1edc1ca4a5b8a2e1bbc5bb4a4f89c612f240ace6f102925b66de896c945b4cbc6438f3292db321ca1783f28bb317641c6436d86da4cba1e2c3c512da301429e8d5c944f316c62a8549179d1dc60e6877094330dec9b24a15839202944c44a0d80762f3416248858a922fe215ec885057927964138a5a9007200ca0d49b7913a1b32478c8f11f8216a24d4c03f1f150d161a5834492ff1bac2f6447188e204da4a6d1131fd20a3c855492ba26e44ec8a09127227a246c84449219fc6426c147910c919f422c8ab82fb225123161d081da918701347e9908b051e43fa29cc539183516fe2df8239270d17f62fe9432912318b41404863988e2cec62a4857988e01ec62a482f809a379475a829b1c8d20461b08a7c90134ac499747e7924a26747f3932e8e53177437844a7850209fc2cb84a68c6f518c31b470b89861462346c7370a32118231bc04d1d0a4f746f24461809a2d62166c5b10b5a455214ec5cf0baa174c1fb90ea8513013498a4163809a0eea042c99d16c1) (q (ReplayFast.packedGroup 6 0x13457e46298c8227ea294c7850a510076026801c88a70d3c229439189e60e42238c70516c1061e0c3847088bf19ac4bf42af873e29da03bc637105d00160e58076800718a41574001806600bc01a8fa100da3cac7d68c5d09763ec42588fa70d3211f4001841b1f4a3eac28e845f0f62000400284211f5e08fc2c0886d081125ae104896a92cf081c4b34a3b801a112c51d4a7b80be29ea544cb4d0a3129e6551828294db01fc53c490b8042242a222c7430889057e3cf815e8bf7081c2fd49fb840a27ea11fc489047d27e61048a6c9227170c489465589fe2be22fac5c713f112162fa84851511194e32986550fed36f69b283850c3536d698b871f27aa35da6c1cd830b2249f253ac1c903a229d200bccc9168e005a6d9c3831aed36a609581290055369e50a832a893302ac52a8b1a84ef16bc24c827689cf139c0ed4da39b1e43ca157c2af2a4d365e9fb93c08eef1d8c3bb48c78ec6231a56ac10905d502960bf80a48ee316643b88ad48453477c9e482289b2333b40d44d8fa0320c148344d8ba2fe424c17d912c892345c481884912309362682e91c5092246f26c1d507030632ea59bc35d240e2492290c521166d35f684b82fb22611cd639a835c977b12b45de4991834e26426b8c5790f451ce60098f5e849f1ce412790c10b5e42f26b7c31d06e61dfa6b5c3a105d5354e22089311d5d2f665ec902e94ff1d8c53f93a09a87351c2fc8d489a8309ac1b04d2f876a1e8a695c62b24b9349e2c294789a47145ca76849492db4cbc4b64cfd897a2a7c23d4907840642422c2d2dd0b0903266c180c9019a0fd22c2c9071fce16342c24cef9be20d7211cd09b21e608e47bc480b8a1a202a1c0cc0f1ec10dc6310837105ce0e02031c063019d33962e089310c0d2a7e54f84c49247248c87194d71ea929a6a45890d056229a25a2c39f06b2222c1354b37966e2d4429f8b4499bb09641268f4e972b316c62c8c55172a2f3a66cce3d11152b4e1ac8ad292a30d644a84cd184b209347a34287907e0a1a667d14d22ae12248a84cc795521452109c213198e45bc243914e982f305c6a54ccba9e20d82662d08b22a6094c7b54cc18c561b4a4ccc999078932fe190835c997749f4a8385991365241e96e8fe7120e332c1594cb9a96a38ba65bcce70b9a0d72174d2c505d132260e581c30351320e12d826b18e92cd66b58b351a4613e46c44c3f9de634421b8c1c906e20cba58ec2b5120e0acc3b9876d1286041458e4bd79eb245fa1bed0952302094c7b942e9920e0acc0e882e91285073e18d831d06fa073c0ed4bb798b62cb45d68d3f176e359a114cc8704522f5c030843a96ab2d543bf4a3f818e28fa60ec8ff183a1dfa4bfc3ef12fd30e632c8cb4983f0044a2f4b55902a19c253ac0a5130d0df60ed837d092d26264c4832e9137226c5aa4739849e16f42d991b2892b5484298435386a629d424a43ad8e7239321a4c3490759125679e90c086a7437c79c90ba86930d4c24a849f069112561a984952359305e29d8d4289031d8c53f43ada7c20eb48d7848123812ff60c185309513307c29f8c16825f10740974a7f8ed61dcc5544a75893e121c86847778ed61dcc3bb8aa8821b0434177434989124692199ca7506920ccc6724a75999e0ce4693401d83da00723dec7bd25fa2ff24fbc9f725ed249e04e892694df549c0334a1f820a23b2508c49f0e620a8a0a3c447028d276e4ea911491f7135c47d47bd94ea2c421bdc37b187119fe52184228c7f28441a489da854718fc1eb414784ce0a64151868f028d0a8e33f8673143e013464141478f7a09bc33f8c890546051a515ca89208628ac82447bd8d161a4c644804d227e44dc74f90e9228a3f4428c85170f7a11f426392891e22381461f9138854729fc33f826f0f3e48bc0e191fd191219cc53782a3190744dc874934d22850a8e22582a294ff320c28b868b0f3e48bc0e191fd073e1ef6263804d02c620ac53f91371ed243a48a29139187e1ef2655c4d512fe100250fca1f1fd90a8e5b68c55159e316461390b305462b8a50ac1d11429287e7988fe9006a287c7da4b99838627640d44a1f8baa3fb450f8fe8919332ac4648b9899570d3c1a38d2e99371c841c54bc38bda06b2464c349178518fe464863e862718bc0518313155132662838d5a991313cc641c2670a71320636486cb0b5131e62e292a098d710cc06746e384ba1b8a62ec5c5289114e66358c5d0c6614e494c8447089210f44018c75959e311c62684f918ad31be1a286da98d73174634c68f0c1d317629c9299188b0d142da4c3b959e02b45e74c398c5a1cb261bcc570c76316a618c81515292dd65ba8fec98373f9c60d4c2d82120bba4dac4bb08451b764da8fe5051e1b72615c5df087530a644e93b29837322c1f98dbd0bce0cb260cc66f019a0aea5fecb27015a2ffa5fac77f0bc61bc25f5cf771e820a6c7974be7975218ec5d64bb780ea0794921498d90aa1bdc4c646e38dc613ba5aac1e716a927ae2a18b44866b0cd45db453985322f9c4f542998a720a6462c4be7809a33f25e3c73117592ede5b68337186d2e3617b908692f30304a93453986960d345d5449782120bc219ac34b069a0cd2242c33f0a8a14e2109d1cd0426125c4bc4213a39a12141094391872225925a3c59f168d2e1e68d85f91a312b7e29d8ba4954f) (ReplayFast.packedGroup 6 0x3ee0048538812f0d543c586df09fe196405981e5073a05042ae83af1c82211442488410fba223c0de88b702d2509404b852501f60d94037807302f5207e1aa889a8f231e449758b0e81ef357c07b8d188d1b0a0c3db423581de07dc00480ed243a02fc346881f025214541f18193046a2a4a40fc00903ee03b407780150896207a346c00903ee03b405f80bd243a03bc00a844b0d1a207e40f89c28d1b25ac56340ef802a07dc00480ed243a02f405f896b01de041c516868c81df00240fb80ed089604b44e1838901dd1a364ba8569022a0cc4225868d16da132c6284ac7820e28b6516835e92eb112462a468d8d1a1e4474b468d98e21e2c63943fb895a513a00ac01507f631b22b3c4ad02610fee56380150d1a07dc02180ed073e38f44ad8567243a011c008800f08960344a93819d29b22c4c12d8be5009a18dc5e98131070a0d7c23e897507f62c1c0914975873e010c71e81f7243a112c90092bf12620f8c54a825b12e92b1e1cf80431c7a07dc90e800f08960d640248ac7126248b45a24ac7a43a0e7c225879b0e7a2814222826a802b010c1cf844b002a0124504c74713d9005622586330d1a0e7c0218e3d03ee48741af801519924aa42248a9504b62e5200ac043243a0e7c71e81f712b6159c00a801308961e6c1c2873f0f7e30c4504468d80864874008812b158e4f04224868c9c3f0e7c3688048958f04ac37f470f98da2f4c38782ea807b0bac1768021158d00e601c803c9bdf37bc727828f1d1929e670f8441042e03ac074844b106e1124004807f1c7e145c636815b14f138fe70f84411d9a1124004826304ca38fc99f87651dda16d48ec899d173938fe2208e1f042e38ce5b284229c3f112c70ec83714ba3b1c2ee8aa516c5147e2e1851e9c1b20dc52e4cc1a62e0e4a444c889198137f63458a809beb47a40704de9811214e26f1c5df25e1377e0298ec49453118c514857d0ed63fba6cbc77f063a2432697cb2b015a300a4ecc37d213627643414a7f9a5e1d1c53f80ab0cde27f404c4a7fa8c634bc1038a871506365c31282072782549c00c8a7f0875365e06493c89a5f10fc30d4cd9a65e3f9c43d44ef87de13ba60cd1311ece094c8434bbd851e3d82115c321045513e66a38d111a6613e45904bb99f3a3cbc1298fde96b707742944b338af6252455f496d92b603b4060819c817734e405d8c9c92a32ccc601491789ba145a3d4c32118311dee84a918305363f722f4cc8712d9119e08289e680d720845dc404988ce112c16a8467089620dc02485e90ef601ac748477b8092119c22588370bd22084316c28318d917a622592f317820984060933f08e23a443b2876d02621b1c982895b243a245a233c467009211242f48131183e146439b81f118664f0423045e984d608142f482bd92b638f40f882bd1d2117a61358e3d10421b1c2f491d306ba365c3db45e984d638f422581f7243a25442f48b4488cf378c2334469896e108a233c44908d211041358fe7089201241ae91d30fce2ef48ec43418c5a0a0a0e9c77f06422812024c77b08960b5402481f70ef6112c90e80ed106e01aea938c6c80931dec22582d50ef6256c0e991d90ef6256c1a084670092112c5e0826100d6108c0518c6c88cf074c224844b0b8a181c94a85df16ee47621a0c77b0892256c71e8261089634bc6d5834083a713cc224844b0e6e249426281d30b8a181a035c4490a32145c261846709aa01aa1e1c3c30f512a1e3a2873f16b51dee6ef844b04d638f46d584410ef60d641908319072a2a0c61787b68ef7377c135844b1c7a2a1c1ae81f719b21dec2f44cd999b209aa050c31b0142076a6f2c50d1589377e6ef8de386b207dc13580ed000a31b25fdcc0317f613fc5ae4ddf84d6474c6eec04d0131375e9778cc913650cbe24b832e95431364550437b90c20dec3bf4b49996a2d226e9c42313c7485c4f1874886830d741c5839506821d226e4d2872b0223d2656ccad10ad371e1b78ad49afb1d443804d758bc60fe26b5cd110ba235121fdd32f285e0fea662c59919da50ba62fcc5f1989353694e81d49a872f3c60185f9180130fe61f8d44989f350c62742d785ae09c2692c04d1a92351c2fc8934889b11348da459f8832167c7474cdd9a322cec6af4c9b99361d22668cc9719e6351c6548d4a86f3163469240a181420de45638496985b1ddc2784aef82122bba60ccc2f0efd25d6225897497734f043db4aef985a56044f3476f8ede31524bbc52f0e7e4db215dd3af057630644bb4aaf9aca30045578d5e846f1dac3b08236849733741254a9397722a4c5774727a86649cc14287270a5d32b63b7807b170d1dbe6b085f91abd13ee026917a899b133427d8cac899b1dbc2664cad97f614f46a64c67835a287a2bbc7870aed31963e680e298bf33447bf4c5d995a425a561c02108ce2b0a5e8c2e30132307ca278a0285c709741714b6184324a221e7c5b1079d2d6e3228aa8969b02ac58d83a50efd2c1e5bf94a2922f0e540d3891693b31bdc6be49178256276448b4afd9f1a3f8c17e8fce93cf35ac4f34af9a2da461428e917695a3127c24391768fdf2b445e88c6518ce1fbc62f4aa38dda19b23f9c7f316b529de47f8b5493f708841ae497f8ab215742af8d748497092c7c2482f902a08c2246d171091a4612335c41d0a6119060268b068c6f)))) (q (q (ReplayFast.packedGroup 6 0x10f420e8c8f29e615ec3cc872f03221124322864d001a06a46db817d151a00e440584c30652560435886a909c211ac19544e186ba2e741d740398ad21454554877709e211e456295811be20d745ce8a2b049e253401c83d510aa228c2aa86dc8317062c20e818b18da12361c3927288ff10f4a86447b90a60f521ffcccf15a212321a9c26900110ac64678a0b16a625ba112cc1b1e65062e03b8225070e53cc3cc818b0e9211a438e8c1f046b0a14636418b844a1124006843d088e0e1ca79857b0f3218cc21086450c9a0e240d2873f031635dc1408019018a483460f8abf03b6020416a8c2f15ce096c63a418b844a10840268be10322323c1c38447031608941c481a505621084026823521150ac63268449087a21544518421009a1e642b4872f0562155484a42b1801a11f41a98cbb020e47fc6e48df106ba11ca11ac04d16a60f4a112c3ff29e5062e3cc8235004253cc2bd8449001a004c00d8077020608940c5842b087a033c6368b630e8e19341588b1c83171dac3b9818b0c8a1934663418b83161d22215cfb900061dfa11ac07729e608d41ffd51b07931d1c21142358712112421e8447070e53cc2bd87990e5e0ffc21183c90c8a08d423e8c1f1ba235dc3b68773085611ce31f86da8743054440c4235834a1db43b98191046a0e84215c2d506ba0d849fb8b5504d508d60558be10ad210ac05582d5046a0d1493788bc885744dc8a0804119d60f5211ac2eb173a08d21ffcbbf29e50f261c48449001a0e1c3cc84230c8a193439f8a1f01020d745ce804d046b449c17d9146845b08cc00488028317546c21140b781ea00c42e987a710fa194c3fb94d3145e0ffc05b842a810f1e7c95c40558b22171c2e48649010e055c11a805508e610741f1844f0cde4f240c584c5153e12f4116931919fa138496e82790cd108b696e87d71aed062e02a841d02ae19242e4823508e60f8c22793c9019a19341d280870b8e17042c8858d031631ec1c98f3b0766076a0c5c3e3069208b40c5872725b908b60668633045a11ec1ac83190e6e02241e487ee88f70ecc086422d8262377202ac4730c9a17240ab8235010e19242e385c10b1a0f8c02a8359045a131439b804d08c245e47ed875f0a4202b4242422d8d8e340450d4055811223cc12280550d8e08b412d8c3b159e309c62b8c55144e1a7202ac4c500aa2fe44ca8b2088e719340438394846b08d40ab85c10b8e25d4134805d1a0204ca11ac1571bd1035e0ef80ad01ad06061cf80151019055e04385c70b8208d41cf81f702ae25d4074818082af08d42e085c70b921924043839f03ee0f8c239835900120134122835907c611ec549825b1a4a082c49281572762276223dc0ef171511ce1af804901d224ec2628737009a2f6a11ac4730fc208d423985c7074508d623980870b92171c2ca859101d603a400482351276097c262804d06ba11ec24b831b139e20d223dd32f1342362a239c0870b8e17044ba80eb01d208d40c0c93b026701345c840878302021c2e085c70b921924326841d08e608d422487a3088207c42ca859112ea03a411580090352076c03f826910be0e34487813314da4c5c13c84bd105633f42728a7688e70604326841d010e07c42e485c70b2a164411a83a301d208ac0ed81a902021bf41c684bd262e11ec0a7835c874701241b042358746518c5ce835d1bdd021e1f1839f030207c40c885c90b8e17042ca8591070611cc0d483891d1e107411a80e9104e010c004885f005629b4099808d26ca11f437289e5250a021c02689371ad235846ad853b225d021e06885c90b8e3a649b08086846b0e7c15e89751c3e08d2239ce3d0457273400441818c9217242e38591083a060423f822b073e07cc1c183e3092e113c1d081c90306377468089b700be33f4989843a8743209c239422b830211fc326822b07420e3223fc1cb03860164239cd01035108ae2ab835d0aae060400486490b92171c12f85910b2a08ac2279289163609149068739083a193419887a308e6070423f89df05e24c5c3718b6b1add1b8e12e8cfd0e1111fe3b993a9087511ce23f890e845707d4967836106ba1d8c3b48739241a097c48781c903960cba0c0c22b0c9217242ab841d0c9a171c2e085950b22163431986e304d6060422792cf0ec2474c1ae932127ee202458d8cfd08e609147ac8af91669060621e838d262e09ac19892c1048a1c242628a9f097a04ac67e81a7299628fc0c0883f09c64f22384cd6b182e35120c0c18104d60844737888b063e20fc6c5843713391b8e11583610aad08ae324822b07c6113c20e93c9019a1b8c9d7838303e60e7c2e485c70b0a35dc5468011004206a40ed8a4f02651b8e1f182c0845708ac32485c104d60e2412d8c57184e316c1c18ca9187908ae0f986490b92155c2e385c10b22163c2c68389083a0f8c1c1844f05024c6c1158b4515a6060c38489d484570e240f9839f0456321c54a86e30306275667e847306923342384c5950b1a0974118800f019627a438445578b92171c2e08556936f010c7b24557809a25d449b82451a92131402180090aae09a20e7c1cf0219055e2c8858d02ad25d61388538916f170c3bf89d5136d226e90f94331a0914969448f10865f20fc19743afa04a449c17e914686cb0d94929417b83ce13fc36f8355297905a603a80091ee1) (q (ReplayFast.packedGroup 6 0xdac64142278426055c326806b0c6610f46178dbd1905084e3cc864d0216518c312820704260a0c9b28721010215ec36e42138c9a042ca3182070aca15ec10982ab0b921c844c58d77044e1b722e4c4210f32193408594630c4a081c3bf808101162ccc54442138aca055c3cc864d0c4a081c9a083850e420dbc04082128b573794a8241e183ba077c0f08a9a86d7042c28a857b28c61e64312841d1b6a10843268039040e0e146bb80210dba20844058081098602ac35880988587308427c421386ba2e74035827108520b2a0abc8e328c61e641438a511d8e21c43908a548217518c0ab81c3021619343cc8213050e29449e188ca850f518c9b2872110e23b1a109c10b083a36d421e84210f3219340ab81f503820f8c143946300d61894103863305064d9458d80190042208439086e911e219f423a821309f10a1e665897482af4c34085c0550c3501ae22481570c360a1c107806b02ae186c004807f0216159453c828728c6189410382c3124a1cdc3bb8a87009a2b0c5c882690d360e1c64842c385860dac055913f21260c048bf436b8e8a1cfc312808b28c6081c5438081123e20d2161c00914f24f049378b9d05290a1e0ab861b00d6042c2b294630c4a081c045873f0e8a0024272807f00fa110421080eb106a1ba4143835d070a0e246bb93410dfa1b740558bd0850f020418d899d0156362a0abc10b02ad01ae31289792436022c2b280ed03e20e2c1b7828700d63772143c62512f2486c07681c112c219340f8838b05860a1c15685fa8587042c312897924361594a3182c306d614e2161c04906b50a1e08582b9043209061b0853883fb26741ae410b8892013416185c90b5603ac004807d08420b0c0fe80c1074a0a1c2b2933f1b5e1dcc3b6864d13c6042c1c58d770e121b9401082410db916ae2d5836b03f919ae65691428b570b0c2d585c983fa0ab41d28625040e19344a68a828b5707f499f921d09e61a1c12d886286d70e942b2804905610b0e0fe83a5050e13cc2b2862514ba0b0c1b5870306fa4874431436ba30a4254004807f225e0c146cd90308587107431282c3262e1d9ca76866a85870a1c1e2410b81d603041d2820704f2273c36b8899106a042c081836a83fb0a1c2b2862503fa0a0c9b28a430022008498b8449078a013484a9185060a04b481842b184e21704137cd0904e107f6312946305064d9400c872104de29e4224851703fa1d149bb921113b907f613784490a2e189414193ed26ca0e1412f937703f909be158856526ca0e14390862505060064a31828705aa1d14502882106ba09bc2d542b18aca4d941c2862505060a1c41082c3056216aca3187028b57312c5c842c38aca4d941c2946307450ac69b28565070a518c22482b11962012440842b188924bcc2e089670bc229f2143c28705620e1c9b242b1856203041439463007207c4312808b05850ac614383890182518c0f8862505621cfc3a2838715aa0d6c19d92731aee05f40088019183e12dc1fd899712e624aa158c3890182518c0f88207186608ac53c807d03b636ac54884df15060d741568352850f159431282870c36022c5a385ab0b92030474880c1074a36ac42f81f10322081c41c808d04f2279423e849701a2013415849e5874a217c6e84287850e11f40c8856501a2189430d937727824d942d585c9011a0e0c93082b0850f11244f486250a220a1c4f249e980224f02143c1f1003202fc0a6828693cb081c4eb81f10c4a518ca9380e71b55278e060847093bb28141a946718c3e19c24eccfe706a527564ea878d0f1e345a4eacd610f2a346a4e6c31104dd19e64818d888b6f014401a85b71bda091c2ea884f21623b2400f8e190ff619e40f28b691c5d26de21f8216933f013481b499585e6144a4b7c05328fe515a4a9c46118ba1bdc490439f87160e4c1cf8a82929b1ddc28b48f3a42227e464548bd89721464098888d80721b42429c6a51541209e2a489ea8fdf554c61586068fc312dc28c477b809a1dea3ebc4b702611eb63d684b71e291eb639c8bbe8ed3027421541cd8392073403344e789ce1dfa3afc26d0a711c26312892705091c0e02482708dfb1eb426241cf90c2073a371c1e913e91b7648f89268db3084464546a98e6e1182240c48109d11a760a78d268ca701348814595895a49f22abc047096e4e6a290c04323d5144e026913489cb097c00444e1a3fe3ccc237448da4321dfa235cba114822b921ddc9a7133d0aee1b082ba86571cdc4ee42bb868a064c28990448073111c01c41c5963602620c5c2bb279100e621e803903161e643a4871d077631b20c5c1c529e600e40c5857b0f3212d439e85cb0892106c8f781a91b6e0034647800f002607343748be90a2a0cac61643bb831653cc2bd817c8657165c2c793990bad0ca61ae895306c107160e2833107120e1c01c818b29e613cc2bd879908924b040d48423039607340bf8183091a10646d889e30c4e4e6435a83610db20d7462193df065234546788b111a3218446464329865235945d4817b1aa10ca63c98df9108a210447288330e0633e46ad933119410716224838900724b04211848d0c7e0eea01cc18b038a111c16a804d007105f604581a88073062c0e284470e7e10f4a79857b0f3200e42f1888d0f8a136c5468585183900e60c58421038a111c3a3873f0712) (ReplayFast.packedGroup 6 0x1d24089c72100720e2a03bc0770225247e03b891e90a701dc42944e780ee139a36ec0770db90e8e03b83a2932301dc4c8492780ee249a246c07709190cbe03b832e833701dc0cd448180ee120245bc077116d28a603b8a86809301dc0244a1f80ee365a506c0771ae9073e03b81ce940301dc530488980ee22224b6c07712d91ea603b87a883a701dc0e942bd80ee0af24fcc0771bf927de03b8aee939f01dc6e3437b80ee0dea16bc07705ad265e03b8ad4931f01dc6b7498380ee2a524b9c07718cd252603b8d2a8dfb01dc37e494180ee287a49dc07715011a1e03b8686862701dc189467d80ee19f2489c0771861244603b8bf4921f01dc4a0449780ee125a084c0770211208e03b8822846f01dc11b462780ee189a315c0770c5520d603b8834921b01dc554444580ee111247fc077157d0fae03b83ea851701dc14546e980ee1ba2124c077049123d603b89968c5301dc31448ed80ee2522465c07714f5227603b893a911701dc48947c580ee1f12438c0771221178e03b85e290c301dc48743c780ee0f1a42fc077121920ee03b88fe907301dc47a40e780ee039a0cec077033920de03b88ec902f01dc46546ad80ee1ab2406c07711391efe03b888a8eff01dc438476980ee218238dc07710bd1bd603b883a8dc701dc41c46b380ee263a2f6c0771019040e03b81028aef01dc3bf41db80ee076a28fc9cf16411216255851e873f4b1c2318c40867f01dc225800d222a205c64042e585ca16a2174c4851c960cfc6c685491b0d0b5616a839f05d20e0c61e42e98ede0ba456781ed18b617b45c485768bdb1c4c62c8c571152237435f856e873f0ba45678c5718b61dbc9818d4285d3315c0268c3708821b8a16ac76f188e2e241a28ef28143028494c4235894225ca0c7c0772b021ab20c3c02127321b4c0c38418818b12d49b140a180ee0e140fc8447014220dc16a8445056e044c03b844505aa4a5415b8592814307e421e930d0072111c22487a1046a17b41cf87730ca21db405582b7083a193405080c504b602ac04c8a0b27a209ac61d40c580ee187c055876d0ee600345aa89a70d66159c04c40a180ee0e148ff94db031e004401087bf05d6031418c80a105d1063e03b838523fe18cc1988d770e363bfc175818f0b320d6418c831b03b627dc12d80b118ba2f3c61d8c59159e315c51486f5249d1c6e03b91ff0036041437484c309c214521cfc0770bda08d41c2843d0f420e7c6cb88ed0e7e00846e9439f8bda08d419883850892003401c872f0ad21c6c20e86450c9a0e7c14b8ddd02624f444f1847d009a3174461912f079e282c0918b8510b2215469780930f86228c0ca8555015a2a74581898315e91c6e3d0843d046a17b494a838500721da411a8a0c8bdb01dc11a81f9261a10f4224800d00721e84210874910620adc94a871b0a1a0f642eb8a0100320fd42f6859303ae1c6436e471b8e921c6c94a87d7070a14545068eff12e247fc18d8013004234c44fc4a0d809a21fc4f84235870a07e49868747141a12d42e591ef2732004411a4a29979e31645678c5718a22db4a4c81df186928363a3838529a20b1a502cc8518d927e603b89f709e2076c57683f693ef074455d49eb815a3002238cf1f08e113de03b84f693d32e1c62341d58dc2279490181d493cb077476049e390420a124c1c11b05c2260c65249cb86aa272a4c1c2e102de260a215c0770f3e47f4062842a93bb152479b49cf815a2fe239dc5c7040a1a9c58b85a90e761d0440a406780ee14dc15c806684b708cc004825a92f30f6425e4973893e267a4b3d457292a13fca664961808e366a4a3c07714dd23ee6a180ad187623ec697474b8e961cca2dcc34f26dd16ce2dc85b3230d0d6e0f9835a91272f5444947f3883610ea0f0c1e1156e1fca484c265121124fe25794c4923f1a4c34583ea848f091c49f4903884610fca8646798cf2240c251848b237d12764b2849d072212848e2490b951e2ae247ec5b121f123ee2fc8b2891e307a431d89f48ed30e4c410839f1ba51b8e6268b6d17121b8c62a42a98cb20aa23a5c74b1af916f67b491372272450c4a38dec81e340141ef90312a2a40b423e944d133e02645c888871ce240cc7c690190baa16f434c8045053640d420f902b0016187480d806b06de27f4078808283af075c3b448e3808e529a0e6c1cb03990eee10383ba831703340c54899839233121a0c34111f920c63cc921680f3151403c44ef8dd613ba408c50d145101ae225806a8ecf1a5c65b43718b220dc2384c4f3166d0c4e10383128e0755646d346fd91f62502343c74313ed19f62e58c288347068c478459396c631b21d2c3a512150d2e1a5859284ab0d0c12a45c9a91a29a22b2cb051915133e2e38a0c88a3060c51d935d26b6103421e843f1ace1db45fe81af1abe1e1c220845108c615945948d51087607b41f084cf175115960e19353147d14a660d825c86d7370c592407983d2140c03c42279986112c00687970e921b24418411385020a1408989268427077c2948c4d260610f462a41578f161e146b4410b82ae00e4085806b0c6614342b28421087a15ec1098651015614dc26c83ff1642351c6998bf91a92077c056878b2721084e3269463040e2a1a0abc64d0216081c1098227134e055c364851482af084c113866f055a1db40ab806b0c66))) (q (ReplayFast.packedGroup 6 0x1c277888d07cd13be003855b0ab212cc25c84ef0a12153421784e909d61dac0e485331aad153600384b3097213bc80985098abe156c284842f1a6e0e7e4088763073d142627488c709d513be27784178abe157420b44ef8ab615742ac897f081a3662252c4b30d4a1b52244c1970a9e228ca98428f851e38ea241c55b0ab23c1c714903d1e010a3e792828f1e150e7e3b0839e88b7122c22d43cf8abe15742ac83cf1a9e105e21e8d3487cb060c24143cf89120f3c710847b07ca142477243e5879e001c2af855b0ab20f9420b8d571a7228d46e08183085e0fbc2fa8422882f12242a643e58912157c2ad83e503ea06a40c184a487cb0f3c2448db708f6001c2af855b0ab2355c69c8a351b82060c20b85c707c9105e20b859709de30b42558518879f1224003855f0ab615742ac85cb079e106c2a88d571a72353c51a8dc10306105c33381a907de2df22a8c3cf0a9b07d40d481830a43157c2ad84a5887a34da1e7c47b079e12940cb850f809a3ab21e7c421079e38ea284c197094b157c2ac8bf7087a2ffa1f2c3e51dd51226003945d1d4111ee0268de6811b16c41ea4007811a381c04684891baa001c707847b127e128c80f841b1bf5122604684891bfe001c707893f0efa381a244c08d1bb2023423d84b1008e001c707893f0ab6156420d8dfb1c0e41c4398886d11460bec2a88deb0322160a23dc08d1be624fc0468e07093e11ec0208dd888f724fc2dd808d000e383c703847b20f111d6a919070880b157c2ac8d45087a34ca201c55f0ab225fc2318d6c87db157c2ae8ab487cf156c2ac901305fb10346ab408d85fa02321f2c29b1ca10f3e14d8e1285fb0a6c0268e48851f024c2af855b2042026a046c0071cc63adc003c421000e24fc20e828f079e37cc0468e211dca416443688690f62217417e8edf0912421217ec2fd1dae0f942e090651dd10f9617e8ed70abe157483283e707ca467477480530b9e39cc347860b04c6371217ec107095a384426a85990b22169c1f98475086a1dc42bc850e800f0a3c49f85bb21ea0f3c147808d127e3754003849f1c0d001e703855f0ab615742ac84a5109e21543d3885b10fa228c2028403210a153400385811bfe1cbc1f682fd1bed0f3e1478421127e015475085bb219a219c7018e07079e382c347898b094b507c6ec43cf8aba156437b8509112a0f3a147c08d0842107449f8dfb1db638a4783803b0ab615644ac849f109e21543d3887d114642142a78f0103220a3c777896913f2372c78488870a42225a147c8a11cae127c4ac884f10fa4214780872f00760bf402a8f03131a3c24347861b051e3a4a17ece1109aa166450e8b46811b108420e893f0ab6156404682fd1db61294516498d8aba15644c642fd927e1074210808d149e16bc5158a5d149e16bc0468a2b1481026e2ad8559207502362af855b1be637ec905884f10b6026c20284031bc20234309828506de0bf46f54a4f94c2293c6f98dfb1c161704347920b1c0e262e427885510b6228c04d898b1bc21cbc30d4a4f94c2156c2ac8a4f1db628b69058f07145a2152530c4a514bb128c7724a4f948216ec4334a418ab6156482c911f1dc928b60cb911c9457129443348a18ab615644ac849f1141219e82c88671ca5225e2ae85590b7600ec1ea884f10aa216c44b90591d9e3c0c37d850893f3376c4d7d21520c926364c68dda9317156c2ac854c92d3157c2ae9002927f013475c46538122024c329493b8fde53da47ac9572b1613d2318c1eb1a51167602692fc85670acc22483a714821cdc61f44fb80d61074052448d8092099a159cc971a2207dc060848d05650ba698b82e889a723b447a448d81ce010c07642b39a22123426986d1018213ec22487370a32167427282b28b3b2b04035859d0b6913ee368844b0266112470f80b7189e1cdc28c84fa89a7083c06081f7014203b406084e50e6e1464159c2b300d64762246c48d009a028439b84cb8a3240ba246c6d11eb2267a05bc44b14f20124307404f83d2050436f878b1db2134c9ab88ab114e014c472887302821b7c0f484d3009e1e2c9fc8acb09964d5c34c85f7006202dc93b441f8f2e24ea163c747058e2424a2e8f2b0b8a3bc410b873d088a1d0c34589f90efe24fc406847d0c62107c02691d913e21dec24687a9a0d242447ce908f210e25a47a0448d809a1c241c482f912a2065c7e74203a2d63f848ba82032265107e1b78a1e858f171420f8445087e24fc1b44217888e26bc5158449007202843cc8217058e15f421e8421037e07041c5873d28ba24fc2468bd31dcd17ee849917d05363f6a246c35d240e0e2c3d48bc50bf62c6c8ec89f10ef62fec0cb8f9d06f30be47e742c7935e031400784b5042e14545158449001a02843cc8379243224fc1ae898b0aee3a947994217842e0b1c4d7421788921234022843d0106022410b805d04d112364d7873d14561e6451684b5091a28b452789af01421d1c4be826d1889293e4d78a4f170200440624a4f8f3226bc39e84b514561232516c9af0e7a28ac3cc8539102e09c2248c491145a40b4244899e8cf3293c33c8bed133d29467bd8268935f10845284027935e009c4cf82f90a25009e17d802694a31e64089c7490142044a527c6791b12267c2449056945f249c7dc4a2d8922122c25191769457028432685cb0f32) (q (ReplayFast.packedGroup 6 0x40c04e8389034e06940ed819b02960d720cdcd0103363874135419b863e0d72081c73f0e8a1934322817f001a0e2401c94f7087202041ae409d84ee066c1c481d702060e1c0d381a516c6027400481db0a72137c6378d7726820c9436e409d870e09dc0eb838918de02746bb410384ee075c0cd8389070e069c168810306b6002429c8bbf18de002430f8773009a38ac64882a11efa183c1a2914321d23da4751913686b70134533833b05950b460cd81a5034e1db43b2877303ae0e240e8800305a22f7c36d42d19032244a15ec17f001a168a0cdc19b04ef075c1c48c4483470d140b1419b83461d1439f877f24ca068c39f819a83af0e241b041a383461d141c484fd13e20c0c1b085b48347075c026838702fe0e2401c827703464d9416894211aee008400c8b63268220dc5398345075d068e13b81d7009a0adc3a481f1034509de13b81d7009a31740048641067a0c3c02683871e5602640f883051b1e47fc7ce90771e8208042ea9091012201441e1929084ef075c026825b03e3026418c8b9083af01340eb81a905ba02620ebc35b1721068e3b5882b03ae0ae20bfc1a303e205fc1c3896d047b108463641a382fe108440280e9001201f403f817f084207c41c480390456292c1c88a230e364a545df844103461c248ec41a394f20d4c7f384e912a905fe026817f03e20e2401c82771d22256c71e80c3017e02f41c3896d18da1d1439f86450c9a107437492ef057a118411e8da90346064a15ec44b0a320af41028bc10de509de00481f102fe03a438d81a503b60e1c53c803904ee1b8c27d83c9884649cc63642778466112c39782070e0a317463688c30e8e0cf4220827716b2274c559859282ff36ac71e817f001208ac4e38207009a31b43a38098872351740d4433d809a248211ac39112ca127411a905c85fb145c6f441b7862a06dc2ce8d1d1622382400e88a9036a4e7a147c44b051e358c5938bff1a2e02b43c48a53016a0b1621f8d38851f112c1478549165a3474056879514a602d421f8d3e851f2fbc0268951167508de6b18b2717fe345c3c48a57036a318a0ddc1bb1ac62ffc2a58d44837726a44428d4a836f01343de41b1895652a20d6c1ad0c6618da0d6c5df0d161a4c225800d0b8a10fc8fa92311e22006426d8577035a4dc42d2418b8b8620342d4415989561b4207ec0fd1a4d026e2238518800f062c00381b1013605641cf840482b3105c0c5409b8a42062a003c1b1013611ec1e7855b0ab2143c0dd8007032e153c44f88a310fa215422d8e05083a026c77d90ef1e2d001e0c5857909e6026c0ac83cf000e1ad4712842f260e338c20e81b71c2e38ec6dd85b71c72170c2ef92310c0e183428684db0d1622da0ddc47b079e026c0ac8007046e06ec71c841d1c763814162884e837711ec1e7803b0ab6156424441b7831615e404d8007085e017c75294f924261ba4406850d23421c7c36641b1879e06c40dd84a1091e3c6c789828f1dee06dc11b8f22836f0f3c0dd84a1091e3c4c0db8006837706c40ac83cf1c6a38c42438e2d051e389411b81bb1c710b163d3896907da36ec6e68e16851f43bc04d4237879e16c423d803b135e0f4a0ddc00702b20f3c71a84871c5a06de3528a24836305640db83ce813705641e7809b036206de24d84931c6906c623d81b120b2216c42782c5079d06c604d84f302b20f3c23d855b0ab23c1c71481b1032e153c451884c8137056423d83cf000e156c2ac809b1e0e38a478181970942120c2a788a310aa39647028f091e161a3c3a384848137056423d83cf0076001c82c886d114606dc23a828f01361a3c3a38ce481370f3c23d88670b620564791809b1c7106de23d905910b6213c0ac83cf08fa06dc0dd8e390b6243d20ddc3cf079a06ec00341b788fa0f3c1e68007094206dc79181bb8792222a0dbc3cf0b624d420d8c159079e0cf4714418b8ab615646ab818b0abe10fc806418b879e0f3400381b1263210342208423001a171c11b8dd727aa14bc0e58d770d4a199c21d81bb0316118c686418b8eaa06dc2ae85591a062cfc6ce818b197a32ca0ddc5c70e8219142f185a8836301340d8847b0abe15646038bb107ce107420a81bb05260bf420187271d0d0f9e2af85590362301c5d883cf079a001c35a8755036e1d3c21182370e8e14bc6c08af708050bf60268159023a386a0ddc15908f638ec0cb8f248363001c0d88441087e00340dd85c7083a0bf40c18dd685fb001c0dd87470c6606c421f86b50eb61d542ad874f0ab236846d2873311f2234c2c341bb83620f3c1e6855b0ab20bf421141b18ab615642af8d79030625fc0ac83cf079a001c35a8759036206a45d881f31a4206ec23184bf09e635fc1aa94c8837715642af855b1af2060c0ac81a903e634845d883cf03761d3c6b683e71c6a124c59843e78ab2157c6b6812117610cf624d8f0282b3001c0ac83e7079e0f34252842282b30f9c19e8159079e0f3400394db0a5e108c35194be82b30cf40ac83e7000e12cc25c852f0a621dac0e492c712fe10fc11b89b4867b473c0acc43d000e13bc25c8159073e105a0acc00709de12e41f184b30abe156c2ae8baf1ae6347c9038159067a33820acc55f0ab6001c25c83e31a3e0f9c3ad81b1136a11242238633165e05646bd44ef87ce0f3c1e6800728b6108a1f3c4ef0262) (ReplayFast.packedGroup 6 0xc7c45a908e85cb12a422a82e480271814301844b001a004c347844b001a026c35a89db04ce06b48f886050c06106c4f7831b205a40d4a95902a8637180c302844b001a27bc34786b513b647c406d8f951f2654ac7c8409b813612d434784fc84cf098c34782ec835b099c04d84b50d1e06b439884fc835b1a3c225800d013612d44ed832523e20f34302860316ae106c22381ad13de0c6c5a885a11b6e2ab452d88bb16010c9630286030896003400942678c0a180c225800d04ce004e25491ef00261a4c34582e58dfa243c41c89b309ae14b2133d1f10d1e0b9419284b504ce3f82192c68f06490c6e4138b4b0a7a2d42172d1f10d1e0b9418d8325809a0c7e81a831da3160c1484c431ba3e21a3c22584b504ce40d40cb848b0da2010c55e42678156099a172c04d22e90aee84880db1f4d098e15d826304ca322c4db868f05ca32bc71942bb888e145a0b0c6051de21a3c0b08c6d23b216d44d08737057626920b0c6051de21a3c2da91d904c60bb40b08bab0df613f4259843f06d226d2176c04d17d50aee903894f24210a8e01b8afb05460b42133c41f0da109062dd8c1482ff0b640f6878d00ea141c1ab8b7b27d639f43ae81b903664b620b1d1d31a81031618e832304cd02760b1818702fe047c18e8323018a170c04e40c582fe047c191831d030e1d1c12080c50896111404e42418e8e0aea0bfc74702fe031412086a719da0bb43658477026e2f4c1788021100d0bb63a3817f018a0aee0c386a70da62f4c54c417f8482061c22489250d4e1d1c176817f0d960aec1c2836101560d1489f42bb85e200841dd871482ff05fc3a1844908961a9c36988890576030c18d417f88921a9c10480c102fe271415d831b83ee0e1424b42ed8d4e33b4176831f063620d218fc241030e1124492844b088a1d1c9378b8306de3212176c44b088a09c42258445137909060c3920723fe1d1c5e941878d4e061c2e584b50da5061e3a384230e86061c22481630d4e0824a6785190dde21ec365811f0c4e31da0c3c747030d058ea30838506de1d1c0b14187818a1a9c21182410b1e1b2c0c382ef113600844378418830f090436580c508461a9c6768187263e10f42178ac50ced061e12086cb018a108c5e986a705e24efc0c3424184121a9c39e8743018a108c176824119da1b4c25581372a1a31b2176d46106de0e140b1c35d173a058a062c6a717a60bc400980c50d4e2f4c176831f023e1d0c39e8a1f06520c8c04e431f864a1a9c18f4329864a172c3a1873d102d0c963538bd30b961d0c39e82091326047c17686ed064608244c98a1f05e21a54306873904cd0c7e2e582090cce085c2274187804210642c781868483199c2078080834714643af417f85421c344d3414b8022302a021c38902960024120831f0296010c0bf8389007213cc1b08387064a0ca40d183450cd5068e99981ab190a068a194c04302961a1a192c4290d0e29c218fc74700850be627b826885af09a4138805d105d052e021874700af010c02b811f02960e2401c82bd05ae1bbc172cb9d0b690b5e01c892502950b46899909905f240d215ec83d06b9001e00392d284ff001c59e4277800e1fc2124c007117106f600387d08337001c0de4193800e22fa0a5c057071218fc0218389007247642da851705a6047e3a1873d0aed040e1388cbf04d5015e02b817f0072040c345844e8207010c02b85c32361015e02b866f070e281204ec3530ebd015e021817f00ae1b2c113811e80af0e1c0218c6d24e63244211944704d5010e04e864b0086015c0bf81030712052a04ec04300ae05fc0818389001a027415b827702972c6c5c840438326010c0d381a502fe027402b82b7252a040c168814b05ae099c13885e10336031c98d8927082210ec0a783f88337040c0219295070e0adc13f8592829700340a5873910c1052e98d814b124d010e0bf810300ae02740068193070e4d943a281a5034e1cfc0cd826904e20924476881500860af441d864d26360b920cdc19b1c390b460d381a51322361416b419382fe066c08fc039089d040e081817f007219bc332844e8207027408f810303261f8c88a4193823e192c081411f80ae02749db8219252a0e1c52a410380ae02740bf8039070e040c08f844f25ba4a24a6885c519fd047e22792dd16e649cc211919504e1040e1c48b9d00ae05fc006803916c619343228a29129a249414a405780ae0b44081809d07120adc08f81c31e3a0ae208fc1a91e3a047a02bc38906ba05fc0cd8b1b05a20e1c0818039013207c48ff831d0636015c27684c10326476202bc19b020602740bf80390a32130c2278b770a2e0f648ca83ef00ad0b461c381030e8a1cfc1688773143e02640cd8387013a05fc1c484991e3a2c6a168c19b0e7e05fc1c48745169a2d8c0818db7001a00e4210844f0c9a107453f8667086a4d741688099158a13c428c819308c10b4698e8571098509de4ed81aa83af146411a419b8c9602740bf800d13b61e5c9dd410382060e1c1e4803902060e241ae819b1446481c4aa419b80721f84081838906ba06940d38387252a05fc00684230336075c007801910e223b419483fb1312032c2b1859e83af05fc081819b08460e241ae81a5034e027401c81d70ffe2b9c0ed809f18d5075e6f18a8a83372644680414b80b63402081c64b02fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2c62055c02300d602ac4438e648157008c0358049076a02ac73240bda5e64b32055c44b0155008e0118c6c815702ac22283ea804706040fb80ed076a108446181ad0892030405e80bf0186013422589491c3a012462e835f1bda0c3c42787fb1c5e008c20b801501de25ac4e182530bd21f9c5759092882f07c46d14181809a07dc22580d1001213941ac8ec3076a03a42208c6d13ee2824210841d067a230c5a98a0b013244bc3298959030218f442c4415882a31545188c5a882b01d435d441394a20222202c045232a4834574403180be00c2201ca3f0fe50a9e6b48d612772300a0b2c659016605949a382a6835f06bc4cd42c78b8a0b1a1fdc5c31b290fb665c88ee858f177c16343e78bca19c21efc5c1058d0f3e09882dd079b0a045e643c38a321cdc14a431593620c545f943bb85e644ca1d7d09907230bec899437b8d3a4eba1b9c5e10b8a0b1a1b4c1a5034e076a1adc5970b1e0b1a1abc37b0e5620da195cbcb058d08f600092db1eba1714950868b0d260ca411e882b06ee11c2194c77f058d08fe3c787891b5907fe00481ff289a3f8c5058f9d0aae0c147c641ff9faa3f6c11f84211fc2106c0ff423f84be3ecc7ce8fcf047e3e341828fe3288e385423e86c11fb108fea2e8a0a83ff24247ef8fd50ba63e740ff8fd71fba0ca47c6945d1fc6288c11f8fd886533f6c7ea8fd71fba0c147f18e150d4e0b8c6768fd90a6215b2005c4210012002c7f085a5232a3e7412f805f017a36bc2208fdd094e0cac1b783791f19002e210841b001645ac14d908e8017002412f805f232a02f46d78909084203ac22083f51d5e484c2cb85cf07be11f47328c6d0ef6251c9bb84e300160ca489982d11b9e0bec27e400b8536185c2d6908721221a7c005432b983e00246e78fe304be3ecc10089091fbe17542588fd9047e106c7eb4329809a4262192ca01092d043e0879534863f15dc1b9883686370c044ca4313809a3da213dc4470896003428c82e504f64b7a172c1cb173109ee21f8f1104f61a3c939842300023d7463c8f7c84f71a3c225800d04f609e428b8519173624bc4818b770b8a253216ec04d20490b6644194d2858f181c000860c857f48b400092f6857725c416e84d2854700ec01a80411e590a1e2159204850304840928b5c84ef3bb45074221991608844794267a3161be48c3426384d252ac13842278002192c0d5941d044d037e3ed87df246a1f2c06f42138f0a084c472874b0e0223e43ab8b3884271e1446888f70d01071662b8c5b159e2f3c61d8212825b0e640b78276804300840218821278100863128281025a008403583850e8e2b245c8412da78204b4010806b13e504b634785c10c4a549c521806b050e1e6449d4021a78201ac008862504c60a041c289fd0e8e0084021812d0389098e3a2826300d618949e082810e420064000868903a6080a131c625050209461c2836084072bfc9e041c9820a53720d6c04d1e820bb4797806b1779065e33982330c1e17e416c893483170004135418788822762055c0ab030e062c53c848d1309061e0c5818708962f8479084490eca29e405b860f2aa63bb41198197173a08644d6419781a20cac89c8f691bbe44da0c5c44b12f9061e225897a82c31364288414d9bea2b8a06ec00104e1036e08f925e80b31f9c1ae40578c8e1d22025c925133a0374570403180b210ea009c00108962732000c013088e01340004013809a015c07a80570026111c49286050c061a3c225800d00621a4c345843f18da0c4c06d89250132012c4a7920681b7062c67382c7084500c634784c90062426417f903480631a3c302860308960034349868b01b616a426480311f1a0bfc7ce403180ae111c49284130d1e0a6c018890318d903d6223873680af004c34791d880970b8c12889e6806326dc00090050d1e426400986050c063d04018815d0e6e2494025805721362f1c84a4057898e11f42579095212203d402b8b5f0322049c3e9887d28a21a5c84340578896003421f846c80970004802804312a242540cb8f9c80030004009868f12a9003e04e86968003004c34791d9030e181434781ad0e6e0534301868f0026061c0e484ed0ec610fc1fb801b0096003c0b08ecd0ee6481c2f7847d194e334c096805707d6282c091912f0002080a0e4c1c9038210fc3e2414d80260584131814d0896340439b847d087e09740c386050d1e180c2f781ad1daa1d8c3b98467136a0bb40008b7f14161dec101c7a90536080a131c68f0026061c2758605035b464421141878026058434781870a4a2d920c3c0130c0a180c225800d0e9a4a2c317848108ca1cda06dc80d172103167ac8cd719e6026e17085128027036c0098187018a1a3c301844b001a19cc04d804d13e21dec25086930d16247c0c5872f0c260a8a0c3c8bd018b1a3c3bd86030d1e181413181870d261a2c02684fd060a0bec4f880c522660a6c50540c58896003423380c512e5061e026868f0896003406d801304c6181430186731e82426484d80351422184c30b86190b52423c83b8a430cca028c34986ad0e4e240a06dc0130d1e18da04dc187057d004e009868f0ef5004e04d801304ce112c00681ad0c0a180c349868b05ca0c1415d844729c6004c07a809b0d3206b4133841b0d1e128c18291f108ba220443586b501b601347ce40db81b6) (ReplayFast.packedGroup 6 0x2a40fb8d68815313cc5968d631ad202a46b3817f18b62c7c18486e5194502a60268b2d0152022462d8075259102a60778b1e813733ec224850d087a111c5d68d69176e359c0ab80a90dca337c3688f5908de026a054cd6709e6131c0268b2d03ca328c32c83090f9e358c3d081f90a1a10f469f92f909ea0bac1fe83e1023a30141c18cfb269209d41ab80a902ca48e43088ff7119a21a4342885d28ad04766a58b2d194602cc6b3804d03ca02b408e918f01c633ec3e493170fba063c12c8f3319bd0bae32c80b3009a3aec5a088cd180a48e41c1835719f507de224804d069e112c6b3802303ee2d3c62d41f783ee1b9458f41f7883e145c1a785190896359c0ab81f7004610c4175814f163d10c66b18383173630141e289be85d7328c67d819d04ea43f20b4cd630a0e05a4596841f05d6358a0b4cd6302d20bae77c8d1c82d3358c2838169163e0d641754169809a358c283816918b5107e01182eb869e0a520c0c2eb0302265a0ebc47d03ad0fae8ca8b7686530da436342f78bbe0f7a15fc5dd07bd0aae2e384cf0c9d0a3628b829484f74f649f5425986862792126d1ff1011009e013841f06020bda0ffcbf91642351c28f8d3316b6352a0c7c1ff031d08f6396890c84730afc49885dd0bb6047a0e7cc2304b209347a94015839e0d7490088210006005494a82b70cd231b20e7c5170d8e0d740118d0106be159c9008821083a000c11c827b047a073c75284db04d619a4693423d809a008c006844f0f3e190c34484010c92119c4868723047909ee026841d0b321bac6648cd3087e09ac7f38495047b0f148974239a402159c1ae8023001a0e14a7b864d0c8a278c533894d16ce164a0e7d3c91435005628b86c706ba008c02685670fae48044108423047210fc219843107660ed42f681cf002a44ba11cc44f0f3e330c92486e918c239b206ec50d286d02f606581da816f037429c4057864a0bba020c3490c0219e2001c0030082015c05b8e1d19620d6c05e85c50836085c636844f2512549c3f740bd8006010470e8c6d0082387402b82b7016e32c41ad80bd0af615e403b83770e9102f622792890cfd000e0208e1d00ae02f4226804d1962221c0018d71071a0fac1ae8191054613f431b877b17a6127c1ea932f10aa145c45185690aaa1cc41d740038082183c1ac80bd009a015c05b8e1d19620d6c636870f011621fc4f8823900060e0ca684003800604c441086c7051a23fc16042398082183c1ac83b50766015c05b92f319620d6c03b838306ee04c4410857705061ca4944850d089d02f602080571c3a32c45e0835b0b8a47c44bd8c6d017a0ecc1da807706ee0ca205ecd71071a0fac1ae8db7131e173202bc4450179010600080410d0e247a020c68f0ef608f43478637110e0134020835b08e21d340458057055608e2020c03500823d0211cc44b114a0ecc2bd827b03f5015e347823d089a11d41e9884f0ff6221c238874d0542000496d804d0d260d6c7be852506de0ddc3bf805708ee43cc8b1823915b111de3988099088e2a2c58f447586b611c43a6808b009a1a3c345918b213211d40e1807706de0e4223ac001114a0ecc1b044718d1e31b4347823d0cfd05fe2fc817e847f1e4c11f446d83ce272a191c4ab064507360df81cc8303112c0c0439f8a1a0e7a22ec80b09890dc62cc8370877f0efc4b7445b8b6253a206bc04d01ad11564bb8530887715a42664439809a3172215c64d14510b261648c3886470744429431f9a022644363430393ce0c8c18f42f785ee0c0c803442981422d1a20fc99f0a260bd40134119952e3f4200ec01d1c1206d408c88a885ab008c1074213a532071662b8023083e084c5678b6d05aa350c0ee842909e60cc402688fb038a0e1461e816f19d206640dc932c85ab107c10983830086013462d87850c76316435f8c3d05aa1c4c2b788f911a63aec21e8c4c8853107c2148212838b008c0e2441f8046107c21588fb00860f8c16a442b809a0f8c5c48fda8853350c08d8b6c883f183c026917b07c62e22109c60f0426013449a421396da316462b8331083e0134109441f98ae1e2c2798331083e1d5c38388e9115e472c62a441f98ae13cc01190b3083e2b5c0268b7a883f3154026924a8427028462d8c370d7e084a207c0231dd9100e108818a871f0e34021838a86af01344d1431b89fe24e200ac3c5286610341c78015089d040e081836085970b2c18d8b8d21350a7e2bb829f06ae4812151c2a3103a3d1c0178fa087e3103c21d43eb99360e5214ec00d0806113a0c7c18f08f107fe56686f4830319943318acc81df0d643da40ed8a320a52061c987005628fc1f88505087502fe170827e8157046c09f86e105c2341c4f24067972633ec4d58cf88047019c0048023009a07dc4ad8e3d243a25b41da8a2f128e0dbc1c289131eba096c0778ce70131019e0fb80230156019c1ac85ef04d60014076406781560d64011806b040e01340fb84e500fa01fc074844908820a7403389cf017e030c8ec85170a32245c26c898708fa028c2348423009a07fc2c5829b05a1030e011806b09fa07dc1ac89cf00ce081c02689250e6e026450583af130e11f414d80a30846288c2c540bf888211240358207017e47644928737130e028c4da8449009a0b4452689510846002c0ff829b17c502fe28b944d09b2)) (q (ReplayFast.packedGroup 6 0x1ac0388043083a0dfc06280cf80fa01fc11580e9149a1c6c53640c593da0122020c44900821d1c4f680418842042c02080af085203147ac80cf0262307c6d9833c819f033c140899e819f07e40d4810f0b11031602080af021601c42148359019e04c466983830189033e085807100820d645d080af03f210a421e81ff07063644062404186ba10f402086ef021618cc067879900721cfc5a682c2819f01c470e843d0082053c085838d072a07d441f814b1912523c68093f7019d0106085800d0c66145421e841d09f208d40208d830261042e091810b168d048e21e81230a1a13141f1815102160e520a8c1f5007206941ae8cc90f8a0972091c41d001a048c02a83e319fa4c5c6eb81830715048e20e812309860f046ee4123887a042c66483f30af6000c20e847d0ad201c4119831f0b2a05fc1ca86c706b209ac3788cd30462054408083a5009a0a8c12788c314160f54697885510a2228c3d5812282a320843638395063e0a8c1278151009a282c4678d2f07aa215442888a30f56048c29b8668824710e419e86bf024602b4596417f883a165422a831f087a042c66483f30af6000c2bc8071025206940bf835907061bc4135883b11da08c439683a082ff1074085856900e20e341ae816302fe2b9c41f417f83220a8c127847d001a08cc0e882e5163606dc21c88c3067a0f5442a885111461eac091d12f170a15542a786bf0a3a51548ad410b815e048c085920d1aee0dbc18f92c10131048e322864d042e02bc70e873f001a00e43cc807106ba0e2c2d18081087a107498b812304320f9a091c73f030a003401c837104d611740c78d00815f1934050864b0842008c006807106b20e1405b85170a32113c215866708ca130c5338b6680e3065403880a106c101c603881ad13d901c61b08071032a06b405780890c1e084c7ac892280e311f40d6860f015e02240ca836106be07dc02683e30842107425682a3038a2ee40cb825b02fe0c6460c8123170a082c038890683ef0d840ca804d07c6108420e850d09860f0404c41b78c4a251a0d6c447032b06540d680af089e10741148319036e4f249d781f7006237c20fbc195009a02bc0d6841d089e06dc9e493af098e08a496e8625001a19bc1558319084231a4004842705460ffc0fb8c5f032e30644918241109e21f4a2890911ede094c8b941f789e606b4057804d089e065420e8229036e4b7433780cd06621c6442b41b7835a02bc2278195083a08a464381b7009a146428b8a8b10f607c20dbc04d015e06b46348195089e1074114831904220cc4319803106da27540db81f7195a45ea0fbc04d0ac2272437390971cce17e465041b7971e215a0cac19518d2096c026833109e6215c63481ad04b607120d6c195009a1a44344864b035a0d7c1459359151607c20d6c0090d121a443398c6904b60654183857708420a8c1af83610a2e4cbc14386af1432100421c88771185068602f8a0c832f092c1be419580620d82057c06b089610843078439009a230c5a9833101a2008c0048195035a315c5d48d1904a62ee41be81e720ee37b41d48091109e2164424885b0f86107422488af015e423c6af8cdd0c3a10242b59336832b01ac19880230c1e10e40268633032a03048fb8651196a27a20cac06b0662008c0d0860f087200240d6804d0c66321c0cb85f304a62ee41be908d20ee014c0488421118637b442788590f4e1f0c1f481950ea627a20cbc633032d0686307802300d60cc43198ec304b6315c0cbcc470592309a0c7c01b0d8e11720becb4919b9025e3dd8096817b0a3c11b81b70ba22fba018c03100460f8c05b864b0c8619243cf84210d120a2c05e81f307060134006817d1282060425e86ad1b162494942823c83031cdc5eb417d8fca05f435440bd809a02dc325803100461e7c344828b083a1084324868f0ce60f8c12280bd0fca12f49e886ad0802173c07e8cc1078903f68a8918106fa116a05ec73722f20ba41c940b7884200c401180b70e8e00c401183e3016e19143268023008601341c2879b001a0ecc70e873f017a0d6407e8aff1aee09ac9e884c50d5103f640a85c90b5202646c581312a72249205ece1d0046003400481c506be096c549808104ae267205bc0bd07c6108405b89ed098a1cdc0f981a9151a118205ec3e3001a02dc0f98055089e186c98d8461124a1cdc0d2892f017a36a205bc9ed00620f8c02a861b009a0594011844312a60a9a018c0310e8e083c05b831f026500c60c78181087e03ec0c783df29de02dc02a818107c62d1caae864f0c36188c96e8441006203f40e18197062251c411883b711e503f607d80b7031e060402a955d0c9e188c01884410c364b741ef94ef07c648bc3b18311010603f40e8842d15c2118207ec4410c362d1c0cb80fd06f633b40ed41978cce04ba0c7c0b71992112c3cf8661009a0a2c18f8b90830303ec210804d07be0604200818f0d120ee449b8245097a35220c0c41d07be015405b83e30c36113c13b8ac100fe01f40c08763001e09a43818230831f0f1c2004181a9de015405b820f00fe01f42258cc90c9e188c1f186330bfe013449b8af2816f02dc70e897482ff2eac54e8b6d032e2ea20b2c68f1c1904760c0885e81df152c05681a0803b152400e40df83ce0eb4a5c40a980ea0d2c08d80de81370e0c04d8bad09e6) (q (ReplayFast.packedGroup 6 0x1f403f80e901d611244ae86b3014a107463640bb809a030c00580c51582002410784410892021453c844b018e24dc28b80bb193e2ea469d8d5f2396134445380cf19b502ee224808514f2030c22080c5041e031c49b8517081e1e040058ac10196327405d8d630db618ec49986d9101d032e22080c3001603145608d930892083c06580c6819f48e44e08c8a8197021453c80c3001253bc00586db0196002c042800914f2112c0f481e317ce2d74133841d019d032e5a18b7b0c661be414440c7889635945d58d3d1ac223c46b440c5801611cc061c00b00570054636400b809a00ac2208449010a002403f80e901d6002c06280c3018e47bc2c8867701ce043404c40c7805603ac074800900fe110406280c3010a01ac20d844907b211a4078887f06de138428b40c580160314011844900d61c242fd400b801201ac01580c5089203ac10380e90dea1b5c49380c70bf6002c01181fc818b00ac224806b040e021400480e901d6031437a86d7124e031c2fd873709622e42063c4a902c1031653c835300561104224806b010a002403e807f018a031c8f785110b1a089411882a105661eb424840c7883611a45c840c594f20d4c0c3844900d6081c042800900fa01fc2fd89250e6e25e45018925133a12042cb827d046100ae004807d00fe03a4075802a818729ac465409b9f5a3ebc33d8f9c80571104035820700550216004807d00fe03a407580850136030c0628205018e1104015c4230056028ca86852b0e4d00ae22084230146543401586f5140d031e0618c6c818b030c63680850da2030c04d800900fa01fc0758207018a292c0ad8da8818b29e41a98023010a0e52061c0850b8e10740048a79002a53bc035809b00fa01fc07480eb0da224c467392930d4a112422080cf07ee22743f2851714ea30b2042c0c5010a139404e82d506ba4cbc3a1873d03424cbc22494cf17b9021622480c501861b2c16a8a79030e16d40078b9d24220212062c0c30d92002453c801505f1030e3a386fe8137002403f85cb0882026c27280230892106ca2e807d01d6112c34b86cf06ba1e8c2d386a11312277c50a862b14962c5204dcd530012172c70a944d14f253bc04d8ce70901026ea26844908422552038c9f105da05748ec40538cae014a032c11b05b9018632c80538f161a1200dc7dd111e239406f8f2700a6006a02fc131150a0b7200dc789072e3a24726817b0dbe16bca5685d30d6e23043d587a70fee04d4458865b032500660658c89018e36a200ac019002a192402f844b001a01c43488689003601841c1806503a627ec310406580c2006400d843f0d121a44324864308960034038800100ca263c14b932f07ea2f0a032c01500c20e0c1ae40618032006c20e80150086190c210843f0d12112c34884470c92017c006807100020e3c1ac80310516145c28c894d121a018457f8da901f901867f382311a46496a02fc0190d2219243218665002a010c225800d00e2000402f87ff06ba018412f8297053d017e00c8015088e013403286650d22010c145841d0c92190c02f844b001a01c4198835903e60e0c0188a8d03520a149a0811d09e63f9c4a685171a460454493809b027223ac3c3912f0b362b7a032c019002a111c332844b001a01c490291f704320b9428c80c280c31ce43ff405f887e006200dc04d003201c402f818b044610043488689043e006c4f383c700ca0184194809880bf0064038825f00be112c00680010c86192422380c501862534392851915ba145a062c01900e2097c321864900be112c006800106b20a5c8f1872505ce0e3a061c03106b9005600c864b00e2006422586910d12030c14580c50842005412f93d101fb01c400c8689000200c428c851702be32ac261401580e2030c1ac80c508420064344869108960a2c00680010316190c324841d006210fc00a894d03ae14647f3815f1a4610042e78673009a0f1407e40c3818a013406140c5888e0062061c01908960cc405e4041a62e4c841c54019818a010403884211412006406183590062013428c831f16e1030e038801900820314227825f25122c6c1328a09084208cc0618517063e131c22f835d0a32130c187841728e628843ba40c380e2006402080c5089e097c9448265141218cc1018b1b04ca0cc44a98d1b1aca0b2465040198082031420e844f00e2006413085c12512059432287ef057e554c010d5270b25006602080c51412107421080710212006405b8359009a113c212800d0a32145c01084d5243e12b457e810f123900862618015263604ac09480c280330104062844f14120424085807106b2008466493c10032286a085c07106b2107421080cd2792032401884d509ba146426183690029042606292c1199603140208021066218cc08484f300aa1e8c15e88228213337405782c90cb2345c58881ed02f902be646807b1939008602080c5089e2824212841d084202bc08493c9163600840918fdf1fa63cbc085884f1bd9048e0879109231245a47ba9153181e00bc2dd840a821f042c427810f1bda452c87f91490126187416c410f9ef23dcc4ac8f6a82171e9c42d810b29a60e047b6410ba2b2303c880410980e209ac0628041089e10d4006842b275d03160388a09009201ac07480eb00fe107406280230bda377410481090dae29b40c4838a818b) (ReplayFast.packedGroup 6 0x3f60148d5f0662006c6a38191024a359428092a502122aba06eca430f6d00a600d80290da235946a380b98d86005427e40298072300400a83310036351c02680a11a320e2c2b98d5910624c5c0c6809d0f6e290c75f8d65009a346400d8d47005233bc6a8401b80162ca405c80dd003631f402689eb1fb9037606e80ef8086359a06ec01b1abe2ea405c8d590a76114c6b2401b88922ca400d8c0101de3464480843d1a7602d452b401b825a35940778d191752079c026863f297221243e6801b247e041200dc04d1aca03bc68c80391ace2ea431f81e72972211441280b91ab21c44480801b02ba10f469d80b50c621afc46f829b0619006e21e8ba9009a28f451c8d6501de346401c8d670c7e006c6a88c430ec6079ca5c884910f207d44808397147634ec48a80b50c6203c44498139027e037466d83e11fce324c19782e5193d006e0f3801b297103be6b280b91ab21e840778c43259e2ea42248d5109e62ca40a081e5087a34ec05a80fd070633dc1cc8179037903f601c8d670f062ea447285b881df02e46ac8c01021603460508d668173034405c8d6681a303441cf8d510142085c5d481411a3201346b2863f120213fc0bd846d11261ad442281152aee130a05cc0b901a203bc5d440b9825a034421e8d3b016a0e7c6a8804d007207d46b38ba91aca07943c184ff01720e0c67b86bf0b720d3c1cc8e7f0caa23a40788c64817335943c18ba903ca28e451e804d1a3218fc696801b8172211442580750035034609680d1089e03f46b3812d1abe114400e8c0081fb04d468c8389025a034422780fd175104d66af804d1aca258c5d4412d80162ca207ecd5f180201344f580fd02e61f2c45691cb1ac904260b7881a81fb02c40da81b90166327c33781dd003a359c157811b059e066462b87e90dca20b466d8337062d03be60081dd01de351c0858d59073e35442248141165227ac084804d01c61f2444780fd025a33da077cc0103ba0134224843d165234ec05a89eb265a03ba078c11502a603c2095c41d0451048e98b834111224f4a08ec0c1067d037e8ae914f148e45ea009c0130896022400080c1241a021c924865f0c59004e225808901be4d6400940df889602240008413000208cc339863f009a037a024c0c101d60122087c78f0a4e1de40598c94801f172c007410d861e0fb2085cebf0a8605c40c8804d03be067c4f587eb0f96038c084c0b5020b10f469d40fd873e3544a198ba92ac2359207bcb2b164e2cb459081ef0a0215144a540f181a606a40b6819a81d7000495c40e98182000499940df9fa244dc01d80de818303ac074844b0ce6005400482330002108418f804d006e030406f40eb884203aa01ad18122a23dcc01a915f148e4542075c015009a1a44344814701d600543488689028e2034314929281d72e441658105060503a60748009087e00542108fe7028d03a69ac80150d1e09a2073c50d1aa9030606090272052291c81940dfa272450c52391368183030417f908c8183030452382ff212d030617f908a815f00544ba406b802a016602682ca809f04ec09e87b28093000466182d6801701ac06f800b07460134027804900d60cc403d84410182037c224809d00b101ae024804f009a01ac2798b3a80d70124027804d167601ac22080df089224942948b9c80d7013403584c88093037c2248049015e23241e140af80921104027804d0182037c224800b0a320e8c1ae86b5013a2024057404980921104027804d0182037c224800b07460d7435a809d19b202be5d38d4f02f63582024c44101be01ac02484491192014c21186db015e2e6c93940af8f72108a029c9250519013e224804f01be345a027c0df172e037c2258d1901be545c0f48ed9115a234c073830f009a037c224800b089603442208d1b0c7e285c5098d0f00a617bc4f4804f27ee02ba027c1e913ea1e4476c88a710e648e4455882526fa0a447658c931232013c51040e781be333445d8d1a8183030406f8394818301ac024800b1d22030471940df801601ac024921d1c6501ae00a800b00d61704073406b802a002c1388299002a01ac36d40cb8d922d1a05dc63f052901c66af850301ed012622480710842106c05d804881870d6c1638c2c8093037c2108c6d001603a490e80490196108415b800b243a013403884f30882112422585170a320f64254832b044a09c419d80c281d3012420d84210892002c41581cd0a6a36ac074820f0b6a1dec1768a5913e103a60e68dab178a009a024c0710892012206fc07108924892024d225009101c6078804701be03a4011833108361084224800b0196010c71e877b00e247645cb8ba701d62d72024c00b0092008c1b040f181be03a4011800b26c60e8a06fc0df01d203c401184490e1103c6011800b095e0e8a075c9dd0a8e14f460992ef176903a621085b501d2002c138800b01d2112c2e2826e81d30cd4220800b089618fc13b895b0ec60cb41b9897481cf112c6ca40df88424762067d18b060a40d2065c5d90729031e0e78f86818b268414a40c3995a2dd205dc4690a3102964a189d703b502163d294c2804b0eac42288e5004901fe1aa81691ac613cc03d407d8c5e4b42005c00b00fa00ac36d407d81d203ac03e8191001201fc2f68085009a0c9a03ec0bb00fa11244a8407d81762dbc05d800b0012)))) (q (q (ReplayFast.packedGroup 6 0x2c906808900e23a7401a825f056a1c9c23f40358af20d4c94c926f043a01dc28686f10aee00d4395838c80ef0ccc2da4071807e2d92033c05f0016022412f8049007e513439c920d00ce108c28a8579014201c4169803480e350cc5d9873480cf0284365800b01121b2402f825f007e15e4a26920d06ba027439e806708464a2c63640678086165c37688990cda1a3202fd299007e18fc2da4049801612ac11c8089009209a40ac809d01421cd2024c00b0e7212ac5f4857b064606c426b84e529564a641f286d10016022404e89df173a0f3a01fc239002a0d4c060945b019613dc94940358c4e10f420c4029807e049c3ea88551cb20f5c8c340238016465200ec00b1a01004622380108027002c5678bcf003a3152008c01100020a62008c01300220004026800b0046311c5888d1700522e5c03a80431a3a1e1c7fd8d13087e343c3d7923f09e6140c3e592071012344445691ff009215d2011c013070600043da8023006a000c0a781f30182021c0ce8c6c806b07cc060825d07062c2c04386650b0a0d6c03b40259ad205a45d6402381822602009c01300162e9c0008c55164e01d45ff81df00461f243ee800b164e2e9c03a8bff244215040d980d6802700040098c0300162ae40f6804d12162d748e588ad0f9609ea009c0010016004c3cf80c1004a2b3c54e8b2b239622ac4548825246a110c105811b02aa0c3459286b5242d0096000804d015a009427989250e6e2e249d8803501c21f1c91a81c719322e9201ac00b00ea11649474025800202b40268025006a2eac57188ad0f964e4c21f8b9e806b0004026807518b2472c3c688ad0f9605cc0dc94990b350096056804d029a31640548baa8027002c008831516220004623804d172e01d4009923f00bd004e0088b971a2e1f2c45691cb1a350046000804d00160e9c0088013066200940f0844718aa2c9c5d3807500461f2c42383a8804b004c198801100020134005844718aa2c9c5d38075087e34e405a91650086358a011c04d247e0b12009c01100162b6c0088001009a004c2238c55174e0d4495b4011809a008c03d84f30ba2004400080c1001600340128043006a199415b89d1013a0db4555403589e61e5c43285770e3e10ec903843f04990096026802300f615a441e4023874e00041a2401180161e540088569074e000402683450ba201ec29d84f3124a1cdc21f93b11a6e2c9420a87788023111c01a4001804a0e9c31f80c10896013400880e901d61e7405e80c1002203ac3ce80e9004a00d422580231656000405a843f1a79008e060801101d61e743b08781004a0e9c31f844b009a008c0f583b1108a20b400080b1037202d48fe895f0422504421f8cd480030094060801101d61e041d3863f009a07ac1d888490f9a0004072806d0ffd008e593872f0d7e148c07b8db906d62c8a008c447004a112c0088b2b164e3be454e4011804a00446508071193900462258025074e18fc008806710862374420923910921f3442288e5009a38dc011807b1ac210fc69c937d06ae0a4c67a893d070e358a011c44b004a0e9c31f80671092210491c88790002013449284c7087e0d8c0f583a70466008c06a8c9306ba0c3c51040719df22de2008c44b004a0e9c31f8067108248e4026843f088e004497e8b27193a34e46b0810f01aa01b4201401181822d9406080011986111c01283a7084626640d5822723a24d8ca23801104d62e046364067809a0eac1d481eb1655012e5218123078900d60268d6900fe2eb2014c1e5172d00962238029004a345c01a88e1009a012c3688ba30a3245fa025c63f1a2e112c58881ed11c2346c04a8d131a3a0124025405f887e343a025cd1b272e54b2024cb9b154d00d6014802511c2347468d844b162218fc00080c119e21c4c2238d1713fe07b46888cc3003a02545f78d131b862a9c5869368804b111c02f847d00e200043cf80c12492198433194351986021c1198673009a019c012804900f2097c7f3882f028a012c36380a5006e037c28b8b9b078a00d2052cb770bf501e6038844b00020304a1a804d03161ce434d8079080a36fc2fd805b07d501e600080c12492062c5b582330ce6399401b807911fa291c875407995e226ec57d402580020092033c00100ce00961ac802480cf01c44758b1f028638242a488a7106601e4139936700cd01e6060804d2306441c1498fdc80e300040609249010e0e0c64280c118d9017e02685190da20602014c001018201340218cc3286a06ac3308447023a03d409883cd099500960098270804719741d48c0d109208443e6826d00da48fa00dc029004a008c00d863f00bd00a60148d65069e2ea2014cd650046006c6a380291abe1404076402981a2008c94c8d650036351c0128c011abe1404ab440259aca2ea41a7801b1752367c01182950a3214540218d671aca009494c8d18804b07d4263801b1a8e1af45d48023147601341d581e7161252f40128841108617bc3a88cdb247223743fa9211029e322c29f82111ab231fc0c1843d11da34ec60d82251d96044464f8565014a08641ee80090b79008e0388c01009a0cc40148d5f004634649138849115e006c6a38ba900f203ba038c04d066200a46af80230036351c2a380711751008e01180fd1801008e0118b290052357c198801b1a8e010c6b389ff1ac9) (q (ReplayFast.packedGroup 6 0x21443d387c10f56259c8b0801f2316004487883c906ea0ddc0028049008a460a024c32104f20ab410c866906c101160078037226631b484c810b16ca38048b5891b22e9001603485eb045e001411882ad0ffe0ed41d9880d09ce2442008d1551fc200bc03680c72132461c00885be806f2f4c74a401fa132455471188510f5600bc636801922fa461c00783af006e007a00cc02f230e003c45e918b18da460c0229155093e0ebc5e981c9003200f2022c00f117a462c84c8557072100fea2e800e805f0004017914500da426418083fb231500be007823923160ebc0008c6d17a60e3c01e8e8f06b21822007c00f230e426411c80ce801f40d418e803f0bde309416886a7008a003c017803f1eee3f845e980111c4e43c2022c02f206a4264182918b05a21a9c0228bd31c4d011600782cd007e17bc8aa8f7721e2096c9c3400fa06a426418282d1001e462a01fd03521320c14168918b0d4e03445e982f0805f426481a82ff2289007e0e490f08023175406980d9005e01441008eb3059a45541de8e8111aa42c400f878b109e1fec7178215027e342c46888d7105a066c65280f9011d0006008800106be0cd406085b48077027c0314039a4963b643ab8d4c806f1bdc123403586860752018c3390155009e17d8fce80432ffc0568044803b005c21e800a802f00749ed800b0182387400b80c1001a15e42bd801d002a009c35786ab0d622d1c3b480d7007256040108031057603a45c84027883a00342bc801d19da009c39f864d0c8a4bbc03385ab102a00c60608039084218cc01880890b12130c06f403181820054319826d048602a2013c01d1d62009a00ec01d00d5009e00a8472803b003400585790af6030400a8633047248bc116803504e202a2006c00d01823872006c01d001a005405780f5004d007600e8017001500763a3800d002a4a4c3528421083a013431f892a801b003401882ef0b3226ec060801500164a641ef801d04d2096c62c9427126d0076006803105de166400a89bb07be25d400a805d003a04ca018c0c1002a00c406882b080630054068853880430e2c1ca82e70e42193432280a50e8a19b40334017802a4a62006c00b002a005c9868645014a00340e0873b0659005e0058b170019004e25e8961098100361f180150842107421e8529078212f41a4846b0189002e01080c11c1a003400580c10042332421b82a48017003401080c10016004c01887a3002a09a40608f2100aa005c0874013804210840068015001609a4213801301ea1c2c06089ec80270054138800b801a00840608b471992005403c8421006e002c064801713c204ac0a780550012109c401851909860da40094037802a03ec010800d190e096c20e8015001200dc009c01318b500de12d804d01ca29f426a833517fa3da48a084150091003601080c1168e332400a803700f20334026803b001a03dc082876500aa49d427980091006218a006c0150396070c00689830012068a01dc0c100f20054134803f133a00ec01880ba8077030403c801504d200fc0268a8b0a2e146443d8b90806f1084060804d00f20334212841d006e46047ee916722be454404985b100760f4c42787a710b6534c60784071ee6441c309807b050500de010841d018201e4066801503760f14025847d0a361b6c01b80091006289a01bc0e9009a00dc461864107a20bfc427908f0afe41da01fc0cd00420304664811080430304322803f07be0afc17b8aa50bc2002c01080f6807f030403c80b1019a005401f82690c8a193439f8745102a014c07b80810396070c3df4053802a00fc13487450162030403c864d00a602dc91781c10106145a029c0c100f2033432680150c7e02f44968052817b18fc04180528163030403c8015007e09a4322864d275e02f421a8b62807f02c4060860f009a010c00a803f22863f7c1a680dc807f0304026841d003602c403c80430c661dbc2fc80e1007e3f740ec8683194236d496e40b18182183c0268043002a316405887470231044600a94970255043e00a826928f200541348221275d033633780cd14c5042e5218122821323140d7410580ce01fc1f840fd975a316c03a805e80330434878400d801a0062061c00d0185002e00582c081ef002c09740638016018a07ac00b063d03be005829c81db002c20240eb80163042074c00b04c5039600582fc81c3002c47d40df801613e206ec00b1a5d036e00685d681af002c5a640d5801a36a2068c00b0e71032e0058bb6817b00343bb40b1801630ea054c00b18e902060068080814b00342d1409580161b9a044c00b27a1021e006886081070034494407f801a199a03dc00b241901e6005844e80ef002c0fd40718016020a033c00d0b51017e0058b2c8093002c567404580162c9a01fc00b16550036005800c806b002c022808300b6022402f825f006a0f8c006803f0b96085c3b3404580be011401fc00b063e002c044803507c600fc02480670afa1d8c0388c89072901c6005808901b60d742c8832513be36dc1ca406787c607d41ca40498016022401a803f07c61e642be81bf0386002c044825f0572010c00a809d01ba108a01fc3e30ee61d942be92cf03820d744ef809d072900d6a26803f0846019c01a88bd0092002c9068e6d28660f941c94035807e51342118579007e08e440680670092) (ReplayFast.packedGroup 6 0x5046aa402381fa006c00f8d1d004633ec0128295070630141e7811b05ba12b4a19402580be0794000835919be35a40ab89391026494c13985fc804703f400d801f1a3a017c05980010cb20e740f2802106b2337c6b481570dc20b8449c827f10260d941244021801e4a646b1401f8002017c00d8e4103ca013432c88d90c32255c420923911ce08ec2ea85ad016621243e680e30122084442188450f2601bc039800f1ac629245228d69003e24e404b8cdf1c5e355440087fd073e4cbc3d9804f0ff2357416f811702ea115c07f401f80be0794000879312ae21146b4893919be013400d8659108248e447382111492291404b8d55265e0b7c4128d4b1eb20484185401b9ad2000400d8d1d001e358c026881f003e0034602401f80be000400d8d1d12ae21243f688450fba1e4c651807301fa07945229547156224e43dd813b014e337c1df88f516c234fa00dcca300be01bc07e807503ca003c6b18a49148a000402687a103f21b9466f922f001a35a40ab839b0dc204fc00a8c05000a046c01a893927fe09542f885f70cea092435c861514bd005e0908d4a801f15a4519800f09e60092007c05f000235a457188b31096229c91c81ed009a003c91380391a3a17bc2fc8c5b06b21b9465180b32a220aa2007cd69069a0cc402f80011ad22b8c45688d3114e48e40268c5b002e02cc154800f00c1005e65186e50c7d0036021800d1ad1003e2f79510801b00340218d1d087a003a008c1e7076221143ee8a371d05003e0218011003601340fa800100be079c1aa83b1108e234c4209239109221e43e68845105a223c1cb8a49148a003c69f8233016a48fc47a83cb25f23aec318807300de0f842fb85f10c2e0a4c078809326fa005ca6a8d55077e504c09d8cdf1792083200dc0431759005e1aa84ff028205eca129405041900360068043087a003c6b4400d809a4a6400a800507060cc43d0804306b2017c00b92cf188613cc6b4843d001a07940008d3f1aaa337c5248cfb02ae291431c86350cae02d436f831b05c226e49f8827f10ea3cd438b817726e9005e021804d0da235a494c80b92532005400287a1004d0006000801a8023000411f400f8002032a006c00117cd002e00580430da200540058c6d117a476411c8e65006e12ec259800d014626d2006c04d0c6e2d4c23e808d10a21eac42c87c1109e21f43d381290ef6069c0d28c6d010e03541768871001e142a005c01500160224176400b802a31b445e91d904723994036801100161d8c3b9800d0cfa249c31b8ded10a21eac42c87c1109e21f43d3877b092601b41518c6d006e013436381310966003c84890870a1651442f384c707f1002e000801100da0054636823900160ecc098839506c21b2408f86cb04d601fc6174011802a31b445e91d90472399401b804d0382074408085ed11c62084098802d0c6e1dec23e84b31bda1c9c427885910a21e9c43e87c10f56003c84890870a163a2c03e908e801f1c9c02680050b5a0a6c1298fcf1fb2259c7458fd500fa3f5a006c2390766040a005c01518da249c29b811f0cd20e52001c04300061e640508c9b087a005a001c021001e000c1ed800b252a0034026801f01320044011802b098254148ff894505c60b1c1358250805700041ec83db00160adc25485170056052448b80ee8057145c005929516ee030c1f781630f36036a011c0ed00e2008c5ec805b16ed0086099800f80060f6402184b7001e004e00080fb011209ba007c00b0086003c1c2879b0e921c744f1802a801f000400184b70962010c10d80130e12362a001c00b0086008426184bd08d202240178003001e0d8400587ff16c9003e00080431042002c0018089252a0adc0268669000a003c00d91db013500be005802109860adc01783850f36250402c402f8086002c01084c3097a11a40008089001601e4217804d1516003c5ce908880430084099800d005e54146ee402f898a131c26a804d098a000c5b881f1082e1dd4187825b144100860058423001a0084017950500b100be2568033009a00ba019c001085e01e2017c2e305950086019800d095a002c15b8423005e01348978a0b1b16010c21d8020806712b400a8423252a0adc008842f082209741ae86690b2500be08380432a0a47fc4a789450d620b8c1c282b5085e01dc01d8056801b00f4019800d095a013401740338002485c3cd838f043600cc1b38bd3071d00f638f94330a660e3c0df879b245e005490b4033805e00cc51192b30e4d00ce38f80330a6a0104546879b242d00ce0178be10a361cbc23e94df0146233c50582cb225e1c9c729801508c612b442a88311b16228c2a980ad012900be04c8b9102120054418840d0021009e0008d470c76044c6a5401f9722005446d40198002183a008c00100f1003e00788bd09f9003e002829b001e0c047e8400f8d6a0014007940f05da0a6c013877b000a16942ab8bd3129e07247e9803d15a204347d9400f847247c427e800508460a6c2d2927306de009a002c0051eee03d40074005802200148a2802f04ce4264007803707750046036802f000a09c40638c58800b00bc008918b001e0014023909900da031c6368a2322ea106c8b591830a3a0bec89981c9273604241358c52802300fc002c01922fa00bc84c85b3006601b4063918722aa388c636884f10b2))) (q (ReplayFast.packedGroup 4 0x108c10b84b512a24762006cc6d16ca4a2c9398aa30d89002e17a82ff013a421a004c0430012002c098800d00061b2c009400b8012013416e800b200a0bcc04e9022801704cc004c01513e2010c0058008801b010c9008009800604c2003cbad000e00241a38d1c8013003c6b182db000f00241ca800709e6003c1f18d628013003c0068d62800f017c0f2800f1ac60004026800700220a540048d1d0f2631245328d550a1a005a004c00700220c4c0048cfb070603d40328c048023001c008800f1ac6017c026800d180a02b47974011802a003c6b1800d180a022408d89f08013003c6b1801b00220064004800d06b235a4602803119bd006600d8011000e017c0f280211a96006466f939d003d00660078d6300be00041ac8c5b003235a42fc890501ce3e02010c01b0022001c000812102ce1f64414801f06b2316c0b58d68803f337c1708ca51ad10046003805f00020134008401b800e017c000804d0042004668e87930021001e0078d6300be03f400d80b3003e34740118d5d000e33ec0bc929900be07941ac8cdf017e35a2003c0231aba03f400d801f1a3a017c0598001073a0794003835919be35a40ab813f127206f40b883831809001e0118d5d0036007c68e800f1ac6017c059839d03ca0a541c18c05079e046c0b8850d000e) (q (ReplayFast.packedGroup 2 0x2c14d83788017002404e804d210e03cc84a811500162eec11c87470d6a010c6368f9d17c600349cc808b001e1b4c2e5863708465344250802916ca0e140758bf119de05ec604400f822a2f8c84a809d210e1d0c397880d0d4a424409b848b010a147484780a31cd900363a3873d0e86010c36586c9001a) (ReplayFast.packedGroup 1 0x7402680050006001c31d80008007010c0058003079a0022005c04d0012045404e874705a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36600 : (runProg 6 (evenMask 217) (s36600,get4 s36600 0) p36600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h94 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7036 u70 70),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4482,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R (R Z5154 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2673 u36 36),(R Z6080 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3701,(R Z7199 u82 82),(R Z188 u76 76)⟩,⟨(R Z1071 u86 86),Z4708,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2138,Z5440,Z2138,Z2138⟩,⟨Z2881,Z6288,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R Z7402 u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1303 26),Z4837,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2254,(R Z5691 u124 124),Z2254,Z2254⟩,⟨Z3093,Z6607,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R (R Z7561 u88 88) u110 110),(R u79 Z647 79)⟩,⟨Z1499,(R Z4961 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z5834,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6875,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7081,(R u65 Z28 65)⟩,⟨Z952,Z4542,Z952,Z952⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5190 u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2731 113),Z6131,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R Z7218 u82 82),(R u65 Z237 65)⟩,⟨Z1129,(R Z4744 u76 76),Z1129,Z1129⟩,⟨Z2154,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6363 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3992,(R Z7485 u110 110),(R u26 Z475 26)⟩,⟨Z1376,(R (R Z4861 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2303,Z5728,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4206,Z7685,(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5863,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7104,(R u1 Z45 1)⟩,⟨Z977,(R (R (R Z4582 u36 36) u100 100) u124 124),Z977,Z977⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5254,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2781,(R Z6172 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3793,(R Z7256 u82 82),(R u79 Z334 79)⟩,⟨(R u22 Z1185 22),Z4764,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2185 u110 110),(R Z5504 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u26 Z2980 26),Z6428,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R (R Z7508 u88 88) u110 110),(R u15 Z519 15)⟩,⟨Z1402,Z4891,Z1402,Z1402⟩,⟨Z2355,(R (R Z5768 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3214,(R (R Z6750 u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z743 79),Z4320,(R Z7839 u110 110),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R Z5976 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R Z6934 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R Z7169 u110 110),(R u65 Z126 65)⟩,⟨Z1005,Z4656,Z1005,Z1005⟩,⟨Z2109,Z5294,Z2109,Z2109⟩,⟨(R u127 Z2837 127),(R Z6224 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z376 u40 40),Z3858,(R Z7290 u82 82),(R Z376 u40 40)⟩,⟨(R u26 Z1236 26),Z4801,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2229,Z5627,Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6548,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z585,(R Z4090 u76 76),(R Z7537 u88 88),Z585⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z4917 u76 76),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6779 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4428,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5099,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z6043 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R (R Z6957 u70 70) u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3514,(R Z7041 u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4500,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),Z5172,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u124 124),(R (R Z6088 u70 70) u110 110),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3710,(R (R Z7203 u82 82) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),Z4718,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2142,Z5451,Z2142,Z2142⟩,⟨(R u104 Z2888 104),(R Z6296 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7408 u88 88),(R u65 Z446 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z4845,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R Z2263 u36 36),Z5702,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,Z6619,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),Z4164,(R Z7565 u88 88),(R u79 Z658 79)⟩,⟨(R u94 Z1542 94),(R Z4965 u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2518 49),Z5844,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6882,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7086 u88 88),(R u65 Z32 65)⟩,⟨Z964,(R (R Z4560 u36 36) u100 100),Z964,Z964⟩,⟨Z1990,Z5215,Z1990,Z1990⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3759,(R Z7225 u82 82),(R u22 Z250 22)⟩,⟨Z1154,(R Z4748 u76 76),Z1154,Z1154⟩,⟨Z2164,(R Z5486 u124 124),Z2164,Z2164⟩,⟨(R u113 Z2952 113),(R Z6380 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,Z4004,(R Z7491 u88 88),Z492⟩,⟨Z1389,(R (R Z4865 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2319,Z5740,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6700 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4228,Z7758,(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1627 u30 30),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2540 113),(R Z5869 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R (R Z6912 u70 70) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3618,Z7117,(R (R Z87 u70 70) u82 82)⟩,⟨Z981,(R (R Z4587 u36 36) u100 100),Z981,Z981⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5264,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2791 102),(R (R Z6179 u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R Z7264 u82 82),(R u79 Z343 79)⟩,⟨Z1191,Z4769,Z1191,Z1191⟩,⟨Z2191,(R Z5508 u124 124),Z2191,Z2191⟩,⟨Z2997,Z6448,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4046,(R Z7522 u88 88),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R Z4896 u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2364,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2364,Z2364⟩,⟨(R Z3224 u110 110),(R Z6756 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4341,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5056 u76 76) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z5996,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R Z6943 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R (R Z7174 u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4667 u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2115,Z5300,Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z6236,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3863,(R Z7308 u88 88),(R u104 Z386 104)⟩,⟨Z1277,Z4808,Z1277,Z1277⟩,⟨Z2236,(R Z5645 u124 124),Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z6559,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z590,(R Z4106 u76 76),(R Z7543 u88 88),Z590⟩,⟨(R Z1469 u30 30),(R Z4922 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z6794 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4440,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),Z5124,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6048 u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z6972 u70 70),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R (R Z7049 u82 82) u110 110),(R u65 Z20 65)⟩,⟨Z917,Z4510,Z917,Z917⟩,⟨(R u102 Z1901 102),(R Z5176 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6100 u70 70),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R (R Z7209 u82 82) u88 88),(R u1 Z200 1)⟩,⟨(R u22 Z1083 22),(R Z4733 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2146,Z5461,Z2146,Z2146⟩,⟨(R u104 Z2899 104),Z6316,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3959,Z7421,(R u65 Z452 65)⟩,⟨Z1361,(R (R Z4849 u36 36) u100 100),Z1361,Z1361⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5710 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),Z6656,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4174,Z7604,Z671⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z4989 u76 76) u124 124),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2527 113),Z5849,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6893 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R (R Z7091 u88 88) u110 110),(R u1 Z37 1)⟩,⟨Z969,(R (R Z4570 u36 36) u100 100),Z969,Z969⟩,⟨(R u104 Z2006 104),Z5219,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2750,Z6151,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3763,(R Z7235 u82 82),Z300⟩,⟨Z1174,Z4753,Z1174,Z1174⟩,⟨Z2171,Z5493,Z2171,Z2171⟩,⟨(R u113 Z2958 113),(R Z6392 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4012 u36 36) u100 100),(R Z7498 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,Z4879,Z1394,Z1394⟩,⟨(R Z2343 u110 110),(R Z5750 u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,(R Z6719 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4240,Z7766,(R u15 Z730 15)⟩,⟨Z1631,(R Z5032 u76 76),Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z5902,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R (R Z6916 u70 70) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7133 u110 110),(R u1 Z91 1)⟩,⟨Z985,Z4628,Z985,Z985⟩,⟨Z2083,(R (R Z5271 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2806,(R Z6195 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3828,(R Z7282 u82 82),Z353⟩,⟨(R u22 Z1195 22),Z4777,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2212,Z5605,Z2212,Z2212⟩,⟨(R (R Z3014 u90 90) u124 124),Z6472,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4062 u76 76),(R (R Z7527 u88 88) u110 110),(R Z562 u76 76)⟩,⟨Z1411,Z4900,Z1411,Z1411⟩,⟨(R Z2372 u38 38),(R (R Z5776 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3237 63),(R Z6761 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4352,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5066,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),Z6024,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3403,(R (R Z6947 u70 70) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z149,Z3670,(R Z7185 u82 82),Z149⟩,⟨(R (R Z1022 u82 82) u88 88),Z4678,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2128,Z5307,Z2128,Z2128⟩,⟨Z2855,Z6248,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R Z7318 u88 88),(R u1 Z411 1)⟩,⟨(R Z1286 u90 90),Z4812,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R (R Z5653 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z3068 u124 124),Z6572,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4114 u76 76) u124 124),(R (R Z7553 u88 88) u110 110),(R u15 Z622 15)⟩,⟨(R u94 Z1479 94),(R (R Z4935 u76 76) u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2476 u40 40),(R Z5821 u124 124),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R Z6801 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4456,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5141,Z1809,Z1809⟩,⟨Z2652,(R Z6056 u70 70),Z2652,Z2652⟩,⟨Z3460,(R Z6981 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R Z7054 u88 88),(R u65 Z24 65)⟩,⟨Z948,(R (R Z4516 u36 36) u100 100),Z948,Z948⟩,⟨Z1923,Z5184,Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6108,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3733,(R (R Z7213 u82 82) u88 88),(R u1 Z212 1)⟩,⟨(R u22 Z1092 22),(R Z4739 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2150,(R (R Z5467 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2920 49),(R Z6336 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z465 26),Z3980,Z7459,(R u26 Z465 26)⟩,⟨Z1369,Z4855,Z1369,Z1369⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5714 u36 36) u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4186,Z7651,(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5008 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z5853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7095,(R u1 Z41 1)⟩,⟨Z973,(R (R Z4577 u36 36) u100 100),Z973,Z973⟩,⟨(R u104 Z2013 104),Z5244,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u22 Z2766 22),Z6159,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R Z7251 u82 82),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),(R (R Z4758 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2178,Z5499,Z2178,Z2178⟩,⟨(R u26 Z2969 26),(R Z6399 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z512,Z4026,(R Z7503 u88 88),Z512⟩,⟨(R u26 Z1398 26),Z4886,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2349,(R (R Z5764 u36 36) u100 100),Z2349,Z2349⟩,⟨(R Z3203 u30 30),Z6735,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4248 u124 124),Z7790,(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),(R Z5044 u76 76),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),(R Z5956 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R Z6930 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7159 u110 110),(R u65 Z115 65)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z2104,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2104,Z2104⟩,⟨(R u63 Z2815 63),(R Z6204 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,Z3832,(R Z7286 u82 82),Z364⟩,⟨Z1201,Z4781,Z1201,Z1201⟩,⟨Z2219,(R (R Z5613 u36 36) u100 100),Z2219,Z2219⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨Z578,(R Z4076 u76 76),(R Z7531 u88 88),Z578⟩,⟨Z1425,(R Z4906 u76 76),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),Z6767,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4362 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1755 102),Z5090,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2610 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R Z6953 u70 70) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3686,(R Z7190 u82 82),(R Z165 u36 36)⟩,⟨Z1063,Z4694,Z1063,Z1063⟩,⟨Z2134,(R (R Z5433 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2870,Z6264,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z423 1),Z3877,Z7395,(R u1 Z423 1)⟩,⟨(R u26 Z1296 26),Z4833,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2246,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2246,Z2246⟩,⟨Z3086,(R Z6588 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),Z4124,(R (R Z7557 u88 88) u110 110),(R u15 Z634 15)⟩,⟨Z1490,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1490,Z1490⟩,⟨(R u104 Z2497 104),Z5828,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3260 127),(R Z6805 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4464 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),(R (R Z5150 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R Z6068 u70 70),Z2665,Z2665⟩,⟨Z3467,(R Z7030 u70 70),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z7038 u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4486,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2680,(R Z6083 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3703,(R Z7200 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z4712,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2139,(R Z5441 u124 124),Z2139,Z2139⟩,⟨(R Z2883 u40 40),Z6292,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R Z7403 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1304 26),(R (R Z4839 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2255,Z5694,Z2255,Z2255⟩,⟨Z3094,Z6611,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R (R Z7562 u88 88) u110 110),(R u79 Z648 79)⟩,⟨(R u94 Z1529 94),(R Z4962 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),(R Z5835 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z6877,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7082 u88 88),(R u65 Z29 65)⟩,⟨Z953,(R Z4548 u124 124),Z953,Z953⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5191,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2732 113),Z6132,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z7222 u82 82),(R u65 Z239 65)⟩,⟨Z1130,(R Z4745 u76 76),Z1130,Z1130⟩,⟨Z2155,(R (R Z5472 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6364 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z476 26),Z3998,Z7486,(R u26 Z476 26)⟩,⟨Z1382,(R (R Z4862 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2304,Z5733,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z6691 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4208,Z7686,(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z5864 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u124 124),(R (R Z6908 u70 70) u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7108,(R u65 Z63 65)⟩,⟨Z978,(R (R (R Z4584 u36 36) u100 100) u124 124),Z978,Z978⟩,⟨(R u104 Z2065 104),Z5255,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u102 Z2782 102),(R Z6174 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z7259 u82 82),(R u79 Z335 79)⟩,⟨(R u22 Z1186 22),Z4765,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2187 u110 110),Z5505,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u26 Z2981 26),Z6432,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,(R Z7509 u88 88),(R u15 Z524 15)⟩,⟨Z1404,(R Z4892 u124 124),Z1404,Z1404⟩,⟨Z2358,(R (R Z5769 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u94 Z3216 94),(R Z6751 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4330 u36 36) u100 100),(R Z7844 u110 110),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5052 u76 76) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z5980,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z6936 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z7171,(R u65 Z127 65)⟩,⟨Z1006,Z4660,Z1006,Z1006⟩,⟨Z2110,Z5295,Z2110,Z2110⟩,⟨(R u127 Z2840 127),(R Z6227 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z377 u40 40),Z3859,(R Z7291 u82 82),(R Z377 u40 40)⟩,⟨Z1261,Z4802,Z1261,Z1261⟩,⟨Z2230,Z5635,Z2230,Z2230⟩,⟨(R u63 Z3036 63),Z6552,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z586,(R Z4096 u76 76),(R Z7538 u88 88),Z586⟩,⟨Z1447,(R Z4918 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5785 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6789 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4430 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R Z5100 u124 124),Z1783,Z1783⟩,⟨(R u113 Z2632 113),(R Z6044 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3445,(R (R Z6958 u70 70) u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,(R Z7043 u82 82),(R u1 Z15 1)⟩,⟨(R u26 (R u22 Z875 22) 26),Z4504,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1897,Z5173,Z1897,Z1897⟩,⟨(R Z2696 u100 100),(R Z6091 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3716,(R (R Z7205 u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1079 22),Z4720,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2143,(R Z5452 u124 124),Z2143,Z2143⟩,⟨(R u104 Z2891 104),Z6300,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7409 u88 88),(R u65 Z447 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z4846,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R Z2266 u36 36),(R Z5703 u124 124),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3124,Z6623,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7566 u88 88),(R u79 Z659 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z4980 u76 76),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2524 49),(R Z5845 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7087 u88 88),(R u65 Z34 65)⟩,⟨Z965,(R (R Z4561 u36 36) u100 100),Z965,Z965⟩,⟨(R Z2001 u40 40),Z5216,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3760,(R Z7228 u82 82),(R u22 Z259 22)⟩,⟨Z1167,(R (R Z4749 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2165,Z5490,Z2165,Z2165⟩,⟨(R u113 Z2953 113),(R Z6384 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4006,(R Z7493 u88 88),Z503⟩,⟨Z1390,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1390,Z1390⟩,⟨Z2338,Z5744,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6713 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4232,(R Z7759 u110 110),(R u15 Z726 15)⟩,⟨(R Z1628 u30 30),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2541,Z5870,Z2541,Z2541⟩,⟨Z3320,(R (R (R Z6913 u70 70) u82 82) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7129,Z88⟩,⟨Z982,(R (R Z4588 u36 36) u100 100),Z982,Z982⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5265,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2793 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7270 u82 82),(R u79 Z344 79)⟩,⟨Z1192,Z4772,Z1192,Z1192⟩,⟨Z2197,Z5591,Z2197,Z2197⟩,⟨Z3008,Z6456,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),Z4048,(R Z7523 u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1408 26),Z4897,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2367,(R (R Z5773 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z6758 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4343,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z5999,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z6944 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7175 u82 82),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4668 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2116,Z5304,Z2116,Z2116⟩,⟨(R u127 Z2849 127),(R Z6240 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3864,(R Z7311 u88 88),(R u104 Z397 104)⟩,⟨(R Z1282 u90 90),Z4809,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z5647,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6563,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z591,(R Z4108 u76 76),(R Z7544 u88 88),Z591⟩,⟨(R Z1470 u30 30),(R Z4926 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2466,Z5818,Z2466,Z2466⟩,⟨(R u127 Z3253 127),(R Z6796 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4444,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5128 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6051 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R Z6977 u70 70),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R Z7050 u82 82),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4513 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z1905 102),Z5177,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2700,(R Z6103 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3724,(R (R Z7210 u82 82) u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1086 22),(R Z4734 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2147,(R Z5462 u124 124),Z2147,Z2147⟩,⟨(R u104 Z2902 104),Z6319,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z455,(R Z3974 u76 76),Z7424,Z455⟩,⟨Z1363,Z4852,Z1363,Z1363⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5711 u36 36) u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3128 63),(R Z6659 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,Z4176,Z7626,Z680⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),(R Z5850 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z6895 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7092 u88 88),(R u1 Z38 1)⟩,⟨Z970,(R (R Z4572 u36 36) u100 100),Z970,Z970⟩,⟨(R u104 Z2007 104),(R Z5220 u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2753,Z6152,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R Z7236 u82 82),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4755,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z5495,Z2172,Z2172⟩,⟨Z2961,(R Z6393 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4018,(R Z7499 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R Z4881 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2344 u110 110),(R (R Z5761 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3199 u30 30),(R Z6721 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z731 15),Z4242,Z7767,(R u15 Z731 15)⟩,⟨(R u94 Z1644 94),(R (R Z5034 u76 76) u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2545 49),Z5914,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R (R Z6918 u70 70) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7136,(R u1 Z92 1)⟩,⟨Z986,Z4632,Z986,Z986⟩,⟨Z2084,(R (R Z5272 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2808 63),(R Z6196 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,Z3829,(R (R Z7283 u82 82) u110 110),Z354⟩,⟨(R u22 Z1196 22),Z4778,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2214,(R Z5606 u124 124),Z2214,Z2214⟩,⟨(R (R Z3015 u90 90) u124 124),Z6476,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z567,(R Z4064 u76 76),(R Z7528 u88 88),Z567⟩,⟨Z1412,(R Z4901 u124 124),Z1412,Z1412⟩,⟨(R Z2373 u38 38),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3238 63),(R Z6762 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4354,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5069,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z6028,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z6949 u70 70) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R Z7186 u82 82),Z152⟩,⟨Z1023,Z4680,Z1023,Z1023⟩,⟨Z2130,(R Z5308 u124 124),Z2130,Z2130⟩,⟨Z2859,Z6255,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7319 u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1290 26),Z4827,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2242,(R (R Z5665 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3080,Z6580,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4116 u76 76) u124 124),(R Z7554 u88 88),(R u15 Z630 15)⟩,⟨(R u94 Z1480 94),(R Z4953 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2477,Z5823,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R (R Z6802 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4458,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),Z5144,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2654,(R Z6063 u70 70),Z2654,Z2654⟩,⟨Z3463,(R Z6999 u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R Z7068 u88 88),(R u65 Z25 65)⟩,⟨Z949,Z4522,Z949,Z949⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5186,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2717 49),(R Z6115 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R (R Z7214 u82 82) u88 88),(R u1 Z213 1)⟩,⟨(R u22 Z1095 22),(R Z4740 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2151,(R (R Z5468 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2921 49),Z6344,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z471 26),Z3982,(R Z7479 u110 110),(R u26 Z471 26)⟩,⟨Z1370,Z4856,Z1370,Z1370⟩,⟨Z2295,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6675 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4188,Z7680,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5009 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5855 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R (R Z6902 u70 70) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7097,(R u1 Z42 1)⟩,⟨Z974,(R (R Z4578 u36 36) u100 100),Z974,Z974⟩,⟨Z2029,(R Z5245 u124 124),Z2029,Z2029⟩,⟨(R u22 Z2768 22),Z6163,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R Z7253 u82 82) u110 110),(R u15 Z320 15)⟩,⟨Z1181,Z4760,Z1181,Z1181⟩,⟨Z2182,Z5500,Z2182,Z2182⟩,⟨(R u26 Z2972 26),Z6404,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4030,(R Z7504 u88 88),(R u15 Z513 15)⟩,⟨Z1399,(R Z4887 u124 124),Z1399,Z1399⟩,⟨Z2351,(R (R Z5765 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3208,Z6747,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z737 15),Z4250,Z7807,(R u15 Z737 15)⟩,⟨Z1659,(R Z5047 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z5959,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z6931 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7162,(R u65 Z116 65)⟩,⟨Z990,Z4646,Z990,Z990⟩,⟨Z2105,(R (R Z5276 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u63 Z2820 63),(R Z6212 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z365,Z3842,(R (R Z7287 u82 82) u110 110),Z365⟩,⟨Z1202,(R Z4782 u124 124),Z1202,Z1202⟩,⟨Z2223,(R (R Z5614 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3019 63),Z6539,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z579,(R Z4080 u76 76),(R Z7533 u88 88),Z579⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4910 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z6774,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4364 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1756 102),(R (R Z5092 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2621 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R (R Z6954 u70 70) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3688,(R Z7192 u82 82),(R Z167 u36 36)⟩,⟨Z1064,Z4696,Z1064,Z1064⟩,⟨Z2135,Z5436,Z2135,Z2135⟩,⟨Z2872,Z6272,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z424 1),Z3878,(R Z7398 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1297 26),Z4834,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2248,(R (R Z5671 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3087,Z6595,Z3087,Z3087⟩⟩,⟨⟨Z643,Z4130,(R Z7558 u88 88),Z643⟩,⟨Z1491,(R Z4958 u76 76),Z1491,Z1491⟩,⟨(R u104 Z2498 104),Z5829,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4470,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,(R (R Z5151 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R Z6071 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R (R Z7033 u70 70) u110 110),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R (R Z7039 u82 82) u88 88),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4494,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5156 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2686,(R Z6084 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R Z190 u100 100),Z3704,(R Z7201 u82 82),(R Z190 u100 100)⟩,⟨(R Z1074 u86 86),(R Z4714 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2140,Z5442,Z2140,Z2140⟩,⟨(R Z2884 u40 40),(R Z6294 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R Z7406 u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1308 26),Z4842,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2258,(R Z5696 u124 124),Z2258,Z2258⟩,⟨Z3095,Z6612,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4150 u36 36) u100 100),(R (R Z7563 u88 88) u110 110),(R u79 Z656 79)⟩,⟨(R u94 Z1530 94),(R Z4963 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2516 49),Z5838,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),(R Z6878 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7083 u88 88),(R u65 Z30 65)⟩,⟨Z960,Z4550,Z960,Z960⟩,⟨Z1977,Z5211,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6135,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3756,(R (R Z7223 u82 82) u110 110),(R Z244 u70 70)⟩,⟨Z1135,(R Z4746 u76 76),Z1135,Z1135⟩,⟨Z2156,Z5481,Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z6368 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4000,Z7488,(R u26 Z478 26)⟩,⟨Z1387,(R (R Z4863 u36 36) u100 100),Z1387,Z1387⟩,⟨Z2314,Z5735,Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R Z6695 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4214 u36 36) u100 100),Z7754,(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z5865,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z6909 u70 70) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7113,(R u65 Z65 65)⟩,⟨Z979,(R (R Z4585 u36 36) u100 100),Z979,Z979⟩,⟨(R u104 Z2066 104),(R Z5256 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2787 102),(R Z6176 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7260 u82 82),(R u79 Z340 79)⟩,⟨Z1188,(R Z4766 u124 124),Z1188,Z1188⟩,⟨(R Z2188 u110 110),(R Z5506 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u26 Z2984 26),(R Z6436 u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4042 u124 124),(R Z7510 u88 88),(R u15 Z531 15)⟩,⟨(R u26 Z1405 26),Z4894,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2360,(R (R Z5770 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u94 Z3218 94),(R Z6752 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4332 u36 36) u100 100),(R Z7845 u110 110),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z5991,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z6937 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z7172,(R u65 Z128 65)⟩,⟨Z1016,Z4664,Z1016,Z1016⟩,⟨Z2112,(R Z5296 u124 124),Z2112,Z2112⟩,⟨(R u127 Z2841 127),(R Z6228 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z378 u40 40),Z3860,(R Z7292 u82 82),(R Z378 u40 40)⟩,⟨Z1273,(R (R Z4803 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2231,(R Z5636 u124 124),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R Z6555 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z588,(R Z4098 u76 76),(R Z7541 u88 88),Z588⟩,⟨Z1467,(R (R Z4919 u76 76) u124 124),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6791,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4432 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),Z5101,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6046 u70 70) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z6967 u70 70) u110 110),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7044 u82 82),(R u1 Z18 1)⟩,⟨(R u26 (R u22 Z881 22) 26),(R Z4506 u124 124),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u102 Z1899 102),Z5174,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6092 u70 70),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z194,Z3718,(R (R Z7206 u82 82) u88 88),Z194⟩,⟨(R u22 Z1080 22),(R Z4724 u124 124),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2144,(R (R Z5454 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2896,Z6302,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z449 65),Z3895,(R Z7410 u88 88),(R u65 Z449 65)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z4847 u124 124),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2269,(R Z5705 u124 124),Z2269,Z2269⟩,⟨(R u63 Z3125 63),Z6624,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4170,Z7573,(R u79 Z660 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z5846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z6887 u70 70) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7089 u88 88),Z35⟩,⟨Z966,(R (R Z4564 u36 36) u100 100),Z966,Z966⟩,⟨(R Z2002 u40 40),Z5217,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2744 113),Z6147,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3761,(R Z7233 u82 82),(R u22 Z261 22)⟩,⟨Z1168,(R Z4750 u76 76),Z1168,Z1168⟩,⟨Z2166,Z5491,Z2166,Z2166⟩,⟨(R u113 Z2955 113),(R (R Z6387 u88 88) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4008,(R Z7496 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R (R Z4867 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2340,Z5747,Z2340,Z2340⟩,⟨Z3175,(R (R Z6714 u70 70) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),Z4236,Z7762,(R u15 Z727 15)⟩,⟨(R Z1629 u30 30),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),(R Z5872 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R (R Z6914 u70 70) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7131,(R u1 Z89 1)⟩,⟨Z983,Z4624,Z983,Z983⟩,⟨(R u104 Z2076 104),(R (R Z5269 u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2796 102),(R Z6184 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R (R Z7279 u82 82) u110 110),(R u79 Z346 79)⟩,⟨(R u22 Z1193 22),Z4773,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2198,(R (R Z5598 u36 36) u100 100),Z2198,Z2198⟩,⟨(R Z3012 u124 124),Z6460,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4052 u76 76),(R Z7525 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1409 26),Z4898,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2369 u38 38),(R (R Z5774 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3233 63),(R Z6759 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4344,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5061,Z1712,Z1712⟩,⟨(R Z2593 u82 82),Z6008,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R Z6945 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z7176 u82 82),Z141⟩,⟨(R Z1020 u82 82),Z4672,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2121,(R Z5305 u124 124),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6244,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3866,(R Z7315 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1283 u90 90),Z4810,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,(R Z5648 u124 124),Z2238,Z2238⟩,⟨(R u127 Z3062 127),Z6568,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R Z4110 u76 76),(R Z7545 u88 88),Z618⟩,⟨(R Z1471 u30 30),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2467,Z5819,Z2467,Z2467⟩,⟨(R u127 Z3254 127),(R Z6798 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4452,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z5135,Z1791,Z1791⟩,⟨Z2645,(R Z6052 u70 70),Z2645,Z2645⟩,⟨Z3456,(R Z6979 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7051 u82 82),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4514 u36 36) u100 100),Z940,Z940⟩,⟨(R u102 Z1906 102),Z5180,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2705 49),(R Z6104 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3726,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u1 Z206 1)⟩,⟨(R u22 Z1088 22),(R Z4736 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2148,(R (R Z5465 u36 36) u100 100),Z2148,Z2148⟩,⟨(R Z2907 u88 88),Z6320,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,(R Z3976 u76 76),Z7429,Z459⟩,⟨Z1364,Z4853,Z1364,Z1364⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5712 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3136 63),(R Z6660 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z686,Z4180,Z7631,Z686⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5000 u76 76) u124 124),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z5851,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z6899 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7093 u88 88),(R u1 Z39 1)⟩,⟨Z971,(R (R Z4574 u36 36) u100 100),Z971,Z971⟩,⟨(R u104 Z2009 104),Z5221,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u22 Z2757 22),(R Z6155 u110 110),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z7237 u82 82),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4756,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2176,Z5496,Z2176,Z2176⟩,⟨Z2965,(R Z6394 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),Z4022,(R Z7500 u88 88),(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),Z4884,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2345 u110 110),(R (R Z5762 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3200 u30 30),(R Z6729 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z732 15),Z4244,Z7768,(R u15 Z732 15)⟩,⟨(R u94 Z1645 94),(R Z5037 u76 76),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2546 49),Z5918,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z6920 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7144,(R u1 Z103 1)⟩,⟨Z987,Z4634,Z987,Z987⟩,⟨Z2096,(R (R Z5273 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u63 Z2811 63),(R Z6200 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z356,Z3830,(R Z7284 u82 82),Z356⟩,⟨(R u22 Z1197 22),Z4779,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2217,(R (R Z5609 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z3016 u90 90),Z6492,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z569,(R Z4070 u76 76),(R Z7529 u88 88),Z569⟩,⟨Z1413,Z4902,Z1413,Z1413⟩,⟨(R Z2374 u38 38),(R (R Z5778 u36 36) u100 100),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3239 63),(R Z6763 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4356,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),Z5070,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6031 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z6950 u70 70) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3683,(R Z7187 u82 82),Z158⟩,⟨(R u22 Z1025 22),(R Z4686 u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2131,(R Z5310 u124 124),Z2131,Z2131⟩,⟨Z2860,Z6256,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3875,Z7340,(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),(R (R Z4828 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2243,(R (R Z5668 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3082,Z6584,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z631 15),(R Z4118 u76 76),(R Z7555 u88 88),(R u15 Z631 15)⟩,⟨(R u94 Z1481 94),(R Z4954 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2478 u40 40),Z5824,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R Z6803 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4460,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5145,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,(R Z6064 u70 70),Z2656,Z2656⟩,⟨Z3464,(R Z7007 u70 70),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,Z7077,(R u65 Z26 65)⟩,⟨Z950,Z4534,Z950,Z950⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5187,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2719 49),(R Z6116 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7215 u82 82),(R u65 Z232 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2152,(R (R Z5469 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u49 Z2926 49),(R Z6352 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z472,Z3984,Z7481,Z472⟩,⟨Z1371,(R Z4857 u124 124),Z1371,Z1371⟩,⟨Z2300,(R (R Z5716 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6676 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4194,Z7681,(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5010 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z5857,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7098,(R u1 Z43 1)⟩,⟨Z975,(R (R Z4579 u36 36) u100 100),Z975,Z975⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5248 u36 36) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u22 Z2771 22),Z6164,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7254 u82 82),(R u79 Z328 79)⟩,⟨(R u22 Z1183 22),Z4761,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2183 u110 110),(R Z5501 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2977,Z6412,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),Z4032,(R Z7506 u88 88),(R u15 Z517 15)⟩,⟨Z1400,Z4888,Z1400,Z1400⟩,⟨Z2352,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2352,Z2352⟩,⟨(R u94 Z3210 94),(R Z6748 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4252,(R Z7833 u110 110),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5049 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5964 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R (R Z6932 u70 70) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z7163 u110 110),(R u65 Z117 65)⟩,⟨Z991,Z4652,Z991,Z991⟩,⟨Z2107,Z5289,Z2107,Z2107⟩,⟨(R u63 Z2826 63),(R Z6216 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z370,Z3847,(R (R Z7288 u82 82) u110 110),Z370⟩,⟨Z1207,Z4783,Z1207,Z1207⟩,⟨Z2224,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2224,Z2224⟩,⟨(R u63 Z3023 63),Z6540,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z580,(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7534 u88 88),Z580⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3245 63),Z6776,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4422,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1757 102),Z5095,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),(R Z6040 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R (R (R Z6955 u70 70) u88 88) u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z173,Z3697,(R Z7193 u82 82),Z173⟩,⟨Z1065,(R Z4704 u124 124),Z1065,Z1065⟩,⟨Z2136,Z5438,Z2136,Z2136⟩,⟨Z2877,Z6276,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7399 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1298 26),Z4835,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2249,(R Z5685 u124 124),Z2249,Z2249⟩,⟨Z3088,Z6596,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z645 79),Z4132,(R Z7559 u88 88),(R u79 Z645 79)⟩,⟨Z1492,(R Z4959 u76 76),Z1492,Z1492⟩,⟨(R Z2503 u110 110),Z5832,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3262 127),Z6826,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z811,(R (R Z4474 u36 36) u100 100),Z811,Z811⟩,⟨Z1871,(R (R Z5152 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2670 u36 36),(R Z6072 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,(R Z7034 u70 70),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R Z7040 u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4498,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),Z5168,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6087 u70 70) u110 110),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3706,(R (R Z7202 u82 82) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z4716 u124 124),Z1075,Z1075⟩,⟨Z2141,Z5450,Z2141,Z2141⟩,⟨Z2886,(R Z6295 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R (R Z7407 u88 88) u110 110),(R u65 Z441 65)⟩,⟨(R (R u26 Z1309 26) u30 30),Z4844,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2261,(R Z5700 u124 124),Z2261,Z2261⟩,⟨Z3096,(R Z6615 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4152 u36 36) u100 100),(R Z7564 u88 88),(R u79 Z657 79)⟩,⟨(R u94 Z1536 94),(R (R Z4964 u76 76) u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2517 49),Z5843,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),Z6881,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7085 u88 88),(R u65 Z31 65)⟩,⟨Z961,(R (R Z4558 u36 36) u100 100),Z961,Z961⟩,⟨Z1989,(R (R Z5212 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z6136,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3758,(R Z7224 u82 82),Z249⟩,⟨Z1153,(R Z4747 u76 76),Z1153,Z1153⟩,⟨Z2162,Z5484,Z2162,Z2162⟩,⟨(R u113 Z2947 113),(R Z6372 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z4002,(R Z7489 u88 88),Z481⟩,⟨Z1388,(R (R Z4864 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2318,(R Z5736 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6696 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4216 u36 36) u100 100),(R Z7755 u110 110),(R u94 Z709 94)⟩,⟨Z1606,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z5867,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R (R Z6911 u70 70) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7114 u110 110),(R u65 Z70 65)⟩,⟨Z980,(R (R Z4586 u36 36) u100 100),Z980,Z980⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5258 u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2790,(R (R Z6178 u82 82) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R Z7263 u82 82),(R u79 Z341 79)⟩,⟨Z1190,Z4767,Z1190,Z1190⟩,⟨Z2189,Z5507,Z2189,Z2189⟩,⟨Z2986,Z6444,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),(R Z4044 u124 124),(R Z7511 u88 88),(R u79 Z550 79)⟩,⟨(R u26 Z1406 26),Z4895,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2361,(R (R Z5771 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u94 Z3221 94),(R Z6754 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4340,Z7847,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5054 u76 76) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z5992,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,(R Z6941 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R Z7173 u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4665 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,Z5297,Z2113,Z2113⟩,⟨(R u127 Z2846 127),(R Z6232 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z379 u40 40),Z3861,(R Z7307 u88 88),(R Z379 u40 40)⟩,⟨Z1274,Z4806,Z1274,Z1274⟩,⟨Z2235,Z5640,Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z6556 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z589,(R Z4100 u76 76),(R (R Z7542 u88 88) u110 110),Z589⟩,⟨(R Z1468 u30 30),(R Z4920 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6793 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4438,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R (R Z5117 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6047 u70 70) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z6969 u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7048 u82 82),(R u65 Z19 65)⟩,⟨(R u26 (R u22 Z882 22) 26),(R Z4508 u124 124),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R u102 Z1900 102),Z5175,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6095 u70 70),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3719,(R (R Z7207 u82 82) u88 88),(R u1 Z199 1)⟩,⟨(R u22 Z1082 22),(R Z4732 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2145,Z5460,Z2145,Z2145⟩,⟨(R u104 Z2897 104),Z6312,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3907,(R Z7419 u110 110),(R u65 Z450 65)⟩,⟨Z1341,Z4848,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5709 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3126 63),Z6628,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,Z4172,Z7596,Z669⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z4988 u76 76),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2526 113),(R Z5848 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z6891 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R Z7090 u88 88),(R u1 Z36 1)⟩,⟨Z967,(R (R Z4568 u36 36) u100 100),Z967,Z967⟩,⟨(R u104 Z2004 104),Z5218,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3762,(R (R Z7234 u82 82) u110 110),(R Z269 u38 38)⟩,⟨Z1171,Z4751,Z1171,Z1171⟩,⟨Z2170,(R Z5492 u124 124),Z2170,Z2170⟩,⟨(R u113 Z2956 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4010 u36 36) u100 100),(R (R Z7497 u88 88) u110 110),(R Z507 u76 76)⟩,⟨Z1393,Z4878,Z1393,Z1393⟩,⟨(R Z2342 u110 110),(R Z5748 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3177,(R (R Z6717 u70 70) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),Z4238,(R Z7765 u110 110),(R u15 Z728 15)⟩,⟨(R Z1630 u30 30),(R Z5031 u76 76),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2543 49),Z5890,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R Z6915 u70 70) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7132,(R u1 Z90 1)⟩,⟨Z984,Z4626,Z984,Z984⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5270 u36 36) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2801 u86 86),(R Z6186 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z349,Z3827,(R Z7281 u82 82),Z349⟩,⟨(R u22 Z1194 22),(R (R Z4774 u36 36) u100 100),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2211,Z5601,Z2211,Z2211⟩,⟨(R (R Z3013 u90 90) u124 124),Z6463,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4054 u76 76),(R Z7526 u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R Z4899 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2370 u38 38),(R (R Z5775 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3235 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4348,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5063 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,Z6012,Z2594,Z2594⟩,⟨Z3399,(R (R Z6946 u70 70) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R Z7183 u82 82),Z146⟩,⟨(R Z1021 u88 88),Z4676,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,Z5306,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6246,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3868,(R Z7317 u88 88),Z406⟩,⟨(R Z1285 u90 90),(R Z4811 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,(R Z5650 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6571,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4112 u76 76),(R Z7552 u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1478 94),(R Z4934 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2475 u40 40),Z5820,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R Z6800 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4454,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R (R Z5138 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2647,(R Z6054 u70 70),Z2647,Z2647⟩,⟨Z3458,(R Z6980 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R Z7052 u82 82),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4515 u36 36) u100 100),Z941,Z941⟩,⟨Z1911,Z5183,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6107,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3729,(R (R Z7212 u82 82) u88 88),(R u1 Z211 1)⟩,⟨(R u22 Z1089 22),(R Z4738 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2149,(R (R Z5466 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2912,Z6328,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z462 26),Z3978,Z7432,(R u26 Z462 26)⟩,⟨Z1366,Z4854,Z1366,Z1366⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5713 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3137 63),Z6667,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,(R Z4184 u124 124),(R Z7648 u110 110),Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5852 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z6900 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R Z7094 u88 88),(R u1 Z40 1)⟩,⟨Z972,(R (R Z4576 u36 36) u100 100),Z972,Z972⟩,⟨(R u104 Z2010 104),(R (R Z5237 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u22 Z2762 22),(R Z6156 u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R Z7249 u82 82),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z4757,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2177,(R Z5497 u124 124),Z2177,Z2177⟩,⟨Z2966,(R Z6395 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4024,(R Z7502 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z4885,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2347,(R (R Z5763 u36 36) u100 100),Z2347,Z2347⟩,⟨(R Z3201 u30 30),(R Z6731 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4246 u124 124),Z7786,(R u15 Z734 15)⟩,⟨(R u94 Z1648 94),(R (R Z5040 u76 76) u124 124),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u49 Z2547 49),Z5934,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z6929 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7158,(R u1 Z104 1)⟩,⟨Z988,Z4636,Z988,Z988⟩,⟨Z2102,(R (R Z5274 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u63 Z2814 63),(R Z6203 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z359,Z3831,(R Z7285 u82 82),Z359⟩,⟨(R u22 Z1198 22),Z4780,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2218,(R (R Z5610 u36 36) u100 100),Z2218,Z2218⟩,⟨(R (R Z3017 u90 90) u124 124),Z6535,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z576,(R Z4072 u76 76),(R Z7530 u88 88),Z576⟩,⟨Z1414,(R Z4903 u124 124),Z1414,Z1414⟩,⟨Z2401,(R (R Z5779 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6765 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4360,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),Z5089,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2608 49),(R Z6032 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R (R Z6951 u70 70) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3684,(R (R Z7188 u82 82) u88 88),(R Z164 u36 36)⟩,⟨(R u22 Z1027 22),(R Z4688 u124 124),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2133,Z5311,Z2133,Z2133⟩,⟨Z2866,Z6260,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z421 1),Z3876,Z7389,(R u1 Z421 1)⟩,⟨(R u26 Z1292 26),Z4831,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2245,(R (R Z5669 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3085,(R Z6587 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z632 15),Z4122,(R Z7556 u88 88),(R u15 Z632 15)⟩,⟨(R u94 Z1482 94),(R Z4955 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2479 u40 40),(R Z5826 u124 124),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),(R Z6804 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4462 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R (R Z5149 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z6067 u70 70),Z2658,Z2658⟩,⟨Z3465,(R Z7029 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z7080,(R u65 Z27 65)⟩,⟨Z951,Z4538,Z951,Z951⟩,⟨(R u102 Z1956 102),Z5189,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2727 113),Z6120,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3742,(R Z7217 u82 82),(R u65 Z233 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4743 u76 76),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2153,(R (R Z5470 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6354 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z473 26),Z3990,Z7482,(R u26 Z473 26)⟩,⟨Z1375,(R (R Z4860 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2302,Z5727,Z2302,Z2302⟩,⟨(R u127 Z3153 127),Z6684,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4196,(R Z7684 u110 110),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5860 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7102,(R u1 Z44 1)⟩,⟨Z976,(R (R Z4580 u36 36) u100 100),Z976,Z976⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5251,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2774 u38 38),Z6168,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7255 u82 82),(R u79 Z331 79)⟩,⟨(R u22 Z1184 22),Z4763,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2184 u110 110),Z5503,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u26 Z2978 26),Z6416,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4034,(R Z7507 u88 88),(R u15 Z518 15)⟩,⟨Z1401,Z4890,Z1401,Z1401⟩,⟨Z2354,(R (R Z5767 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u94 Z3212 94),(R Z6749 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4318,Z7836,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z5968,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6933 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z7166,(R u65 Z118 65)⟩,⟨Z1004,Z4653,Z1004,Z1004⟩,⟨Z2108,Z5293,Z2108,Z2108⟩,⟨(R u127 Z2834 127),(R (R Z6220 u82 82) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z374,Z3854,(R (R Z7289 u82 82) u110 110),Z374⟩,⟨Z1235,Z4800,Z1235,Z1235⟩,⟨Z2225,(R (R Z5616 u36 36) u100 100),Z2225,Z2225⟩,⟨(R u63 Z3024 63),Z6547,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z581,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7535 u88 88) u110 110),Z581⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z4916 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5783 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6777,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4424,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),Z5098,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6042 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R (R Z6956 u70 70) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z179,Z3699,(R Z7197 u82 82),Z179⟩,⟨(R Z1070 u86 86),Z4706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2137,Z5439,Z2137,Z2137⟩,⟨(R Z2880 u40 40),(R Z6280 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z429,Z3880,(R Z7401 u88 88),Z429⟩,⟨(R u26 Z1302 26),(R Z4836 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2252,Z5690,Z2252,Z2252⟩,⟨Z3091,Z6600,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),Z4140,(R Z7560 u88 88),(R u79 Z646 79)⟩,⟨Z1493,(R Z4960 u76 76),Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z5833 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z6845,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4476 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R (R Z5153 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2671 u36 36),(R Z6079 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,(R Z7035 u70 70),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36600 ok36600)
