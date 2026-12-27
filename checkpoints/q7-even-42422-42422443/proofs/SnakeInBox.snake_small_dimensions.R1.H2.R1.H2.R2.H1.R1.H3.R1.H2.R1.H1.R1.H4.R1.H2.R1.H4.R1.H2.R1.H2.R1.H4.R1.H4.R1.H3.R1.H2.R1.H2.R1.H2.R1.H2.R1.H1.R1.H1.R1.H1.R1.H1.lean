import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 11543511080) (lf 1466531) (lf 1466531)) (node (lf 14027448465) (lf 114355585286156) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 666607515399782408) (lf 16577880243) (lf 16577880243))) (node (node (lf 684626317392527492) (lf 1335392) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218744414351) (lf 12483657786) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 122609640030244) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 118754504278028) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 963849491537641488) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 12885688384) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 122610042732600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018049) (lf 945863679390810148) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 963853889584152600) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1135024762163822678) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1044946171204460618) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309881) (lf 127550597431352) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1080963973643681832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 765686707202113544) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 7084252365015470014480) (lf 13624500363) (lf 13624500363)) (node (lf 7583834129) (lf 119858310889556) (lf 7583834129) (lf 7583834129)) (node (lf 1794139) (lf 105014500982822) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 9002776801278559600660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 702645114753925252) (lf 783709901133512728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 13825114190) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1004411581708681284) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1098997064119549988) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 85768349745180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575865442498) (lf 105012487553032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 1044957723055947856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 972888577434910794) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 13825065000) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133264076869) (lf 936830092729516052) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 9002956938666584981512) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 783720902826508304) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 11677630510) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 9002893894868871446548) (lf 1007711) (lf 1007711))) (node (node (lf 48929945329673) (lf 963864888458526744) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980123837) (lf 14630518874) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 107759388057668) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9002857882564526833714) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 864776895999770652) (lf 1269903) (lf 1269903)) (node (lf 14832771275) (lf 945830694914506760) (lf 14832771275) (lf 14832771275)) (node (lf 16040943791) (lf 990910678095855704) (lf 16040943791) (lf 16040943791)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 1597480) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 138546787385384) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804250415315) (lf 122606686879780) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 120952453365772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114359947894920) (lf 864770298930003984) (lf 114359947894920) (lf 114359947894920)) (node (lf 1107989974220161174) (lf 963870382258569270) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 1004410480989077554) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 909818389160312868) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972865490711117960) (lf 864774697781821464) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564847) (lf 981902372551442516) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1044957722384859206) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 108858899480632) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 1134992876326518812) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 6375637004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 1098999263142862940) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 819750793317302312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 118760074313740) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83572548509828) (lf 131948912214051) (lf 83572548509828) (lf 83572548509828)) (node (lf 1071961176664260750) (lf 1080969475228827712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426865689) (lf 120952655151140) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315739) (lf 81367618846740) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 1080943082923098128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 963875879145603136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 14966161464) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098986069003108388) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 981868288093667352) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 1135039055815114848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 122609103372362) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 8560226106682844512324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 12482723880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970752647314) (lf 1004396185324437524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 909801896486043656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206980094170578948) (lf 9297861653864642740240) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11289668611578869858322) (lf 117659287683158) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 882796792805621798) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 909808493555810324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838921751) (lf 10200875032) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 131955220676686) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 936856481008582724) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 9002812839971183280166) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853224596) (lf 783720903631814684) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8486466157489704943750) (lf 1004393985495842824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 1098992666073096272) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227975) (lf 972891875969794128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 89620398538776) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 786472) (lf 7046766601) (lf 7046766601)) (node (lf 48933972254741) (lf 972882532805312532) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122665) (lf 1044909887589253128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140957193) (lf 1080958478233501712) (lf 1140957193) (lf 1140957193)) (node (lf 16376021140) (lf 1080959575597514798) (lf 16376021140) (lf 16376021140)) (node (lf 53332555816989) (lf 1098983323579875366) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 9002947938064399990804) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210760) (lf 8855220865286147522584) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 16643981408) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 909835989198389318) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 9002947954557074407474) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 113260167282716) (lf 1564823) (lf 1564823)) (node (lf 120960239354052) (lf 990866691188293640) (lf 120960239354052) (lf 120960239354052)) (node (lf 8855513644349823500462) (lf 1044957723592818776) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 131948912074792) (lf 13355901063) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 837765199745728558) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116164807) (lf 14965735460) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185305) (lf 103358120001548) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570256915) (lf 9298023783451228373008) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558553) (lf 864793389479493690) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1004423675128807474) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 91266713174052) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 10201235480) (lf 3959644171) (lf 3959644171)) (node (lf 106115624304800) (lf 119853210615892) (lf 106115624304800) (lf 106115624304800)) (node (lf 9076870068535266164902) (lf 1098987168514957382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1044949469739221048) (lf 3162419) (lf 3162419))) (node (node (lf 10805813401) (lf 9298140883638609985564) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 122606686879756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 127558314983528) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553314) (lf 95663149137960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618214931) (lf 122610311200780) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 972852292208590856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885787659) (lf 1080981565829988387) (lf 2885787659) (lf 2885787659)) (node (lf 3154452497) (lf 1409108) (lf 3154452497) (lf 3154452497)) (node (lf 12691900407449987498008) (lf 127558314950692) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846119099) (lf 945837291111481364) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187332) (lf 702645107438092312) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 138001394393267) (lf 1116998268757901376) (lf 138001394393267) (lf 138001394393267)) (node (lf 876579) (lf 909830485197799484) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 972891874627551268) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 1134990677303361560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 122610311200831) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 1004418179583852624) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 945863681135755332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 1116994970222805032) (lf 7046766631) (lf 7046766631)) (node (lf 64327403610195) (lf 81370236256276) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 990866690986672136) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 837748699420753936) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 1135026964408533082) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 909832139229970470) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 990873288056438804) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429659287) (lf 1080947480969150488) (lf 14429659287) (lf 14429659287)) (node (lf 12953559227) (lf 786516) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 972885278027612228) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8560199068592405823526) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 1135001674567352348) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 882780300131205128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 1004421478253002834) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 9002984000946279481426) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 11544059944) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 117653516222504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 1004423673115541524) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 936830091722391564) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5435957257) (lf 783705506442493968) (lf 5435957257) (lf 5435957257)) (node (lf 31339772796967) (lf 864791189650931766) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 1004410480452206634) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 9002956945263654748180) (lf 2056431) (lf 2056431))) (node (node (lf 88520954912905) (lf 819738700702728216) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 963883575726997582) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1004417079401119814) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9003056040948131495986) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627507527822) (lf 10469769244) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765654212) (lf 1044957718224109576) (lf 14765654212) (lf 14765654212)) (node (lf 7584211049) (lf 1098997069152944216) (lf 7584211049) (lf 7584211049)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 12482797626) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417386) (lf 95669055127598) (lf 1417386) (lf 1417386)) (node (lf 9076798002144061571222) (lf 122608700391460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521933528) (lf 7248216076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 9664462864) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 138550948364346) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1098976173398679602) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 114354578456612) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 136349643374616) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 131948912312404) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 945866978798223434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 115455969345592) (lf 3309875) (lf 3309875))) (node (node (lf 12953329817) (lf 100067101294632) (lf 12953329817) (lf 12953329817)) (node (lf 62127843434513) (lf 103360468844556) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 134148204101727) (lf 7852679219) (lf 7852679219)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 864791188308672552) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 12818677772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 747672308692598792) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 16107536496) (lf 7583686673) (lf 7583686673)) (node (lf 136354006220952) (lf 134155384815652) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926889558125) (lf 1098959680723779604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321931657349) (lf 8043483061248158040088) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 1135012667535917120) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1004423675799896124) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 1044950569250865188) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 837755296490520604) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504384708614) (lf 74773166129160) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 990906273606893648) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 9002983993249698086980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 105559559241768) (lf 3825541157) (lf 3825541157)) (node (lf 51132995624981) (lf 891794096455729172) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 79171279978512) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 1004418176765280294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 7748515297854340235284) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429642887) (lf 819749700382408728) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 119861129461846) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258149) (lf 1044942878508122180) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 972870983906426922) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 9150404801462079504412) (lf 1319055) (lf 1319055)) (node (lf 15772377291) (lf 909801897895477256) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 1044957723190165586) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 1044953868054364248) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 105557613084712) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 138546787287080) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834326425623) (lf 122605479493652) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 91262015537164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 936836693155233928) (lf 102264245534736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 9298023804341949300790) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861204) (lf 1004423674591936554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023647) (lf 9003001981259928535060) (lf 2023647) (lf 2023647))) (node (node (lf 720660063086346376) (lf 7084387477402337886232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516143) (lf 1117005965339295822) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1004421477447696454) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 972885277557686328) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 7896134290838605381660) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 1099000913752653832) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194641) (lf 1044956066809110620) (lf 7584194641) (lf 7584194641)) (lf 3227993))) (node (node (node (lf 9740061028098951421956) (lf 13087801408) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1433647) (lf 864791195556511798) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 122609103093796) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615723) (lf 1098986069003108364) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 963849490866536464) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 1080966172667281466) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555800657) (lf 122609103093816) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 127550328602660) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 83569326850072) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 981902372954128470) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1004421477716131914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 118754504278072) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 113261241024552) (lf 352291) (lf 352291)) (node (lf 1513271052884099088) (lf 108858027065356) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 74770548883464) (lf 16846332147) (lf 16846332147)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 1315073083908046852) (lf 131952938975272) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 132505178595473) (lf 122609505796108) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 7231790284410349322248) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174032212100) (lf 16107044899) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971431) (lf 102266124894266) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882073) (lf 118760074313764) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 1098997064119549964) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 8855401004873196158992) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064487979) (lf 131954281152576) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471083827036192) (lf 127556167467064) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952513) (lf 972885277557686308) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 8855401009271242670104) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221260487139394) (lf 9298276023513268551766) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136355549880550) (lf 1044957722653294666) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359035) (lf 134148204101688) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1116992771199516712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 122605478903828) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 9002812823478508863496) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369155862459121680) (lf 11543511124) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 51133398278219) (lf 122606687027238) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 9002812830075578630164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 819738698689347608) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 117661569302606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 909834889686761540) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1044956066809085988) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939732) (lf 1080949679992406044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 74773166325768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 114362027966544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 8560280153176907939914) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 688168) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672078421) (lf 1004417076045676564) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 8560262102494514708488) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 864785696119324688) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220117) (lf 11677728814) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 1044940128051331110) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 9002902902068126203924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 94568201322520) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557073053) (lf 136354072559706) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564517) (lf 122608700719172) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 9002893911361545863218) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 864776896805077020) (lf 1564827) (lf 1564827)) (node (lf 14832722117) (lf 1004418174752014344) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 990910671653404760) (lf 16040911055) (lf 16040911055)) (lf 3260753))) (node (node (node (lf 11208351879) (lf 5637472291) (lf 11208351879) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 1117024657037197352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441748119) (lf 122606955348004) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283625) (lf 127550328438796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 864770299735310352) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 1116992771199860790) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 972868784883023908) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 117654187327572) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 108864469827654) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 972888576092618808) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 8043744272225569259548) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 14965571596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541480) (lf 1099000919389798492) (lf 140753663541480) (lf 140753663541480)) (lf 3490139)))) (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 837765192095219752) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 118753631862796) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 747672307484622856) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 136347495596067) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1116998272247857216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 122610311200804) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 882786895388770324) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046451145187346) (lf 1116971880478933008) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 981890277923520576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 134153237332024) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 972886377069330468) (lf 3252619) (lf 3252619))) (node (node (lf 51131384569877) (lf 9298140881439586730008) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369543813) (lf 9298276037806919712880) (lf 15369543813) (lf 15369543813)) (node (lf 8255283307) (lf 1098989367538212938) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 936856481880997956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 102260219002920) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 936823494652919816) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094371930116) (lf 94567663992848) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11289920815357227327522) (lf 1080981569856733270) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003542139091) (lf 1004410480183771174) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 936830091722686484) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10268893331) (lf 83568521183256) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 138552290541646) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1004417079266902084) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 972868784883171366) (lf 3227925) (lf 3227925))) (node (node (lf 778273) (lf 11544002588) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 1004400582565707784) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 1099000918584492112) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260743) (lf 9002983999846767853648) (lf 3260743) (lf 3260743)))) (node (node (node (lf 107762072748165) (lf 89620398997528) (lf 107762072748165) (lf 107762072748165)) (node (lf 57728185999369) (lf 16107044904) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610133) (lf 972858889748545556) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 81366276538380) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361882121) (lf 7084333429808762830864) (lf 44531361882121) (lf 44531361882121)) (node (lf 134153036513428) (lf 1135002771931267118) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605909) (lf 1098969576328912934) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 7969939277134040809492) (lf 2105567) (lf 2105567))) (node (node (lf 84122774184073) (lf 6863008534118911098904) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 16912449632) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 909835982755938374) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 9002956961756329164850) (lf 3195173) (lf 3195173))) (node (node (lf 1826967) (lf 10469670940) (lf 1826967) (lf 1826967)) (node (lf 13960298692) (lf 1004423672310235144) (lf 13960298692) (lf 13960298692)) (node (lf 1974385) (lf 118760074477656) (lf 1974385) (lf 1974385)) (lf 3227987))) (node (node (node (lf 13356032135) (lf 95669054890030) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 864786797510000686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 122608163455012) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 114354578456588) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570453523) (lf 113259361976336) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 8855301948771138011194) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1044957721042681906) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 97860293378084) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 117657945423896) (lf 6107389979) (lf 6107389979)) (node (lf 140750441922748) (lf 1080983764853276756) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 1099000917913403462) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 114356457701432) (lf 3195187) (lf 3195187))) (node (node (lf 10805813393) (lf 1080949679992864796) (lf 10805813393) (lf 10805813393)) (node (lf 1712209) (lf 97862910623756) (lf 1712209) (lf 1712209)) (node (lf 140753663492304) (lf 1099005865245966440) (lf 140753663492304) (lf 140753663492304)) (lf 3277149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 95663954444328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026183699) (lf 127556167467020) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724918087124272316500) (lf 990866690986508296) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033271307) (lf 138549404860512) (lf 5033271307) (lf 5033271307)) (node (lf 7583686697) (lf 14362706006) (lf 7583686697) (lf 7583686697)) (node (lf 136903762043033) (lf 7248535588) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298289549712696230074) (lf 972858889278357524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657363) (lf 7084252369413516525592) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399583387) (lf 963875879816708160) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 1004418178241675324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1044949469739221028) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 94568469299228) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 127558314950719) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 972891881539829840) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 9002956971651933814852) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 1135009369000722472) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972369429) (lf 122605479067668) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 1044909887320424456) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 864770297587630096) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 131952938975328) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139035) (lf 1004413778718703654) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664395965) (lf 1044916484390191124) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159251) (lf 1116976278524985368) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 16107044948) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315726437) (lf 1004421477313478724) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 8560262118987189125158) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 7084333436405832597532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 1004410478170505224) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 990907373118521426) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 9003002015344788996178) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 11543273512) (lf 2617368583) (lf 2617368583)) (node (lf 102816082665643) (lf 6443139112) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 1044916484390510612) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 972858889278226444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 114908697059465) (lf 8855220860888101011472) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508531) (lf 864791190456238134) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555767837) (lf 891817740988891178) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 972858890620960788) (lf 2056415) (lf 2056415))) (node (node (lf 119307817394325) (lf 819738701508034584) (lf 119307817394325) (lf 119307817394325)) (node (lf 532543) (lf 981897974504915022) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1098976173398786098) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 74774039224328) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 1098997064119607384) (lf 70926084186217) (lf 70926084186217)) (lf 3490135))) (node (node (node (lf 9740061023700435124228) (lf 102265520914490) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12617883818) (lf 1080959579624177710) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061472918) (lf 108858027065380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315186392) (lf 134148203675660) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 927843784262795322) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 1099000916571226162) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 115454224302116) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 138548666662936) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 136347495694420) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 1004418179181199434) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 1098993765584617528) (lf 3326259) (lf 3326259))) (node (node (lf 12953329809) (lf 102266124582952) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192721) (lf 107764957872140) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 134155384815724) (lf 8255332403) (lf 8255332403)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 12214255656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020455122562727954) (lf 7248535564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 7969741112153366380552) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 684626314640162832) (lf 13624270987) (lf 13624270987)) (node (lf 4362412049) (lf 16644407416) (lf 4362412049) (lf 4362412049)) (node (lf 136354006220952) (lf 860280998456541222) (lf 136354006220952) (lf 136354006220952)) (node (lf 68727329366109) (lf 747678905762365460) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537345173) (lf 702645111196188696) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 9150666030031676768320) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1044957721713770556) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 1098993765584617508) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 864776894657396764) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 122604673400840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1004423677142073424) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 9003002007648207601732) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 1080969471201902632) (lf 2751766537) (lf 2751766537)) (node (lf 64327135158341) (lf 1004411578487455764) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7969876220142187741192) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1080943082922639376) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 864786791604420654) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 972882534013272102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 7969876226739257507860) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429905047) (lf 864785696656195608) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021037) (lf 14362083414) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 1044942872669577284) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 882803388063350834) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 102265050841116) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1004413776705437704) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 115455969452114) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 1098997064119713880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 327715) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 117654187327528) (lf 129204227498123) (lf 129204227498123)) (node (lf 103367511432038939215151174) (lf 1098983322371915796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955257345633878072) (lf 107756703219724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 114358941237384) (lf 8855274904083629555728) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968418983) (lf 136351656640566) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406669852) (lf 1044940128319766570) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023615) (lf 9003056024455457079316) (lf 2023615) (lf 2023615))) (node (node (lf 972865490711134356) (lf 7896044216647034552344) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1581247) (lf 963883576398102606) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 990900776048754758) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 990899676335603768) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 981870486714220572) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 81370235961356) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 1044957723861254236) (lf 7584161873) (lf 7584161873)) (lf 3277145))) (node (node (node (lf 84122371432583) (lf 1080969471201902627) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154468903) (lf 100067101638710) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 114355585286180) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 972891874627551244) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 79171280338960) (lf 14161240211) (lf 14161240211)) (node (lf 11511056563710617518104) (lf 1135009369001033786) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 106390194929471084095537232) (lf 122609505796152) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050865) (lf 7248216100) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 1080947480969510936) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 1098997064119550008) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 11543412776) (lf 417827) (lf 417827)) (node (lf 12396716473473078771728) (lf 122608834625548) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662547) (lf 972852292208394248) (lf 16443662547) (lf 16443662547)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 1315106069458231330) (lf 136350985551912) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16174948497) (lf 115455096930316) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 7748299118475156291592) (lf 16846315699) (lf 16846315699))) (node (node (lf 83572078723204) (lf 16107044931) (lf 83572078723204) (lf 83572078723204)) (node (lf 855780147877691534) (lf 12886310976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769429) (lf 118753631862820) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 1044956066809085964) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 9150548910053085855760) (lf 46731190542357) (lf 46731190542357)) (node (lf 94902964506261946789871642) (lf 136352327729216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 127558314950712) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1044942872669356068) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 9150548914451132366872) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 1117012562409160794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136355549880548) (lf 111063493083210) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391803) (lf 7969885260326791331908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1135007169977434152) (lf 2751782949) (lf 2751782949)) (node (lf 981902380672499858) (lf 860278798225293332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 846751500763332616) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206973497100812292) (lf 702640712344371216) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 131952938975316) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 860290894061338662) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 882786895388934164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 837753097467265048) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 119860592590926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 120953527566372) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853224602) (lf 1116978477548240924) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035941177349128326) (lf 122604673597448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 114356457824336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 990902975944425546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 14362001448) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076821) (lf 945837291984273428) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440393833) (lf 972852293551194120) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 11543904272) (lf 1187857) (lf 1187857)) (node (lf 12617924756) (lf 131953073193006) (lf 12617924756) (lf 12617924756)) (node (lf 53332555817045) (lf 105014501408806) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 9002920916466635718676) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846089) (lf 1116987275789402136) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 1098986069003329604) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 9002902918560800620594) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 8855301932278463594524) (lf 1826971) (lf 1826971)) (node (lf 14832771269) (lf 972852292678778888) (lf 14832771269) (lf 14832771269)) (node (lf 16040911023) (lf 1004423677678944344) (lf 16040911023) (lf 16040911023)) (lf 3293521))) (node (node (node (lf 13355835527) (lf 5637693480) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 1135039055815114792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 135804250415303) (lf 122607492284452) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 1044926379994693644) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 8855301925681393827856) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1004418177570586674) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 990883183660941348) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 9150449835259330035736) (lf 3959660571) (lf 3959660571)) (node (lf 4362575929) (lf 1080981565829988436) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 108858899685446) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 111057922768952) (lf 3211569) (lf 3211569))) (node (node (lf 6509830161) (lf 963856088607408156) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 105014500835340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124957392) (lf 127556167499880) (lf 132507124957392) (lf 132507124957392)) (lf 3539291)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 864786790262095912) (lf 1368103) (lf 1368103)) (node (lf 63228026200147) (lf 122610042732556) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867123) (lf 74770549080072) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1006739467) (lf 117658683703382) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1135012670757371968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900407449987498068) (lf 127556167467044) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250203) (lf 909808493555646484) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981044251920580612) (lf 9150666003643397701648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 105559559405632) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 134155384815672) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 945866977925742628) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569869) (lf 1080947480969609240) (lf 51131384569869) (lf 51131384569869)) (node (lf 125357547602052) (lf 122605479125012) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 1099000918181838922) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 7969939303522319876164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 102261024309288) (lf 3825541159) (lf 3825541159)) (node (lf 51133264076883) (lf 81368088772628) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 945830694041878536) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 783705503087001616) (lf 5301723147) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 119858310938714) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 891817740720455718) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 945837291111645204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893319) (lf 963853888912687128) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 14362001492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 945863680263340100) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1044926379994841126) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 981879287236476956) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 122604673761288) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 972892981051457618) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293511) (lf 8117540285406610391122) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 89620667432988) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 1004421474092253204) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 81367618715660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5435957261) (lf 95667175669776) (lf 5435957261) (lf 5435957261)) (node (lf 16376103060) (lf 7084387493895012302902) (lf 16376103060) (lf 16376103060)) (node (lf 51133398294557) (lf 1099000915765919782) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 8117513229723985657876) (lf 2105535) (lf 2105535))) (node (node (lf 119307280507029) (lf 7084369463003828371480) (lf 119307280507029) (lf 119307280507029)) (node (lf 139100905906333) (lf 136355548954736) (lf 139100905906333) (lf 139100905906333)) (node (lf 134155989721284) (lf 1004413780866187334) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 9002983983354093436978) (lf 3227941) (lf 3227941))) (node (node (lf 1564815) (lf 117658213859356) (lf 1564815) (lf 1564815)) (node (lf 14765654218) (lf 1044940126038065160) (lf 14765654218) (lf 14765654218)) (node (lf 62129856946281) (lf 118754504335448) (lf 62129856946281) (lf 62129856946281)) (lf 3277139))) (node (node (node (lf 1122313) (lf 1409187) (lf 1122313) (lf 1122313)) (node (lf 12617883818) (lf 11678351406) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061571270) (lf 107764957872164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284712) (lf 118753161838604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 9664364560) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 12483035194) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 1098976173398417458) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 1098976173398310948) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 10201333784) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 1117012562409111636) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642341) (lf 936859779543466058) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 972892974139195448) (lf 3227955) (lf 3227955))) (node (node (lf 12953329821) (lf 1134992876326617116) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192783) (lf 6375800844) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 1099005860212703327) (lf 1990771) (lf 1990771)) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1080959575597105192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222141603906) (lf 127550328922124) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 1044909887320260616) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885804043) (lf 684626310882066448) (lf 2885804043) (lf 2885804043)) (node (lf 4362461201) (lf 14631141466) (lf 4362461201) (lf 4362461201)) (node (lf 16644776150) (lf 14966161444) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 990873288056274964) (lf 2072701) (lf 2072701))) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393259) (lf 1080969471202164800) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 972882535489667132) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 114356457701412) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 783712100156768284) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 12818677855) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 972891875097378896) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8117540277710028996676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 12885426216) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 882786897200971796) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 74774038904840) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 9664004112) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 136350985551968) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 936853736994242598) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 81371108671508) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 1134990677302902808) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 16643981396) (lf 12685107373) (lf 12685107373)) (node (lf 7852597349) (lf 990899676537126980) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 1044926380263669798) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 8855220867485170778140) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 891787499385962504) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 1004423677276291154) (lf 7449927727) (lf 7449927727)) (node (lf 3244363) (lf 1098993765584830546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 100066497314856) (lf 4764852231) (lf 4764852231)) (node (lf 96218878664843) (lf 131948912214056) (lf 96218878664843) (lf 96218878664843)) (node (lf 48934106587207) (lf 1044957719029415956) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 990873288056143884) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 114909770817673) (lf 7084369458605781860368) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 8855301946572114755638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 936842187357421610) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 9002983966861419020308) (lf 2056383) (lf 2056383))) (node (node (lf 119307280490633) (lf 9150404799263056248856) (lf 119307280490633) (lf 119307280490633)) (node (lf 516155) (lf 113256140800078) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1004418178912763974) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 972880879511109688) (lf 3162407) (lf 3162407))) (node (node (lf 2214830105) (lf 136349911810076) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 122604674187272) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 1099000919121363032) (lf 62129722695761) (lf 62129722695761)) (lf 3178841))) (node (node (node (lf 9740061028098481635332) (lf 12885426211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12617883818) (lf 1116988376643207214) (lf 12617883818) (lf 12617883818)) (node (lf 9076798001593970114710) (lf 122608834625572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968664) (lf 945863679390810124) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 963872581281824826) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 122608700391480) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 118753161838628) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 963853888913047576) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 138546787385428) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 972888583004946506) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359031) (lf 990910671452045368) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 105564659515432) (lf 303139) (lf 303139)) (node (lf 1513271053890756686) (lf 107758515421196) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7718199347) (lf 666607512983797768) (lf 7718199347) (lf 7718199347)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 100061195714600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020456222074355730) (lf 134148203995148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 8117315064743311228936) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 9150269686876188377104) (lf 11476885643) (lf 11476885643)) (node (lf 7583834153) (lf 16912842876) (lf 7583834153) (lf 7583834153)) (node (lf 136354006220952) (lf 860285396503117862) (lf 136354006220952) (lf 136354006220952)) (node (lf 68727329366077) (lf 9002758786880050085908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 9297861658262689251352) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 9298239982621621616704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 1044953867785797668) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 10469310492) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 666607518017028104) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1044949475577888848) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 1044942872938086468) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 1116998268757737512) (lf 7046766629) (lf 7046766629)) (node (lf 46734814781461) (lf 909808494965243924) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9002893888271801679880) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1116971880478474256) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 864786792409727022) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675162) (lf 1004421475300212774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 8117450179329202356244) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1253401) (lf 11543969816) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 131955757547606) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1044957722250641476) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 972875381952938034) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 837755299040804892) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 936823495659749384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 122609640243282) (lf 16175194287) (lf 16175194287)) (node (lf 3178833) (lf 1044956067077619804) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 1335336) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 131948912312360) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 1099000914557960212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 114354578292748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114359947894926) (lf 9150422809263519252496) (lf 114359947894926) (lf 114359947894926)) (node (lf 855784546461073558) (lf 963870381587464246) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839492374438441861148) (lf 1044957720505810986) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 1098959680724369428) (lf 1958111) (lf 1958111))) (node (node (lf 972861642219094152) (lf 105563317338136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564859) (lf 981897974907617358) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 1004423676470984774) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 1098986069003108408) (lf 3195179) (lf 3195179))) (node (node (lf 2214797329) (lf 85768350105628) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 122605478772748) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 120953527591004) (lf 132507192074449) (lf 132507192074449)) (lf 3359067))) (node (node (node (lf 84122371432581) (lf 1080969471201927232) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468879) (lf 1116992774689718326) (lf 3154468879) (lf 3154468879)) (node (lf 48934106603545) (lf 122609505796132) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615675) (lf 972892974139195404) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 1080943082922999824) (lf 14161436819) (lf 14161436819)) (node (lf 11511308769138242404392) (lf 12885590080) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 106389051217826615441096736) (lf 122609640030264) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050817) (lf 972880879511109668) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 1116976278525345816) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1080981565830070358) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1004423676739420234) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178809) (lf 120953527566392) (lf 3178809) (lf 3178809))) (node (node (lf 1368227) (lf 117659287601192) (lf 1368227) (lf 1368227)) (node (lf 1513271053890756624) (lf 111057050353676) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662515) (lf 74774038544392) (lf 16443662515) (lf 16443662515)) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 138550008840232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131955422773392) (lf 122609640030220) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 666607518889443336) (lf 16309182643) (lf 16309182643))) (node (node (lf 83572548509830) (lf 16107724912) (lf 83572548509830) (lf 83572548509830)) (node (lf 1071961176664260774) (lf 105564659679296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287332377) (lf 122610042732580) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598971) (lf 120953527566348) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 8855419019271705673744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 138551351017536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 7248535608) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 107759387836452) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 9298122867041077215256) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 1135026961187078234) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 111057922941002) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 7969930296323065118788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 864793387331960872) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089988771729391762) (lf 1004393986301149204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 882780298319167496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094371930122) (lf 8855139796094808195088) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 63225878470707) (lf 138550008840276) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 882810541465698342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 891794094777892884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 864774695634141208) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 13825212494) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1004413780731969604) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 127550597431332) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651873428) (lf 1134992876326158364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575395639430) (lf 860278797419986952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639371844329750628) (lf 122609506025552) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211591) (lf 8560262142076933308496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 7046897705) (lf 14630469672) (lf 7046897705) (lf 7046897705)) (node (lf 64327403610181) (lf 1004418175557320724) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440295481) (lf 990866692060708872) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973581) (lf 94567664353296) (lf 1140973581) (lf 1140973581)) (node (lf 16376103090) (lf 1080959575597416494) (lf 16376103090) (lf 16376103090)) (node (lf 68725987057755) (lf 122606687453222) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 7969930269934786052116) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 7084333434206809341976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 16107044960) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 9150449837458353291292) (lf 1237135) (lf 1237135)) (node (lf 120960239354052) (lf 1004421473286946824) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040714415) (lf 1044953873624399960) (lf 16040714415) (lf 16040714415)) (lf 3342673))) (node (node (node (lf 11208417415) (lf 131948911853603) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 1135043453861691432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441649815) (lf 12818251812) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 1098976173398310924) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570207763) (lf 9150449830861283524624) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 864793388674187322) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944732) (lf 972882534818578482) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 1044926379994693668) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 9298023787849274884120) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 1117010363385823316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 122608834936902) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 972891874627551288) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 981870487116922908) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 91265840758796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 127550597431391) (lf 140753663541456) (lf 140753663541456)) (lf 3178845)))) (node (node (node (node (lf 155659) (lf 3195245) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 11677319208) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 120952655151116) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 936823494652755976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812045835) (lf 117660831187030) (lf 1812045835) (lf 1812045835)) (node (lf 4362461225) (lf 13825835086) (lf 4362461225) (lf 4362461225)) (node (lf 12691792317210438565912) (lf 127550328922148) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16846250171) (lf 936830091722522644) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046450943836164) (lf 9298239956233342550032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 1080969471202066496) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 882808887433527356) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1044946171204288548) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 1116976278525444120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 105014501302310) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 945870277333106768) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 8117513256112264724548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 1080966172666970152) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369477) (lf 105013293023252) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 972852292208754696) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723143) (lf 819734300642836496) (lf 5301723143) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 1080983768879988826) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 1004411579695415334) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 972858889278521364) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282175639) (lf 83569326489624) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311901) (lf 14630469716) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1004418178778546244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 91266713321510) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 94568469757980) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 882810539452432392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 972892974609006674) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 972892975481421906) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 11543052323) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 16912449576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 990873288258060308) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 882786895388639244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214731785) (lf 783705505637187600) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 945837292856688660) (lf 2056439) (lf 2056439))) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (node (lf 9298023808194401632412) (lf 138554572243056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 936857580520210502) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9003001997752602951730) (lf 3260709) (lf 3260709))) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 14765605060) (lf 1044909887320743944) (lf 14765605060) (lf 14765605060)) (node (lf 7584211053) (lf 122610042896472) (lf 7584211053) (lf 7584211053)) (lf 3342675))) (node (node (node (lf 22541129293831) (lf 1597612) (lf 22541129293831) (lf 22541129293831)) (node (lf 12617883818) (lf 95669055029294) (lf 12617883818) (lf 12617883818)) (node (lf 8191327264458147414166) (lf 107758515421220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 120952453529612) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 119856431841296) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 131953878499386) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1098983324385181746) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 107756703383588) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 131951596797976) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922720) (lf 1135026961187029076) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642281) (lf 1004417079669555274) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1044950569250865208) (lf 3277107) (lf 3277107))) (node (node (lf 10805780625) (lf 95669054717992) (lf 10805780625) (lf 10805780625)) (node (lf 53331750412305) (lf 14965735436) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 1099005867393450088) (lf 7852679251) (lf 7852679251)) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 837769590141796392) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 127558314950668) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 74774038741000) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033517067) (lf 7084234350616960499728) (lf 5033517067) (lf 5033517067)) (node (lf 7583834159) (lf 1409120) (lf 7583834159) (lf 7583834159)) (node (lf 14564376728) (lf 134148203995172) (lf 14564376728) (lf 14564376728)) (node (lf 68727732084845) (lf 1044916484390027284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 702645110390882328) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 1116998268757999680) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1004421476776607804) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 972892974139195428) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730843) (lf 819740897712603164) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 105012487356424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 1004421478118785104) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 972885278900027460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 105558753935400) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045651) (lf 1004410478975811604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1098953083654176776) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 79170474672144) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 138550008840288) (lf 16308986035) (lf 16308986035)) (node (lf 138003407790235) (lf 945860936248999974) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 1098959680723943444) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159239) (lf 783720903363379224) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 16912449620) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1004423676336767044) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 9002812842170206535722) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 7084369465202851627036) (lf 1319063) (lf 1319063)) (node (lf 13893197963) (lf 1004411577682149384) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 1044950569250971730) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 9003002018643323879512) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764917767) (lf 105557411561507) (lf 4764917767) (lf 4764917767)) (node (lf 129204361732267) (lf 136347495596072) (lf 129204361732267) (lf 129204361732267)) (node (lf 65426781003847) (lf 81371108990996) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1098959680723648524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170760) (lf 7084387473004291375120) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407757334) (lf 9150449851752004452406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 972882534281707562) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 990873289130475540) (lf 2023663) (lf 2023663))) (node (node (lf 119307817394313) (lf 9297978751853001097240) (lf 119307817394313) (lf 119307817394313)) (node (lf 516151) (lf 1080977167783460942) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 972886377539240006) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 945863679390810168) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 1098953083654496264) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194665) (lf 1044956072647655516) (lf 7584194665) (lf 7584194665)) (lf 3211609))) (node (node (node (lf 9740061028098951421958) (lf 12885450816) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1540269) (lf 1135002775152721966) (lf 1540269) (lf 1540269)) (node (lf 1777753) (lf 111057050353700) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 972885277557686284) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9150548933142830039098) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 122608834625592) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 120952453529636) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 981868287690965016) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1135043453861691476) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 972888576562495562) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424567) (lf 1044953867785797688) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 1409064) (lf 319523) (lf 319523)) (node (lf 1513262256791076880) (lf 122608700391436) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 74769206706184) (lf 16577896691) (lf 16577896691)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 100062001020968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361377491) (lf 134155384815628) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 747672312182259720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 702640709391581200) (lf 13624369291) (lf 13624369291)) (node (lf 7583637521) (lf 117659287601236) (lf 7583637521) (lf 7583637521)) (node (lf 16644776088) (lf 1004400584578973734) (lf 16644776088) (lf 16644776088)) (node (lf 68727329235005) (lf 765693304271880212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312389) (lf 94568200863768) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 9298276011418640646208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 891820484734795844) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 118754504278052) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 85767544438812) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118211393151111) (lf 1004384089891045384) (lf 118211393151111) (lf 118211393151111)) (node (lf 1126030764498567338) (lf 1044949469739343952) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260741) (lf 1098986069003436100) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1135012667535654952) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158293) (lf 1004413777510744084) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 7969930263337716285448) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1134986279256391696) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 8855301942174068244526) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029609626) (lf 990896932522786854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 882786898073387028) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 94568201224216) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 136353804124246) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 107764958199876) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1098976173398360114) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 14027415749) (lf 1004417075240370184) (lf 14027415749) (lf 14027415749)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 1099005860212736104) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208302727) (lf 548904) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 136347495694376) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441748167) (lf 105014500835364) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 118753161674764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 936836693155233928) (lf 105562780467216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220161190) (lf 1116992771199762486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441811996) (lf 122606955888682) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1958079) (lf 91263223513124) (lf 1958079) (lf 1958079))) (node (node (lf 972865490711134344) (lf 7896071238244798824472) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564855) (lf 1135020364117311566) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1044943972181205062) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 972886377069330488) (lf 3244331) (lf 3244331))) (node (node (lf 4362346521) (lf 1116978477548601372) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 12818087948) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 122610311331932) (lf 141303419314385) (lf 141303419314385)) (lf 3391835))) (node (node (node (lf 684626317392527492) (lf 14630469699) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 91277957943849737030778894) (lf 864793394579767354) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 115455096930340) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 1098993765584617484) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1116971880478834704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242289688) (lf 117660629778496) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 106390194929471084095537184) (lf 118760074313784) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 909834881834975268) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 8043744270026546003992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1117010363385905238) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 1044946177043005514) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277113) (lf 1098999263142838328) (lf 3277113) (lf 3277113))) (node (node (lf 1400995) (lf 119858310889512) (lf 1400995) (lf 1400995)) (node (lf 16174948559) (lf 122609103093772) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 666607514057605128) (lf 16577880275) (lf 16577880275)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p27268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cba829c2f90c2541463d187318f161cc2827c51f0a421a4a826c5170a321a4a7e2c5671f89412e24284fea09302d406e50478dfa0db2822c6eb06cd410e1b8853d0709410629d80350e1540fe048875a9faf14ec7eb503d8a7e163c0fc8091200e093c7ec874891971a0437c86e08ed30dec27b84f507510386417876881b703840dc80da82c30a4c14e88ca82bb05740db8160a07703f421542d586ae0b5281cc7070f3540de01b8384a06b0dec03280c1075140ce3fa8739906e1ce2817c13102bd022624580888d031a0c340852e843f07f410f4fc583fa3f121b7c35b0e020dba815c35b06dd0f9627b80c107c940a63c987f98ff61fe2809c35d0d1e40462db86e09fe313cc1ae86910dc106a605a81f301ad069e0d381b503513f9622980e5021d082629c82089e73155402c83989023081c38bc0730e271d2c383c8310e2d16962de85e6841714c42d28f770a923bd47ac81f500861c1c105470b83ea082a383c5a51eee1d4438987a10a923d641b88ef500863ce22d2c7071c5e3bd412190111fca3d8c2988f790b1a081c3a6870b10223fc42eb85a49fe31c1c7178ef50486404429890291ef2081c3a6870b0e423f947b190131ef639b434d8f75012602940658ff0a0531c1c7178f591dea090c0fa90111fca3d8c1ba8531070a1e843898751041119d634386e08ce319d43638670a02300d477a4fe58e0e38bc8098f7b0a623f941b890109fcb1c1c71790131ef614c47f290119eb23bd47bc824307860efc7ba8f670d36175410385a9201740643a64fe59e721e8438987511fc940262d1850f0c293f963838e2f0a62201c77a4f3d849238ba79cc5310709201e12182068ecb1a6c2d5475b8062032c052470f8f4a1e62383cf791dea1c1c809856b0a9a1c3c2c68fe48e1f1c1c7b18e6d01423ce42c781f50a624024805874c8e0f404c7bd88070a3a146c77a90111eb2011c016870f047a1c1a387c5ef0be23db407e8f3c8e0f3bd43838eaf007e404c7bd81f50a6208243a7870f103a1d34385881120223d647bc90290e131a6c22886148e0f201c28e851b20263dec77a90111eb2011c01680e31ef207d4298851701e23cf42f8902d205e1d243a587070e121da43b282af06021d6c79c826b205640cc795502ba0263dec4038ef50a3a146c8088f59008e00b40788f3d03ea17c42988f79205e1d2438380f31eda40ac21b8f750ffe0ddc2a985130b1a0f0c7b1503384f2011c67f8d01050203bc2eb815105460314040475b8eb640c612682708eb73bd48098f7b100e40447ac8f790a3a146c023802d01e23cf407181f50be214c481787490e0e1da41578301055a0b3c3ff875b01e63db41bb85170a2a09a479c858f0a26154c7958e6d0446024413c824ea05f401c736502d847a3bd2803c1f5200d40ae3a6874f0e161c3c408881d0c2a1a6c814cf75078a0f0c7b38f63204f1754812c58d0b4d404677a804306e207d48098f7b0a6240940228eaf20223ffa812cef5008607d440390131ef614c428e851b005a4094808c7a10e261d44808502586e23ffc1c48eaf087603cc7b650238b1e169a810c1f102b5405e0f4815a900f201c77a803b1cd9201e40390171de9407e1c2901d8b56406e3ce90199046204280bc05f1e5607dc298822b0411201e77a8f7900be3cac11585310e961c2440380611ebe154480ac5d70ae9404e298854b1dea3d641b8804320261d4438987a10709404e77a854b1eb2010c298900ea02308f4104500f847a081a806c64102760b823d8c7b1105e1e62805c70b10224012804cef5200f00ec1054fe59ef215247bb85310a2a022c1ba8fe51ece175480385a71f9a0ec2803c029003e0f4c1ea83a51ebd3f967bc858d06ea152c7bd85310a32022c0148027078a3dd434d8fe5101a1c1c3d883b30942128c2148f6ca00b175c2d350038f6220bc3a4500182a2052c0e84fff8a82010422983889ffb150c1054ffb8c8204ec2384ff983b606cc27f873f107e1fca7fbc3770bde039c20d4ff5821e3fce3a7872d90321cb27f8c3c51ecd3fbe0548fed8f6220bc38f4feb8cba198c370482b831202aa39ac7350ff620aa7f4c3ff1fcf16ec2f34825837206dc14586d705c517ae2de828a81130d5c092862d05ae19643ba883f1049021e0448015010d16b633086690dc116a62d685070b5117962f286c90bd53f962c685aa9fc714342bb40ef81de03b40e843e58b8e0f927f0c36105111af627b85c707d11aee35d86c50d791dae00480030ed53f7e09781589fbb13dc1f247ad8fe21eb27edc82f0f611e9638387a49fb320bc3ad47a78f4e1eca7ebc69d0b553f5609881d08f9b1c3c3e64fd3801200042a883969fa31c24403476f8e1e1dba3d3c7090f4d1dae2c683b08eaf1d5c418876a9f9f16ac7e6c7b1105e2032142c36105091ee638987b88ebb1d5c418875c9f971bb432b4755905e1d523b6c37907191d7e3b688230ebd04d609a813900593f2609b813300593f1e096812b00590db61ad836c9f8b01ac110498589e60ffc1da83e490671e0c41f883291ff121c2428479130923e647f88fb08fe23e2737ce6f019238c27e1c5db0bb23e02103c1f5040d37fe031806703a137de6fb848508f62de26fbcb8508f22dea6facdf71bea00c401a8e4a9beb37dc6ff803b1be937de0198039007e37da7e0c1e706cd) (q (ReplayFast.packedGroup 6 0x41160e3815ea06f20743fa501f803241fa808c1ed2055017602d805d03a13ff60f8902a9ff316ec1f34fe58a8243127e0c6e91bef135427f49338b7a0a1a491c7890ff92116351853b0d491d86100908a83f307e43b0484389d63fe2420c371203d0a260fe82888cab121432a483f86be41da41ed0a11bed20de1b09068906b07f4848483183fa42fa417cebb213520ae01c882a8e1314ec38447658a761d92044c2f1011120a627990ac904b13b485446838d064042411c9231265058614f816086a70d4c822438986e20e2240dc371206d1fee38185e68fe306ec41247e3807e3ff2104c1f5041114060208fe4855307ec154420383ea080a128c1f904a1093e0fc824e873313ac280439386e60e4a1abc37307310b5e1ab82d6842b07dc10a421183ee0842109c1f704250ec61ba83b0860f0d54183427f86b209fa102c1f504090abe0fd82ae855707ec155479786a63f021b3c35306cd0e161b8838487070dc41c1441986ee10621cac37307290e5e1b9839687370dcc1cd441586ee105220ec3770839105e1bb84168e871e5c3a147958f2e1e523c4c7970f111dee3cb877a83671fec0d9473b8ff61cea3c5c7fb0fc5004e3c580128ea71e2c3a947258f161c9238ec78b0e391dce3c587728e231fc438847ed8fe21fb23e2c7f10f891c8e3f887228ec7206c3b147d190521f4240ec83710691f7e41b87de8f0b20dc3c247ff907e1ffa38ac83f0e291f7641f87dc8f0720fc3c14775907e1dd240cc81910391fae40c87ea8fb720643ed477f90321dfa3f4c8230fd11f0641187c08f6b208c3da476790461d9a390c8230e411f5e41887d68f7f20c43df4513905e144a382c82f0e091f2641787c88d87210c361480390821b0a400c8450d851ffe41e86c28a271ffc28947479006144a3a2c8010a2506ce3a281b28e871d1c0d9473f8e8606ca38ac73f0365004e38a80128e231c44009470d8e1a004a382c70500250c161aa830486130d54184430b86aa0c2a253c4ed094d116e277845a88bb13bc22e43af86ea0eba1d9c37507650eb61ba83ac88370ddc20d44ff89d613fa27dc4eb09f513f627584fc9d97079c765438d86f20e32844c1fd21112b5e0ff8ad6a1270dfc84950598b26416286bc1f3209140ee303903a9fff0dc47ff50d58a7e401a79cc3731e7117ae1b085eaa1a715243b6428786c20a1a146c36105190fa627b83e884c707fc131426783fe099a132c1ff04c912e627984b8877b0df41de43e389ee0f8a1f0c4f707c10f9e27b83e685bf0d7c16f42e386be0b8a172c35f05c9108e1bf8422864b0d74192431f86ba0c7a18ec35d063908860fe8220843b07f410e422383fa088a134c1ff04d110ae1bf842a884b0dfc212421b83fa086a1d3c37b074d11d627a847488e713d4239447189ea11c216ec35f05b90b861af82e08577080415d426b83fe09aa1d4c37b07510e961bd83a487430dec1d043a386f60e8a214c37f085111b627a846c88df13d4237436b86b60daa1b4c35b06d126162dd8984898313cc26044bd89e612f225dc4f3097512fe27984bea1770dec85d508786fe421a838c1ff20e13fee27a8ffaa01b0d7c80650d181be018c10f50cf8fee1cce41487328513086c110856105111d063a081b2a19b01041c350cb821e432682883868fa71fec3e9477790521dda863c5bd0bc54316309838721871e8440f50c183e20db285fc0632172087a85ec5650aba19b285dc06b0ace0ea285cc0bd017200b21c3c371070d42d61af8637025e0b82765c4eb0dee13fa75dcebb0862112c2238eb89d773b2c21f843b1d753b2e76584531f19253e85a894f125242de1748a1a929f0bcc4a750b592ba2b3c1768a34884f0dfc21350b386c202d42f550b183b20ca40b2818ea15f10fc7c750ad82f602c40e850ab83b61ff40c7873d8f2e1cf2854c16b0cfe102c25350a783de0562281c4eb0a050e36023838ca14b13d424a50a38aba1602850c489090a11ec4c0509f8b7216dc297504b86be04bc16e465589d61bbc825865514331fdc413c829104d248e84f8a19124e0bac4914a1985ee0bc450c509f85f20bbc17a894ca13b03843cc509b9d823e642198f92a1333b647cd843d1f6525961b88041021a41441c344278c0e109a499c9651265425e37d86b6a12b31746df843d1a8d109e07e842695af0df42ce852e86430d741904a23836a06fc0ac47618b1e0244289824f10061e2c3b0496592ca0bcc1748a2292cb28f41768ad692ab06f40e581589267255449982e712c937de47f8df708162dfa849c0f3085142468429088a11b4234645508f89ea1262846cc81085a321a845c2bb005a09740bc8322a113017c110508789e613d421150858aca158437042ad83f60ab2841c1e902b142061bf80f3084d404637d9010a0ff0dfc213494f929e0b9c4ae507d90121c6e3f8871aa0f707bc0af5079808a0554042507785c604bc09b8084a0eb0dec2ad83a4a0e707f42ae821c86470d74191468786ba1a1c19150718b3a0284134428b86c20a2a837c35b03da0da2836c5370aed41ae45688b3052e22ea834c28720cf17142e0852ea0cb07e40488250a0c7120c2408b48a0c303340688df8a0bf1b3c3628672a0bb1b9c351505b807a0e2282cc1f9012e09421c4c53d07111e863f887a0a0af06d40df815ea0ab3fcc086472f8fe2) (ReplayFast.packedGroup 6 0x1d7e001800504a21d7c15751d998be14fc86a91cb0ea21d34391901901560cb42d551d798be43543a690190a7e169a8eaca8b05d229f2829d0530219474e20280dc963f32946508cc90daa1b341af86db06b6331435b869d15b20bb41778967163e055433751d197ca07340dd835b174e035c06482451165473e2999004a39b024405451cb86ba0d842c3858d04d6028465850658606163c83251c9a352329a8e3c7210e99471602491069fe704347f98208a38715440288356a38300fc8dfc10d1fe6081a8d4c549039206ec8d451bd8aa241b28ddc45f210146e622f855b074d46de2fa80eb083146d60229106a3671c2c30991b190321d3a8d7c0490ed946b62a5838ca35717c430951a98eda469c0248158a34f15241c651a58bf6424a8d1c35f06c2468602f821a9ff3100c7fc41278906049a8cfc3550cfa1ffa3c6c1b90382067a3bac7750f19466e8cd919da33a2c9c1f888f0a33b0fcc1f688eaa33723cc59483ef168d46660ff81fd050d465e3818ffc8c03181430046a58cfa1a9215cc2b901fe17ec1645141805a42e48a05195807e080a32dc4ff1432196a8c9c1bf0981464636386d70bc5463e0f88368a31b00d411f8543231701d43898206a06f1ba481b5189816202cc016416d82de05b48c3c07d00f600b2184c1650cfa0c22343c33b0d0d46160f9836ea30713540c84127824e18ac22e517f83e60da28bdc2a50c160b2a8b8d1710ff945de2a28386a2e3091c11c8f268ffb1ff4124823b1df11ff6719823d1c191dee3bd87fca2d33f2401682b305c1459e7e38158a1b30fb44e950d7a1b213fa7dfc2f122d10b5e17881250c5a0b5a2d8c1f30b620da419e8a96952b2a547c0864f1f7d2a5632586531f052a064b6867ba0c62cea2d8c1a922da02d4364828b03e6459c2d8867b06d127e60ed84d30cab183c32a49ada2e225c233dc35b03e61b2c07b837f00be1b1c0ff833f06620cf44d689f900fa00b44148131025e19ec83f49f9a0e203dc02f9175010a005c134851f0a4a08841e784ad20fe04ec0e849ad81ee017c4d68085002e09a40bf851f0a4a0744110813b085526b607b805f15020744098812f085619ee29090888b63435c20081a922da1c0405a86c90516017c36586c50d8e1b8c0f9916707d6411c1ad85b100fa0da419f8331067a149c54081d102620c9c4fc867b135a2ac426489b0935b131c26a89ac95030274134817f0a3e03e487a82208a4f41c40ff84c1013a05dc1348527005919ee27d87f30f06093454e8a9513562a0433d8167061527e654d847f152516c638087030b061b24145805f0d8e1b8c8b3824d07d645d4042801722f20da41938331067a41c4134851f04420e941e784c322fa12748bf85b113f245ec59f82f912d527e68bd8a448b6313ac27d87f30f0646048bb8a05140e27cc4fc89fd0c560d5433e85b10ffd460611c82471e3945fe8be917f1eee3bd411e89f6a2ff45ec549517d827611d20a4c1e102912476263891ca2f711fc2408970a2d304948b45179867e41ba07bc0fb01ee07428bbca2f14ca442c4d15175808e02128b9c487166945c62428968a2df43d409782bd02b545b60f9902aa2d7005c00f8084a2d31bbc0f0848b0291459e7f086c9205545960f991638e0640aa823c341208d458626783b2a2bf05c419b819ea26f171c06083e68f1f1e143c74585a26e0e122c1c5830a2a16128aec0bd042e0a2a8adc04f0429453e2e3914ea2b3166c1345145a28a063a8abc13305b9455609d8472a2a704c4239503789fe40dc3515151a1720a2a8a7c0c1051545361f29071212145261da9148a29705dc0e851498d8a1b2425f914783823f728a2c73b0f0d450e39e86a2a28309547f0412386aa1e0c38a830902460a94170513f838212fa89ec1c705c544ee2b3806b074d443e199910e82d302a40b48091061542460609090a27300f41c280a50e4a1e8a89bc577226b3f443cd5133808a01740165131a06e13fa897c1c101bd439e34290e6a25b04bc0ad512b816203723efc7df0fe943e687c8386a21f444c129836d036a06e4887470d8ede1c32884c165221144a60b6816f005944261969108a08f07cc82351278e4a205a892c6390dc1180630086e0a24707b4381836ca24315dc88fcfd10e9544763c9911b8ff2140a888c1712221446601e80a8a22f018404041d783ae44542dac32d0b69445626a86e90731444e12986c50d920c8c0e090f2a223094c887d0f3221b1b44191510b82ca442633e830aa20f152c3b64fd589ea3f52882c119022600b2881c17321cd052628190cf02914406142828b0b8209a287fc54521fb010c87dc383040e43e63a987a2a1ef071c0ac48459f920b8a317c691098116d633e816506aa135437481db09d61fcc3fa87830e7220741858309031e064435286a3108a02442c785f101ca169c4068fd901c2144c12782ad0c5e16d43ff50f5825e0b82879c2531fc11cf639e883aa1e305ac33f830aa1df09ac13850ed825e0b8a875c05f043d43a62ae821ea1cf0ed425f50e58a7e438e86a90e1a01616aa86fc3b507c94376082818ea1b702d47f050d9a0660642862c0b52135430e8148398a17f151c2c050ad8dee42b230bd0c30c2d42b61798796a153059c33d840b094d426e2de8fe0a123171c7f0508b8aba422283bc5490ab61602834c7cd0f3d))) (q (q (ReplayFast.packedGroup 6 0x14e469f90050b1e16346674c13828604323d3c0972346472c3d38de4979b03248ed82068f4f472c6098bdf179a00d429f87a719b635fc04991d70e921d443a68fdb0e461e8480c83b301521d6c2d584cf1b3a375c1e283851a71475e86a8bde99b7472c5ef8c130a7e2f3401a8cb719b6475c11d8206a3af02443a887231fa7032405247a78b1e163466d8cb71afd1dae1ea876b0f4e3f4a646cc8d102941ae38f8fdb076132363918cc297bf025c8e591a31742323436f81cd0d9a06ec5ef80d70bc641aa8e6c723239941ae1b0835b049241aa8e8ca35052a283a8e5c09706be0d8483951c98bf641fa8dec6670af9448681c8386999f333c65b8d2297bf03245ef511b95ce081a87cc24b006e1e8c3cd871d1fa201d4178906ca0cb0bc417b8a78a08327bc14a89f49fe73f442b94fe381e20aea6f5c04502aa020239ac735028d2b7e1738ade9a07014403a4cc98bf6420265dccbb040d3316028813f00e9330e04880a4997f3f442ba4cbb8ea21e8440d4cb786ba0d8465ac59d014209aa658c035041132b688f8574994f446c3bc4ca589162de25f2c53517c9328629c9121041132762408b849937120c245890098bf241444e8481121530960728ff297cb17c48204b8f86be0d842b3806b04451a6634c8b8f1ba219346e34b8f8ca6193c6f5469999fe340c3258d0a82d300fc09f8ff2812f33145f2906518be14fc0b48cbf012e309486a874d203216ac3b286a1194a0b0c664416982d232d462f8699194e0f0c6628cb117ca14fc832803b21aa024c401c7490ea21d347ed872320320ec405283f10b4d1a6662f86118a8a010c5c7416982d2317c1e283c1194e33145f28cb10a8a010c83290d501261d443a687232032029415085a68727051403a42ff81260bfa17ed0f90e150a9e2a88392812f0a9c04b8cc908a2114c65f8ca705fa0f1465a42fd854e025c6648453194e33148328451197e47643a887230d32330c3a6901918be150c083c5d50b4d025e153861118be00fc17e8097197e113c653854b071a47443a8872f1006041a04bc0970a62152c65391d90ea21e8462f803f07092e9e22f859380c20e9a04bcca1193a47643a58fd10e923f6c153810118be0d741b08ba7194e10f465b85fb06a20b1435991cb0c4e330c3218241237a32b422f842320fe12842548027004232c41d3851f04d6326c04b859307652e9e8ec87510e462e9a64ed1d90ea21c8c1538cbb0892329c2a58ba797ca0e345d383c3078a32c465a80930eb52c7e04980a885fb0a9c0808ca1027e2e9c8d68ca7089e10f465f8cb705fa0d4416242fd82d20bdc17982a70c22317c8ec86b30e921d2c8e480e11fa2330c64e85391fc50a9e3088c5f007e05a41af91d90ea21d3c3978819021a0a9c17e8cc919420ba417b8adf0c462c7a64ec169057e328464e82e905590bf60b482fd0c260bdc6504b1fa3ae2e9c1538c5f007e47643a887a1071a2c7a8ebcc5f007e18448eb91d8854f0a9c62f51d998be00fc153870aa3af1d44397810d027e32828e8cba718be08ec8ca50418c96112c3094b8f8e162b9e3a887098f420e1217fc7510e4602a20b4cca118be05a466182410dbe1b341ad82ff0bc628ea17fc5d7198905a662f8169054f14fc662416982d20a9c62f803f0e161d3480c8cc520ca16aa153c7091992317c0b4803f0e161d4439786110d2a0bfc0878b8f06ba0d7c1ad8ae715a20cb41538ca5057e327217fc7091992317c0b4803f0e161d3c3bf87510e5e18448e88cbb20820bfc08351d182d21c2466491cb194e151c62f803f0e161d3c3bf87510e460d741b086670c4e1db4292801704d62f9417f91cd1935472e2a38449087a32ec65b86670bf6189a8e4c54703921b7c0e686db027a410465d86670c4e17ec65b843d194e126c3b683c5078611d400a8fdd20e941060a08449174e469c65342ff8a8e05a462f81051942410465d8433089232dc65385fb0c4e190c17f823f234e2e9a820c1690a8e199c31385fb196e10f4653838d20812e3e3848cc918be05a401f870b0ea21cbc3a480e10c220d6c086810f17ca061c65282bf194232740a182ad19760bc43338b10900706245f2470998be05a401f870b0e9e206417e8803197e1c24662480398be05a401f870b0ea21e843918fff0d32329a17ec5f105fa327234cc3c507862f9465a8cb1234e024c3ad8ba68c23039c0728cb7193a0d461ae835f01fa181c15d42fd86ba0d7c2f685ef057603f465b416997ca309430891c9068e33148328c5f058633242a182bd193a32841938b8f06a200ec86a91cb0e921d443a7874d0d321a5c07087230efe40642d39031208208e42e782fd008a05a217ec6430c9e32ec0aa849e82d317c417f82fd027a0b4c090880301c61e14157910b02d147266128cc518be18441618cc90a8647248e58be4a3930b0c664835d06b61a5434d834f033a32fa820d1d119412c7e1c38ca694ff0124869461194fe32741ae835f01e20aec3038cb70bda317c1608cc90a86328465286d50d9a0d6c66286b70d3a2b6458f874f1032184430a82f1087647244b34b1f998a317c66485432082081458f8ba6a39741948718c5ea0cb163c8e58c9a94ff317c662853f194208e410287491fb233146528c5f06ba0d841ad8be504ee00ec8328a6b14fe326c8ec91cb0532475a8edd1c70149) (ReplayFast.packedGroup 6 0xfc469e8c17007a04246c18de90a7a163434a87210d6637bc4f0901d07112786229843b1317262c62a47218d2a0fc469e803d0212360c0498de90a7a16344bf86d30d961adc8ff85ab1b72203440a8fdb0f420ecc205838887e333741e286dd0d9617846d08b751b7225fc390840b0212360c0e781bd09ee27845aa8b7107aa0fc46b08b2111f5278636e86cb0bc236845ba8db912fe1c8420581091b06073c0de89e107aa0fb41f78d6111fa2c8659e80d893c313dc590472199ba2dd46dc87211bde1b2c36c89e1086225dc6e449e1878a13dc2798b5316d21b743658da10bc2278266ecb751b721c846f78de90212360c36986cb09e6376c35a8cdc96df1a6c5b74cdd89461a6c5a24b7589ea13cc212908716d7006428c876c8e43152c390838d238a255259ec4f509ee47e24f0c3ed16d525f68d78c5492ef19b4852484189e62da436586d91b9219ac23f8b6c902f480462a410989ea13cc0848db909ee205c1de80270849205e0848db90a4a421a084c109182d137e27989e116de13245ba4109914a3374390810918aa37a42c78c910a7e00ec26f8275102e25dc34a83c3108234f24bbc81709e6484240bcd1b1bd21b4c36581bd038a376c35c81a50d4206344d844df8e42042462a811b007637a429f88a519ba02442c784df0e3e1c943918fd9102e1d4412785a70526081a452c4f309ee1cae050859d0779137e01d810918aa37a466184df1a7a1cac5e880cb077e3682395c72112fe05544bb44df86ee13cc26f843508762cf46ed44df8122163c01d853f20b61e643d18fd90ea647b412741099bd200e4073810112fa414469e88a51bde10fc084872b0fd20f0c6f786dd0d9606f40e284f71bb6068434d84df077e368448ec5e11239229608081cf037a07148d68bd107860efc6ed81a11b42036421c80cb1149414601c80e706ee10f4828905a92fb13cc0c08189030e376c68d897d167b37bc4c8c6b309cd25f60c48ddb0072039c21f897c92ef25dc6e4497d878634f44f18ffe8e431c846e4883d89ea125a390c97d0e421b6423b86cb0ce620f24bec4770d961b644be866b18aa20f44c5d2011b7125e63278d04815f0f1469e40ad815a02bc382483d92fe13d427984991b9220f44bc497d9bde25fc36586d91b9219ac225897992fa11fc4bc497788aa25da48bc4f3122d262627a84f323f525de6b084f509e613dc1d083a30a3e007c1de4919923225dc4c484d5131525de26484cf1321245e4bb89790992245a4f1d0550f4525fe36e86cb09ea13cc90792051bb625fc4f18b79241248046dc84a3086a360c69e83bf1679482662a895508a2113c6f791ad1a79278e27a8ddb098a13cc26989e3037a07140d09201023236e421a84371a7a441c6f7497f89ea13cc4bf84c51301481690784f5240a34f49038c55240236e42178dc9092e481469e920f240e31549008db9085e3724909920902aa073c0de84f701ae101a909c6dd0d962cf2908c11b09cd481636e86cb078a2cf66d085e1167a4812907c4f5165941468288108a41b123c3ebc7d70f35482e20285e8a4131b7436585e2a40f114c21e8def0e4347fc6dc47198e421c62902c4f516752cf627a84f7240a13d459e520587da2c8a33dc64309ea122c33d520380be0212900c4f509e647f28ffc5fb210d47f60798424a3f70dfc81d4be997f642ec5f451f980c20e8a4edc4c713b54366348817d064517ce2f9867d055d247686c89c89233246448e891aa3ef1bfc33946758df619d280ad1350ae9326e124901498bf326c62f51f580b2084a8f9c50f083547c686a88038126163440151ef8ea643528f6c291040d47ae325848ca3d3061c7fa870aa23f447c103434d869a09da8f3c0cb015547961388277066a09aa074c0930149023e1bb80e9011e1c128f1c1730981478624f8635092d477604991dca3bf15440288396a3bb16341d851d98aa6456a8ebc5510aed45f609e84968dd7442c375878f06cd1f3e3e790558e6204327e7d05521a91dbe31286b68ebf19048be450d812616347e783b08a1303ac157850d0e1509463af8509040a1d247ec80e104a11d7e155875f0ede1d3c10151cf844a081a154c4a92125094615582a90a1e003c12851cb808645da3abc5430be2081c156850d81c21d22108c50d0e92081c2848505055a1d5c108450d8eaa0384286518ba1c2081a6d1c0eb1b4537962a280430e15375e2a282fd80860bf26d1c5f5083536763a887a11b0b151402183849743163c2d5482d8f2a20b23b9c2af0ee61d1a04ac22f1741014e0fb809500a6004a6b1c55b174d1436108850d055935263aa821299b7013c114918a99a7089404b4cb7857e09ba60cc43d070d1d962c7876497bf024c25183b2972f1d4c1024b8f840a1e9e80585a6812f2e5c5ef87a70a72025c5c78c191ac6081c66d874d2032473c2c7858d19a632dc6a44d638f4e08f45ef4cdb8f4e154460c8b9717be14e4103874b1fa24052667c5d50ae9306660c8097171e358c6678b9717be1e9c29c91cb0dbe073436685e3047a081c3a8874b0e463f4466d8da3077e0fa46c28093014a03142034cdb8aa235fa667cb97012e336c66791a3175d35fe2ed8574999f1e9c5ef85390486081c3a69019199d336e5cb8bdf0f4e14e45738bdf0f4e14e43854b97812e468c5ef803500762e5a667cbdf0f4e)) (q (ReplayFast.packedGroup 6 0x24c2c685d5204e203440a8fdb0e4647741d980e907de2dc42058b7c88b714e4403441389ea13dc028804f1ace42ec66343ab833a13cc4c8439785a232aa0c2c5530aa2036663090bb18e9004e0088c3f0026036461b803d00a614dc1c2879d203231642c6900481b30f1406c4129901a203c3d28fd106ae11fc2b840d980a61b7436584f718860f5462c85e10baa2ca2009cc3f0022014c61d801301b230dc62c84f709ea42ec6138b3d173e013c11b8031030a311c0fb809306ea1f44299858d0252201466783c5188504a638284130a2503660088c3f002613dc27a8c3b2176309c0fb837500a61f4429b803d070a1e8462c858d0e8a17b48438c47081a014c27b84f5187642ec61387d1007a14dc1c3879b1fa2175c2ba822b1845004e0298c3b01262cf45cf8031002630dc29b83850f323f6c3bb83b280270f1406c401180a606f40e281290026314461f81a100221ee462e8c51186e06f40e281a108ee0e5c62e8c51186e11342798b2e872f1f442268535007a0e1c3cf88190f321e941ba8b8d09ea13a427984a3094a311c1bf903b185607ec2f891ab0c8a19242898591075620043e987e108b6117402b83968fc313d427b8b5b099227623e8c4f509ee154c2a88c27217630ea3dccc5d18a230dc22680530d961b642798c4d0cd6192c3c4c78916d9004662e801100a51e265b984c913bd004629a8b75188e17bc21b878918761544008478989ea13dc1d0854f002300443bbc58d18b103660e781bd09e6310c3bb8c3b167a03645cf477789e613dc1ea8b248be700643b640138252004c3bb85f30e7e480436586d909e619ac3c487b9094610b45b647b98da61b2c2798dbf08862db45b984c70d6a2dda3c4c4f31b62128c5a145f3802604a43bb92010f1217ca06cc0d9019623ba2f9c4f509e61ee46ea8dbf085a17ca3dcc0530da61b2c279864b1b6210dc25186b516de373a3c4c64321491dde0298d8d0f121ddc3268cf88f131b2c36c866c8eef36349008d73086e2cd23b4c73f1af1106e27a84f70aa6154465990bb1a990046251837517be1edc3dc87cd0e8a004420d474789ea13dc2a985510e8732ac85d8d208e4313d427b8cbd217635622f9c4a316d211fc5b0441189ea13dc66690bb1ad5004e09480130076322a009cde3240236d42f780530e4214d46be809306ea1b2c27a86d909e6377c2c6873f0cd63714218864b16ce2db4445841108aa1d1c2f980128e7f1b2c36c89768e4313d427b85530aa219ee66090bb1ab904a60298129238a0f3a2f9cd5d009a13d427b83a28a0313d40aa8496825347fc6288c3f0252311a241c54b071a0fc64aa883c82533164299858d17be3f6c4069004821314e480340af8cf613d45b3848116e5014e02980af1a7a152c4be80af1a7a014c08491ad17a204fc68240af8c223242029c1090d961b641f88dc90cd6418c6f780531a7a04a405783f11b921b64365866b1082120c6c186d309ea0f0c1df8ddb1b4237a435a84f90d362e02241cb3d1ac214046ed810909ea13dc1e28da107aa2d642418b508a0304242518db9240231540a18d0487e304241f6c13d1079059e25189ce815f042409e883d015e360c0298d3d0d961b646e4866b077e2f4460b8109027a073c27a81bd1b4203640658c5e815f2f44084813d02ce02bc6ed883d0212372442081410946262a057c053015d059e0b38bd1182e04a40e781bd1b42036406586dd0d9623ec1f685e111f9061627a84f3084a421c01085210ed1059e0298d3d02ce37bc36986cb09ee0f146f48ddb0d6a1a6c595416797a2305c0e781bd09ee368406c80cb11d504a66f78109027a13d40b38c55089604a20b3cdef021204f427a92011b7210c4094c4971b91014e6f789e100a6010c648412783c21bbc27f80ad94321962029cdef021204f40298643211e25e46e440539bde014c2f78fe480a702b46f78541070e1e7c40c879901c21e8c0848b9309ea13a42798db906fe40ec67588170be21cc42a083710a02039430a861303aa059c2f982af055a133c253832d024a1f843f287770f121d0c16b8053221502b66f78541070e1e7c40c87a30e621e64070837102122e4c27a84f307e236e41bf903b19d607ec2f887211bb6480462a850101ca184c0ea8185055a02b426a8614815b13d427484f309ee2de45ae8129024e02b43e8873e9083042436584f50db213cc6e4866b108232745bd484189ea13cc4f147219bde1e7c40c87a30e62150439086951081278e2418ca4908313d4279837f207633ac90084e718aa060428047219bde13d4279837f207633ac2f8861487e337bc2a083870f321f242f78109082a04f436586d9108219b484741098212360c6f4858d07e234f43908ddb164236e4251843516a6278c6f785ef0836003c00283b319bb1ec41c449e3964236e43908ddb0212360c25183f11a7a10d46f48b531b4633ac4f182c118a92d4e2c687cb0f9a1ed43cf83b300060e224f1c3f11a7a1c846ed8b211b7210d46f4804101ce278a590c7211bb637a41f88d3d09ea13cc1bf903b19d6480462a8041089e03944f1c9e3071125fe28b82688e4337a40848d8307e234f42c6897f09e6305c049803d0e42139c0c08b21240e31549008db908163fbc1d94b2189e61c84273818107e234f460b803d0212360c0498de907121e8c39280a88e43) (ReplayFast.packedGroup 6 0x40c08084f509e6114c84a8ccd06fe40ec212908719e6038c01085210bda17cc15682cf04411c2632184948be71c243b844118206104463884531931104620891ff19011046081843d18e1040e08185190a96421c2088c99087e3202208c16902061464843854b0e7e0f0c1e28411087e17ca081c38d020517ce6c68c1f0fca37ca208c539180e35cc6c887e11b79040e0b484f509e610442f9810102062f0c21f843317b2120c5e34103820237d41e18103190210fc2198c990906321a081c05106e614e412181031a061c1c3a588068207090c29c81f5021a04f40a08103040e1d243a587051fa215dc321908f1af2024c60644118e42104408084830e7f1cfc6f1843f1b691cfe22884391b7d1c8627a84f30be717cc2124613a3be16ae3d68750882310448ff85ab1bc6112c6e245ab88a211146ea44118822153e22284391b6110466da84331b8905a60b480d989ea13dc06c4169901e1d9429c82430a9e1cfc0b484110ed617bc01a8805087e081c8df874f027a050440c87210c26190c847445b806a14e464d880b0ea6116a0b4c76b0a9e1cfc08081690f7210f439084830e8505a64078765048620140b485aa8a9f153c8ff84108a9f13d4279837f2076153c3b4882b08a610948438b6b0e8520ae4078765048632c43a7881917ca1c8401a85f10a7213d43098c250c8604f424e47698ad61da23a1c4f509ee1d0a3b5c56b0ed5205e1d18815802a1db2402c0e701ca201439f86070a9d1ee622584330f71203e59e8c75101e35442b58815018a15cc08487510e46001c01c882b01d235741e08d4c902b2cf44078d5109ee101c36e86cb0ad6178a407cb3d18ea176c0868539047a32b4102480589ea13cc07180e708561cfa3e8c0e70866304a2a7c4f509ee153a3dcc41123fe1cfa3bbd1b1040d04362a885530ad604343b5c0070ae51da690080128a9f338c85d8c9e821b072c0de810d0202056c2a885530e4216ac0a186d90ad61b2c339865312e1043627a810d0a9e04044aa84968e7f13d427b8cb9217635522a7c73f0a9e15ac16080128e7f15ac39f474789ea04044aa849c821b043441e41858482081a086c54f1312154459e8d550a021f443a3818501ce14142b5813d021a1cb43cf876b0d961b648d689768e8f15442a9843d087e1d1c8d68410830b00fc0c2454f8ed2153c41e476b870e1d1a2a7c1cb0db20b842a885530a9e255459e9089195d1da60e586d905c2154c2a885ab0a0a153c0c28241107a04f40aa8765006a081c3a8871b0c9232bc03a804d04411d9627a84f7176e42ec5d4464989ea13dc1d045ab89ea13dc67b90bb194516461218cb08ae713d427b8be88a2708ac1218ba8830b13d427b81848837010c88d4129847a014a083c539047a35fa009c00717b9004662391fb185500264028570800f002461180110012001c45280530dba1b2c631841b1916004c6389201020e321c84683bf0bc231f42ea84f916e1041e02988a518c6106c645801318e2163c29983bf18fa041c40a8723207e04a2009c58f012214cc1b8803d002632649008c81086a416c3cc87a30f3a1f243929019058202a42d58c65099e368a252c4cf09aa2da220dc8a518c6163c29983c318e200f41c2879d20320f040838c7c881f44d4836401386e211343b2901b20b5004664a800980a604243a690190a72001c45280091852004462c4009914a09c436e86cb0bc6014c084874d20321d443d08723007614e4004840f1bbe337c66180cd0192369c5ea83bf0a02004c6e78441070d103e27985d7200a16a45598aaf0b1e131c66c40139a863344008c58f2009002636e86cb0bc6014c90083c302121d443d0803b0a720f041c280091a5d001e02980110026001c29c803b02121d4439187a1081e362404980a5019a369c1e283851a85103e0298539007604243a58fd1047a175c207841b0c9236342b9864b0ed1103e2c680930f7110361c387a308171d4c08440078022004c003840a8013073c0de8d2b01ba176c2524007992a480401880530dba1b2c2f180091902001c094cba5236a1cfa004c031007a480464a80091ae634bc5e18b3d078a35543b58d908013073c0de800702520f1406e85911b2d001e299803d0012000c00384f51a4e1d1c2c685d7200a20347ed85130766103c2068b64825314cc018800109ea31e45d2858d0bae2cf48028c750aa211540948b7c8b231754252c0cd09ea13cc2c8440b88163252155c0e10555102e009801100a61b7436585e3094a480463c87770bae102a3bbc58d0a6613dc80288150e4603a406280cd080e3642205c4f509e632641d58277154a2aac2058aae894b00440098c7900a614cc9008777101e48041e284a4901f163404983750dba1b2c2f180530a6613d41c28d2f0e8e17bc2eb9005101a3f6c28983b31112102c44847778b1a024c27987a30f3a1c943bb47e58a6636ac20887e1a04e0f544068fdb23b915d622a8cf6894b014c29986dd0d9631f42f090270aea12944068fdb23ba0f5459e8c748f7313cc3a8874d0e461dde80c80a90b561d160c0869509cd192602992011ae61d443d08649177601143a291071a4d1d161bb905b085e14046bc46498e963f443a887a1083614cc1218ccf1ade0f1440d8d268b2323f4483840b120515d60498533204e449c3ad44a58a6613d45dd8bc3177e)))) (q (q (q (ReplayFast.packedGroup 6 0xa125b3cc9f00d62d9a65dc33104d11d662aa80590eb2084a65cc30d059132ce26183d099633f0c7b585d71ed132be17c8962995b019c1104249849238cc1188e18849309241178f2c944324c451d82e914413296122822d1c15328e27086b4993f01ac10f47759c2208bc77146f18de2077c3ba4c9d80d2119c1d349ad950226b25b9c5d71f151f863f08b7299373e9c2eb8fa8992b0afc2a64c91819a397a63ecf1d04623b8a63cc6ef03c2122c2814c6198c22a62635c29f118d24de49b8293123d1d763ae821298c731ac2ec8c6298d73c9c2ed8f14982f079c60b4c638bae3c4a630c6c9176e45b44fb8c5f853e231262cca9b05ee2a123bac2d70eea0d9a62ac2eb12711d663ac87ad1e71310e0ef8c4297d32fa44624c438916305a615c2491c6930a60e380d6984b3b2c8148796982f1bdc88e879698272a1414b8a6c980701445d44bff9c6a0324738464d8c9a3eea5f4c29914d92f9620080de815b02b414c8297118502b653582a1118102ae0568502814f1c8c07440038156000c0534ba9806e2ea25e8c06120e9201640288c3053a22aa5dbca85053a27da5d4c073172740e440d4b8f816a2d625c6c0b505092dfe14a8a7296f70a0c2e44b77816a07ac06f4b6f836a070406b4b6d83d6067a5b5c06107492da683883ca96cf171c4154b61a02a0e125adc10f001e02a25acc1eb01ad2d5e14d8a888edf1b44364876e96a70a4c54c4b518a7e2e3a284c5f50a112d0e01d8fce967346648a0440d898a1032597c03d07092cae01d91e8965300c48f34b2583b6460a41ad1a310691da68508768964300ec1034ab3807e081a557c537219919d61ae8674955700f41c34a81891645ca50cc3392221278e26690a881131bbc04449e1846e4762184c32d0611277e0ed911493b3138487349cd89c6440a4c8c37120b51f8e0fa87e28f2f1bdc3cb498f816e3fe24c5c1b5038203724bec53710350bf62a2844f05f925e63fe8239048e38524bbc0910b1e093a48ec541070d240e8808262830b14dc021818491ff19048aa48fb8a8e199c85148ef8aae156437042d58c5a0b52475c25321b122460b984bc911701a41d14889837e06dc0d0484189c610a2415c55f0749209603281d0901f2d2c59b848712e5202e40580d1019a37ea405ce3f019239ea403c1eb01660742402c2a115091f9627b80b703a11f863218a808f731fa43e5476b89d613bc5bf476991fe263c47f847d16fd1c862df852e8e131b447ee457783de20a48c384f3229513e63808ffc894710cc22584491a8e47fc697442b880a179a206c479104a1f7c27e43d583b60642104c5f10559059e0b481bd038a15ac206820923fe10ac6068db1000e040408183d5034215ac0038dc5031213cc25183bf02ce35e2251c56b0aee365a1eac6dd0d9613dc2b583c3078a35e46e785e107aa365a215c20923fe05a436e86cb09ee15ac21584a3180e36d400383c3078a040c6b98dbd0bc236441eac3d50baa2d5a251c2090a9646bc2b5816908aa13d40098103165910ae0b482090ad61c242168455098613d40de81c50e4227340d08101000e10ac5b184a309f22ffc1df8c028e43115427a84f31672132459d4709a3fe15ac60380070e12050c67e47098ad647fc60380070206062401c81110e5a1d3c384442b89ea13cc22a842d16c10826104840d0ad6001c215445b88aa46da215c6d90ad61b2c3398c0d0856194c5f7442b89ea2cfc5a484791669082622d8537020601041c387a30ea61c8421589890ed2039c6408209048233f23b4c1030a6e2592215c72108b6040c29b896501c610ac07380e519c910ae27a84f30bf610aa390c45b0206103429b8041070e1e8c3a98721201e321a390c10309ea2cb42408b308d0f050c0a08bac88b7116c20684f509e61c8469785fb085631c407181030a7200fc3438d33028633d2390c45b02d2103469984550206483a343c23d237d116e2068d3302d215ac00992011a5e115469986cb09ea1b642b5867319ea194c59f440d881a1c8422d8d428a0300fc7fa820688b71034390868718e214e422d8103007e47fc69780e709ea45f48df445b821a15ac009850108b62eca390c54b0ad61c8439fd1af00251c8608084828d0f10343438241049631c48d68ba4881b15ac29b8721081a1dac39f824118d62f8c0038039030e040c07390ca8e7f1dac39085370ad61cfc00387b917c61da40218cba8e7f14dc081804101ce0e1c3d187310ea6081c39f47b98ad61f923b5c40d0ad61ee43f087690fca1ee439085370206010407383870f461cc43a982070ed51f9628080128fc314dc2b580370fc2001c65d8be28fc300dc0b485370206448466247698a6e15ac5cd8ba5000e00e43b447b9881a090439085370ad62f8c00380390206039c1c387a30e621dae08784f3030226445f1818919151cfe5f1873f18d5103629b856b18d2010c5f78007020610323b4c10321f51cfe0c3810e8e4314dc8ff856b180e001c01c8103070e1e8c3a9870982123202343c23d18d117ce25191f317bd15de36e86cb09ee24744e8441184a61a1a081c5f323fe104401f8539020610f467e82412235040e2f991ff082200fc29c810309ea34bc2198d3319ea090410387090e963f4429c810d0aed17ce081810109ea13cc2f98d47087e34bc1bf903b059117ce208803f0a72) (ReplayFast.packedGroup 6 0x46d651a8a4d05d6286a498ca35149a0bdc49449279262249c14b8920a36311f452d4b7b8ac22dea70fc9f5140a0bac4f84e179c3e3bec8d88e169c3f46d48d882271c3d46d671a82291e5d46c611f82331dd13efe4f88a01123e3efc50251ab985241ea8c1cb1705de2b4a8beca39143e0bac52f517383ce076c4cd515583ce45528b3c621093d45560ed89be8c2f185c1c2514b942228dc14b8a54a2831c4c1014f1b885e3c6a89acea51d6e10ec756513185ea0bbc53c496581ce10f44b250ef859a43bc163512f88763f92891c53d0a6e3c9a890c5390a7e15147ce4e418ac2087a71ec22b194138e601b8fe49c0b3814229843d1ee538167ae843f1ead380e71c8e031c0a10ec7044e399c72114c21e8e409c7338f421f8e38a23b10f478d511b8bde185288acf011d1610fc78451118ade2d224a3c293128d442e23d8b3aa207283c51a82971495440624f8495026211d281dca4d149211fc5224fbb949a292424589289f6b2934521848514913e7e8558a6a9d9b3f1c0af47e18fc23e5c7cf84311f211f863f0842f088e3ed23f0cfbb08763eba3b7c2010edd181e02084531fc903f630380fc8c4b18942a641d983b21f8273dce7b1275315673d8c5512891cd617887348fc340ec3f04ebd81ee109262ccc5912792a06766843b1d7926b64d68a8112d943ee2398768a1df03c409050e78c4219b286ec3b507c526f615e804a9237095413841d9a076077c0ec891a86730ce4195832f13790ce657d832913d905c6129817106720c8a868c253066a09ba491c9df12464422847d08f059939ce71b80c91ce543362da910902ca13544ef83d58f0e033439d83d4a197183c24290c389a240da855c34904ed39ae73580c91c5542a619a8276a143135c86e4df78dca122c6fb4ff59fea4422831c33506451dbe831802c8c3b1b4430e876f213d02ae377862b08fe02aa07ec0fd0851425e0328474a12b0cf41b550838236420a847c3351b05400e1a3811b05992b26158900306411dbe1a4876e957b151420d455580b21552468c8d115920a8455e48d191a224226c4c48511d92b2658a829515912af614c8abc91a3234414b88e2950304f44d68d89150102262ed8088a11b0d1c1365087868e045c0cf4ddb8da21b5c6ed4e539d2600ec729506d880a0f2a832c0fd0ebd375626a8dd4a0c71b7c36e80f51a79416e1a382768deb1bd41b34ae9893e082a4e1c9c315d20cb458c505581e604824ddc32b137541462af83a895970a5c56550419ef2175c7bb4811806a2042601c53d180540b677a8f79205a3d6264dcc9b0bb617647dc503b83ce076c0f08912a07323fc3b45035802e43ba819c55f074130a60db8c28a04f1454813502d8a7e106a30ec3490c3a425a09acecb0269037e0db80de8fc325840ea89c28ed31da44d687e0a05307fc1385015960240545a34aff88fe2bfa813c5170b91407629e8ba8a02b0a5c561406580ca0e92807c0d7200f02d4609482d9f8e20b40165005836a44ba801c1bf05c12a065408b489ff3009c0904489891612245864f6b820a135c37484871ed53fd641986a49b1312245984b2589aa36245924b7f83b605945bf892306093fbe243893c9fa321bc436852e94df155c2bf482d822a05623c9c23b1c35195e0ec832f06a620b432b479194de27ea0d6c10503be0cbc26b83530f221e4c399873b03591cd6092862d0e6904de17082df026e087a7e7c1b71f9d29be5378a8681bf071c06f4fcf838e03727e1c40501b53ea60da836c8e7b135c39e4fa78656305a7c5c1fd04020b7a7b5c1d509fe1fdc3fa87330e7206b60d681469ed3135c184832d02ca4512799c5570af93b3e15a900c8e43170c39046578dca183c32b4ebf9d9e10bc75f4f158dbe1b7407781209e272a6c49e848915213b8e27383ce9c2b1b2436b8e149d970dfc1bd846c9cf741948ea4e3f84020dfc303852e86830d041b54e33856a0b8270ac61b0cd9382e15a90f48cff40b47bb416b8cfe05ac2534c7d9c1631f209ac13508e5382e11e82251e6525e619889f28ffb25e412287fc94df0a3c5374dfb82e606826f7c4e1097d37a620285e4951b29dc503828f1519376e26081bf08e91cf6351873d031d0c1e33e83069bab44c43524c4385ee310a630c32f135d29ae63085bd14d627dc6deca85198f0a3c5364a6b998e36f2461d0eb21a11cd639a8656918329ac6ea88c3051e23026eac8ab14d7410414d829114d53726158900c9b7b27dc4628c610b7a0a445364db9867e448a6d3cedb047a3a626d1d0ab073136860f081dd1171362681984fe9b070aec1644d7f8dd2134427f4d738dae1b243364d6f83d61f926b0c4d5065e30920a4c12502910b5609282d4994f12fc25c817720fd1e5e37b90c30f2d232637781e111912dfe3798502951304940a348c985ae122c65340ad815a23245bf8a889827304c54c4b6589022d926acc31903a135262458b048cb318b417886589a7b03e40e846978d2e1ffa68dc51d0a36459a2aac555073534160be817508511c5e01a859100a21c5a67bc13b05c533ae6a4874899cb00840404ce38aaa47d266fc1d9065e0d4a5dbcbb71531330e01d8cc3199f471c1034cc78d9245b25f4d003076506b60d6818e96af114c6eb4a7397d2280c464829114e520164028a0316ae2322662d0bb206a0a1265ec3a5017a)) (q (ReplayFast.packedGroup 6 0x354e27884eb0312314c84983b5164d00060008d4117ea31bc06684f109d60fdc642d1ef0f8d30c627784eb0c9612342258431186a0aa46964bc18fb21f049284ba38b560a9a591c4f109da13ac2ed83f50f7a1f147ed8809075a142c083480389e213ac2ea87b907ea34b43de87c30f4a1fac153851b1a3e11442218c35237634c23ebc4f109d6494a04dc4f109de2c8a03fc4ef09d6111c32583830fae1232037c4f109da4962000c3fb0a32000440187990f4601fc7ed875300de2f4c5d1925f0086499c5dc8bc10952424c3f18b9c80df1e6c3df84f109d6026c1fb80cb17c230c40378abc98631e8c3a987e30f323f6c92f8531006e31fc28c8d53231a32146184d5380e22af2642cc0505522ff25cacc0517b62fe48dd8c0a900714c440d8bd31746010c821407f8f3e1fac03f8bd31792113428d407f8f321e9428c853109e213bc01b8c7f00fe111c22684531b8636cc62791bb2496356a03fc53100fd026e64980d1249101fe068926a80030fec03f85190a6213c42778001009a018440183830f321e7c3d28fdb0f921fac1ca925f082a146c6a98d4b1ab60aa404d480380020184026807f09e213bc21d8b950f321e941ca8c731006354a5cacd85208600f45f0400180fe00042988b950f32361482183831ffe00bc2238c21010205546424b958f922e5421d8414972b01fc7ed925f00021464298809b008a020409e8155172a0e0c834879e972b111c2268b94a0d31fac3ed84ef09d6123c28d8b959b8636bc1548d76813701fc27884eb013630847ff879b0f7e498a28dc4ed09d649a204dc07f0bb248c203fc0010a62324c0218c7f1b0a1e643d18fdb0ea61e946dd906900fe1f8c62b407f972a147428d84f109da13a402280f3005a022c1d78d87013e026c800807ea0d313c4277804d00c20e546b24c7f887641a2000c0c50a3213c427784eb24de111c229843b248e49241fb87bd0f7e1e943cd904300020e546398c2118fe46ec6425247818a14c427884eb24da491c1c2526f818a14c49355069870e41a420ac4ed09de17bc20a526d8086324a935c4f109d60fdc91583828f7313b427785ef086e49ac3dc8414a4d713b4275869b086e1362933c4ed09de10ec2f792670711200e02185190a622fe46f28dd7100611342298d4b1ab60aa461c52698d361362933d069082949963e487d4a4c717641fa52618fb61eaa92fc4f109da16341d642a789e213bc153525d84822aca92dc1091839496604983aea4af062426d52559fb61f9a929c5d507e949462ed83f4a49f03cc016524d89d613c459343fb9be213c42758c1d249a176406683faa49b1f1c3a990d5192d492e0288394a49313c42758d85248f48ac1fb523189e213ac91845f58bea0ab237ec6fd06d549162568429084a18e48a9507b80f641ea8e7c58d0765456e2a291cea1f300c403942ab8aa6013c3cc90f90eaa456a128c22705a2080c12887490a1e0aaa3cbc1e70f2d490e1af86370dc1490620180b50bd648ee035923a8d770d2c35d523f8af615e4297523d8c6a19b26ffcdff044548ee2b383a4a47318f42395237862a456291ac51f0a2e16028d9c543236545160b29145221148ce00f80b9044217aa2ffc6030bfe1b82918cd8524560fd2917c55d044148b6372867d221220ce41986a287fb0ff4915c7c10f3948a62fc85f70dc1489e08b811f2171489637f85a49a032e041958af499ff340467f81d0a44718cc318852ea4431c04808521f81d23fb48ee4a3b8df21ad250ac405079901e631a847280ef01e40008076915b22b450a88bb052a28ea819c3a1206628362b186e0915b28341508297115928365068299116505be89d828b0b8e40ca08cc11902260d8485c81d102de4412531d199005a42e402f828a947b28f445e82a114c53cb611282391e59487600d8023010514ae36b82e2857314ac29682b9005921be290857c90db21b4437802c80cb1484032521b91da2ccc1508afca4330b142fe82baa42f01840415087837207045b69087023e462290ac6d10d8a178a909c62106921aea340c57b0af21a020b3c16700a5044637f85e882170444002810aa41f156c2bf5209847633da8dec99513460a5c4cd45578aae46f24ccc32b1331481e514899d065228d24a9c2f305ce254a4e1c99b147e0cb451343398672270a902c28323cd47ee37986e9163947d65a58b01065e27428dac537165d448e29e8b2e96f7165c5bd4e338a8a448a1a0c6fd0681382e31d8e3285ab0bc416a4cf78a7e2c8264fc63b1c152d9e3208cf6966b159c64f477383f61dca54fca9f166a2d2423c8b3e95b746d456d82ef05ea2b3a2b0c56116cd2b6e56d82e7160947ce7e782e2a3db1bbc27f510b803200840424b35953e12148854a9f96622cd423f8b2c927f24fc5518481153d250623c8487128147a600d802301092dc6030882a8b93155c2e44b0b905e3aec224842f1da125ee4bd8b7093832c344e084c91615440e88191e9158a0a3c58151e985260a7455c4f15808a3c528f3c05f1c8147661c391d589b21fa63f4879ca23b475488e8e98a3ab10ec2298e908c2f150402084530c2d2b1e147829d158d460e1758a1c95c7460c17382f515c5471e05a80d6a37f158410e4b6584a6418a4bdcb6512f6260e23c898296cb121c5b251b795a60bb44b04f3d9e7a3dda820d0411495) (ReplayFast.packedGroup 6 0x6bc36080010c16124c5a5896d13a21ef457647c187d643723dfc51d0a5a189a3d9c4d70f651ef626b832d0f67450c85047098a961db400d852e88cb151c313441f8c4614ba1fdc3f707d615441fd83b507150fee00083eb083e17ec36b8ecb0b7e170c1fd852e871700042a5854708ca1824692838b1a751826304925f1b0231dc2ea92308c133f6c3cc87b30f7e1f5c6c28c8e88cb00042a38d871646379a20fc6d708ca11c41ec870887f713ac44043e382ee00b2004c6f90cdd000627884eb164e0fdc1f1800107f613a427583eb00120dfc92a841f11022cc4390860908d20e74344852f07760f947ee8ac3039a02dc37088f10f7a0a645a347bd89d213ac34186ff1696183c5a446098e420f841f383bb038e48e4297443f8dfe1b8490e868880130fdc1da84ef09d61ef41fb83e307f60fac3048009098207047ee86d70d922d8c307866f0ed500261f583f709de13ac3de888d111e002400083fb0da21a241f0855b087e2d8a384c1bf038e1c2426047bd87ee0f8c1f584650f7a1b5c36883d9232611c23dec3eb07ee1ef40e385508f7b0fac1f1846507ee11c436783db0aa30ed47ee43db83820f6c260446588de11b40e386d707cd0f8e27684eb07c62d0221fcdb7087610fc2a843e3a49a1e6c00084ef09d611943de837f0f820f8c5c088930f850f8e926879b07d61f6427083e28fb31ef427784eb08be2cea3e0c4ef09d60fac7ee83e10382117c4ec8b808f7b49343cd846507d612e427584e1169518261f584b909de13ac2708b8088cb13bc2758b3b0f361f641f58001249a13ac3de837b08ca22043e0446587d61e6c92687d90f7a11941bd862f07f61f1c3078001035613ac36891e311022d244e88aed0e42124c304896d054a04147b447d987d600043cd924d09d60dfc92a845f083e0f84440872087c70f841f186d1227d12e625c84bb0da2451a317c17d0c5d1f1e2758b308f87107c39047c187c23f7422f839d03821a2426047bd9bb60f82344c6890d1a14ba34fc543086e1a7c88d479b87ee0ed49264571816e0f9a2a8cd3b235e314a225c54118fd0fde27684eb16810fd623383db03a10e0e00b8ff880ff156431c852e801300241fd83f700fe0e0c5fa438b8baa0e2a1c1c00907f60fdc03f87e718dd002600483f700020e341e183830baa0e2c3f38c7687072e645948be0801300241c183f700020e345ca438387ee17541fd800109e213ac1c18b2907ea1f0c3f5851b08a21db40248c20870700041fd838308a20e348e1438387f614d41fb85d50d36146c3f587ed1026207c804400987f60fdc03f8d3507f60fdc03f87b91a5a0e0c00485d509e213ac40183f50a421f1c5d3875317621644637438387f60fdc03f85d509e213ac1c185511a3d0e0e1fb85d5000213c4275838d07ea1ef43d282a7176a2ca4639400987f60fdc03f85d509e213ac1c1838b089600242b88551854e15443d445719a3e0f0c6a5444b8baa13c427583f50f7a1f0c3d287eb054e146c2218d56801314d46e180091ab50e0e1fd83f700fe175427884ef09d60e0c3cd857108961ee46d7864b08860fd43ec848c8f3713bc2758d311a5a192c21891eb091915c61c183f70baa0e2c2b883c31aed15c61fb85d507160fec5e08431078635c22a8c7c107e9112e6e18db30862491a1c1c3fb07ee01fc2ea8535000213c427583830c960e2c1fa87c30f8a1f6c40485510ae2110c2a9844b071a1e6c5cacbc9165232223cdc3fb0a6a0fdc2ea838309e213ac1fa864b0f8a20242b8807f07161f0c3ed855308960f0c63b87e717f9112e2a8844b0886349469a8c35195230c425480f31f8a3b3c212438398160e0c1fd83f700fe34c4000879b071a2f123cdc3fb07ee01fc69885d51abe0e2c3e18d770fd61e6c1e18dc28f3741a428d438387f60fdc03f8d31000246ba03fc5350fae01fc3de87bf0f4a1e6c1538fff0706410c40d843b007a2e521fbc3fb0a6a0fdc6a0807f1b9a494c21d8dbb24aa117c6b282a70f4a1e649368384a4ab13bc2758b3aa4a714d46a0807f1b9a13bc27583830f321e943e482a7082a35946dd845f16c549462268dc2a49332146bb51c3a35e2e726afc4f109d6357a1fbcc1b24a249246e6800107f613c427784eb071a2f4c06583f70f7a1e943e491c3082a35946dd845f16592c8e5918c92a4a3306c000838d17a60fec27884eb01960fdc3de8fdb00de361c1e1876d1bba01242288c56a49300041fd84f109d62f042218ddd0786306c6c3806f0f661efc1fb80cb071a2f4a5e0c3fb09e213ac5e085508fb31f043ec52479b8636cc2a891eba4ca1052834c44308a2312a6afc0cb07ed321601e806f0f620e125cacc05172a2fe45cc85211909102e20587ba990b2e9c60545a38b1a497c7e685a2979f497c92a851a9653175427884eb07ea1f1c4e4c7530b210e2e27884eb24be0fd43df87b2800300041c5854907d617942ed84eb168d048601081208aa313bc27591ea80131544153864b0f4a00223f3c4f109d6175464283f4871700041fd8549191e305401d8de70a3214c427884ed09de13ac1c589c90302354c6ec869b09ba1f9c3f787a50e4a02a4594800300162f3c0628395242e357a6a9c4ed09d6138c5a049c9982a00ec6f383eb13920f0c8f88d80939330546f384f109da37641e687b91b6e354c4e483b5139d))) (q (q (ReplayFast.packedGroup 6 0x25c36f86cd06be0d6c2358291051e0a4c1078ad508562352235c36106ba32d46918d3f17e616341fd8299083231b220fc039030e02a220cc53f0f4e33da1fdcbf306c20d7465a8d231a7e31b467b803b014f029c3a843e38b1a33dc01d8b510ea20a6405343df8dbe1b341b0835b182610ac460439186c631521c5c667217d0dce1b98ed31f2e10f47d743739d7e11242198f9083bf077c0f1889a8013188400442d789f240ac3818582849f073c0de84f701ba466a0fac0dd0bce466a094c6670929015602a8c8a820713d427b838a80af1d4c6f240559822093c5e580551a6e0fec6eb4055849e2f2c02a804700ae040c50a8083044a017c660410380aa04a42a4857f0aba08946604057982200ec45283bf19b2377c6cd853f21aa024427b87510e9a1c8c80c80a5204603148ce405598222af469b80551afa377c67b874d2032229466c858f0a7e0efc2d385d91b35015620f8c110126093c5e58abd1a6e2cf46ae8373007607d4103875100ae0f7c3888059020646b402a8de28207040c0c1d1a700a5015e6288a7f000d01561f1803b040e1d3c40c87510e5e1d243e48fd901260dcc0fa8b9109d213dc1ef87111656470408786152366016402b80551a3207540c187150e8206cc3f987850ef237dc16b875719d20c244c490591b6a336420c830d07222bca1fdc6d909ee0fec6f191ff1b6a10f421780071b8a2f44233c66722010fee229843b18a248046da424f982200ec0fa84f509e60fec1278de30a86119c6be88a519b2024411d82070e921d443d0846b1a6e0dc41c387050876038c2128db488d7229466c83bf1986032c6cd4467849e378c2a18c110476024c01d8bcc849f304401d81f5047603241278d5d06e61c5c029854708ce35f40498abd1a6e02941fd871f0e0a0f7c8d78c5088cf229466c8cc3083f14fc6ef424f84760fec01d84f509ee42ec660841f1afa229466c827b049d107e04980c90076029439187512412377a1fdc4f509ee013c028867a87eb150c3bb911a87bf039c07283de87c717c42f783df99d226246da424f81220f7c28385050eba093a1efc20707ba1d242858fd9049d0f76675820687b71c0c2f143c9966a030491d43c789aa076c81b43bb8586056a1cfc1db21ad0e2e2ad83a086cf13845ae417782f60f8a000d24d07ee0ed41c583eb02ee49541fb839f0d921b1400084eb22920ed44e686ad07c23f741b3862708d607040dc870116622d2c275817713a21b14000860b0d8206bc0d586bf0776040416082c30e7a0c8419c43bb89d60eec4e8815b12da000430586c1035e06ac35f84eb23ea1eca1ddc3f7073e05dc36486c500020fac3329149076a1ab41f08fdd06ce189c0dc80bb08be46ec28a849920fe2e9c00c8d1a873f0fdc00085fb02ee1b2436283eb076a0d9e1f083db1fb90d4e1fa81e9093d05de0bb87c683471a2429783bb097d0646175865682ef0644321817700020fac0d1835306cd0dfe2fc85fb11210d9e27784eb09da2de41da84b90bf6189c2a583c886a705dc27784eb09da2de400083eb06a6152c1da83ca86a7130c0c886430002068c0bb84ef09d62e042768b790c161b040d781ab0d7e189c2fc85fb076a138c260862f13ca070457a8985065a2df43d9905d130220ec5548c9f0f2a2b841b390951625068e27684eb09de05dc5bc800107d6138427684eb09de2de434283b5194e17ec25c417d82fa1a44190419189de05dc27581a313ca0d4c4c0876b000218845c084d706fe064419790c1162506460bb876b09d613bc0d189e5000218845c084d7111e186c44686230e4213b45bc860b0d8206bc0d586bf07d61a8c41c873b076a06447ee80b7019a24021bfc4ef09d600043108b810c161b0435f8327057e1a8c85a883b15c21e541b38b13067a2aa21b3c1ab0d7e13bc275836705ce296a0d1c4eb02ee13bc1a989810236068c1a38aa8834707a427684eb09de2de40b984e303450d4e0bb876b00020fac27784eb073e2794446888f09da2de430586c103561afc31186210c3648845c0872116260dfc1e3883b0f2a0d4c1798a5a878f1a8c26183b507990dfe27784eb111a223c2768b79064e0dfc680439f89de13ac446888f09da2de430586c1035e06ac35f86230c42186c5c087210f660c9c1968af506ff2aa486c825924463fc20bbc3f702ee0734274800106fe48a40e381c107d60ed44ec83e106f60e741cf83dd092618d437084710d1a12ac38483c687bb00041f586270a8e178400085470a9613ac5a48b4707ba35046f38c930ade2af21eec0010a8e152c2ea86091a750e7e1bf83b502ee07044ec81cd09d20004914839f135a189c24f854b0a8e34c43048dcc873f0dfc1f583b507c20e741bd8177038227640e684e9000248a40e386c1035e06ac35f84eb0c6a3fc4370868d0e120e7c23884ab078d0e7e1ce837b076a182c22f84b909c61ef420f437f82ee071c00084eb0dae170c2df83df08ea0dfc2fd839f1102107a1cfc6d702ee071c1ef8475000217ec1f583dd03822764313854b079505de1fb83eb0aa20fec1fb87c1073e119c22f800107d61f0c2dd849f0da20f64260817702f606d425c85c706f613ac27087bf005a04740ac9187205623423e1c3f70da20fec3e0845f07b218bc1f584b923c613843e147bd9126212c42687bd10e51f0e27586bf0356) (ReplayFast.packedGroup 6 0x48ec84883c903fa0d8459e806106f60ec60e8809d0e12056a118c29d053e237a0b0c8cf010e22b4118816114e50b5e14988cc82c31f640b04231919e021c8cb8b35119e018404188ad05ae230413b85cb087e011c3f382310c3e09c481a8cb50b0e147c3f685a716d6024c1d8880c887f233c19a88c085af01844678083010e10fc91a82d713ca230216bc1f105ad10fe4678b1b010e156c2c98a1500c2020c00c8b3d06f62b0c2bd84bd0dfe10fc5794b1b915a2c3e04b822d044a319a456c8cf010e22b4539919711812bce2ff8428915b42a44678af300c2020c456804704e240d465a851f07960ffc5b54a139172284c14a8a3895eb0a545054af3919e1f640434abb8532283a467c8cf15762b9e19e8276919f233c4fb46418ac619042c94ae188061792467c8cf166a1efa55dcabb22052b560f780dc958f3e1c7d584531d8d2aee20288cf0bc928f61a48272919f28f459a80610b062f4491a8a150806179c36386fb0e0602dc06e81eb03de02144f291f3104636f44674a3d947a03541b78abb22052b0e2b186350b252afe2cd831504d50ec67ed83d307612aee2028a3c8fcf2aec11287e69577399411e8e58947b28f452dd185220528f637f85e7142b16ec5b849e5a15240d24ecc0f90059273653585c28753453c5b3905107520a2c2b1913c9303139c1e8497799223c4247ec90f05362c72475c69903e21b1c81548e992120a6c58a48e1868e069a46ac2d91ab1234e25484e691a31ba426a8ff4919f247c50089f513262814503848b1ac11536311854c915f097c2e090da913706e43648fe09097318c308884a91273c0c78b843d1d2522462438b7c911f17ec214488d8dae1b24339461fa24238cc78385331e09186630c861f0a5d21ce1a1906e909b1d2c2858cbe9097212c2ed8b7290973e242ec8f9c8c9b19347dc46158e02185241dc83b147904660f4811902b520ee41d829f053a239a41dc90d05362c6a410c8fd14aa0a6c587481f9eae10c47ae48138b7e39f421d8e828463204c118823d1dd1204e79382251e690b9631b82e48f8318d423847bf8f7e091c3e047bf90261efc7734813845a1f02404cac715760a4c587480390060a4414788e090072aec14d88ce8fdb1fb411e82251e611fb678782311dc10e4e29283928fcf08c4731416182c21f9c148828f11c91f9e469829b157d1f6619e918e8faf00f43e1c5370aa62d823cac37b03fa159c3ca8fc48f831efc76f82311df11efe11e8f2c8f7b22cc17588ae8f673c8477e82c31d251e56705852e8f0b08e487f477784722af234fcb351f8a424480690ba8d3307c48b7918e8b8702d41454501816e16ec2018fdc897b04c431a849308e1107e3878d84881f04bc656410ba192042a1faca6b0bc501c64fb88c500e224f21f1c40f12f90e4e12b8836872305146814351809e08cc1c9430387ae48ea13dc57b2445098e29085190af90946110907300c63f8210ac3d70749084631b90ec840b1c04860418b831622fc1508a3e83170a7414f88e8801b025c0e481cd0376070c0068ce706a236b41028dc1042234540c58c490582320c67f8dd1044e1a7c2a18b971041062e641800d19ce0d446d682051b8210e41088d150316039c04b81c9039a06ec0e1803f021e1cb43a78cff044e4652108c1c3001a339c1a886d5040a12f46e081bb0d9a36b404b81c9039a0d7c36d835b057e0af46418dd1189233fc3378543007e10dc073822707ea47042808695099e13542e18b84840b1ddc1ef8c0919060f0c1e28dcb1aea14146c9400d990608440dd800d1a2a081466b8303012e07240e681c304a10816102821180763022102c36106ba32d46ba8dcb0b1a003468a853f0e161d443a68723203208147eb8dd0840b14fc6048093083e0f8c624400d8eee0f7c04b81c9039a06ec0e18211058633fc16882631906025c0dd81c3039207341088cff044e0b441618dd10a861ddc1ef8049068e08143a4875501c2082400680eb042a36b42a990551b8e469c0af42638db61b34337835f06b629f41c891a90d3108466e5821106ba0d8413d8cd704c6005c3c2427b9906302404b827b207908466418c49007e372c13880e504211e16152877707be441c164425184a233fa3bcc44d15551dde3bb8dca8b870bdc2e147779812320c3b5c03d0a7a2b9c86a450984f625da1f1c0930b1a435487187490ea23f6c39183b30152128419691a50a1236b2108cc0906c20d7465a8d75012e07240e681bb0386320c67f822705a20f8c108475d89ea44923abc5210a3216023a0c0b50e7b07ac8e943d592460fac06e430989aa277c0b283d506111c5e30082ba861f0c3c15d4711866a23aa384c045249d025604a80968dfb1c041b546df8e060daa1a2c3450df91a468df90730bd119ee05a8b8d1fc207442e28cac8caf139435d462f8c4219c230ac6370ce5182625584228a0b14fc28245f59c0a44d22f0c0fd0ebd171e07585f48b870bc4568860f15b10e461c88e7a8b7f10bc2238e7e8b1f0bd46574505807647c2274c51f0a2e15f225cc8ff166a2d9a099c35f026634f4235c63705c110ae894819e87f7427c2f143df87f609c41ef43fb98da2fcc1fd80c9175e11ac215836106ba32d46918d3f0b1a025c67b84190e92175c3aa8fdb1a72338c8ee8d1d07a62f421fdc3fb08d7025c1128c6c8857)) (q (ReplayFast.packedGroup 6 0x35b2532c0011b1d29760008da8942b00046a749eb800236524f2c01d0a5242e24f1c1db1b4527663748dd4934707546fb46f185d21bc2487d091198924361e884e30779242605b8fdc920f07f43df48fd840207f40144855836e0db2424c84920962152474c51d0a4615fa294c52d0a3a14a429190291fa10a362e0828c91cb00740f780db2256461a46dc6cf0d8e0cc47d48320905f04048bd465f8cbe199437047df969627442678b408ad318cc2b447959d7620bc3ca87de91a3011c04148cf803a1a2c347923e9177111c2188f8e915b110c220842d1f25133626684d709a62e1a453c49f11fd228605a8a18910f17bc897487d8dfe431a43dc6f921cd21e631b82e2906700dc419486d9f3e179a3bec67d03ce1df2434cf9f0b85219e86791ec90c30cd415882c490af0bd46b0481f903e111c2178f72908f09dc138833304d521060df815a8f271be431086b686f30714370402b902639da014c63705bd009601a853f0f4e081a00ec02b004a00a400e886d06f22b9c43c437d8dd22c921bcc37906fa218414d829d108e41b444347758eea08943c94833972601d2415c6cf0d8a19ba3efced5087a3ec23cac47716151e2e26a81db0dd211e44f187df09fd1e1e24b91e108e91e0638090948eff0cb4468477b8372426a3a7c5b513bd1af6098846e8d333eb47ca843b1f6d190606086bc87b718dc17081b706dd0c2628a85210af20fea16ac1e11bee1dec16a42fb867a1b7a0c5cfc5229d058e65c82cc82c305840c589f682c3058c50a83db24761a640b08361167a3f14320818b05f61b842ef914d1b920c22280cd4912b90bee7e28641142a14042cd82fa8d33058c34c83db831605840b18a15229e42cc5e883db0c1f231414d8a8485f72854280830923320bea280c93307923f8217dc3c91f8a04ec17d826906360b821d4c3a91e32091c77943a9847a08e47b7437b83d237ea1a9c3ff2475062e0b183a9142a48ec0c583ff0bcd062e0b0816307520f247e2864106122854879818b06c22cf4030837b010e0214920804704ee0f2491d85011f8a04ec570875706a50dee030837b167a05840b18a1523320ea41e483091f8a190484d860f0106011c09d90f32476062c1b0874f0eae177c13b8fdd06a7006437d898507a210a427387e706a611c23bec32b21951d3e0b183a90d3348ec1ff85e4875305840b18309031601848a790b312662f441d2808304a614542908019008a431c37d83a90c4e360a30fc29b1601129e42081a088131e3c66f43ad90ae289c51f85b513350c2689d914f23f1062e030818b010601140438a1506c22cf437f84bd0bfe0c240dc88208613124c8cc837b0bd6426c2b38257247e1fb4297418ba48248920b1c18b02c6160c2ad859302c22f448a7908b15860304848920f0a3a0bec28b8dc904d10bee030837b002e45ac3079216831705840b18bd1229e422c2ad85930b0640341528dc904ee416c8558327067a0eb404384bd0812062c419886910ce22ec5178a5d13460bec532418ba12209340c588fd11d2424412683090536229c46d84d50cfa059488489230f0e0fac3c590df094e241a184c8e510f621f457589c505f716d4184418b853a0a7c0c588d711420bec47143ad82c6483c0b08bd12122453c845855b0b26160c13b833d064e42ac82d8dc9049a14740608ac300c20dec30783ad0c3e0a745808b07137e0bec572461f8c3e274c5a7896f15de2c0c884878f2159187e0ec898d162a2e2457c89eb05e61baa1d6ca4b149228a44ce8a4f05f723440b7c5d91245058e0b08163010e02d40b780610ac23f1409d923b21220214023900d1b920bec200914c82c70584030837b1056453c060909103fa44ec2b38fc5081e190430790f50106011c0b1880505f7095c3ca8c9504ed058e030837b02c220ac8a781fd018244ec7e286412122183c0418047008a00bc00b90f50566372416783d3027a058c1b0836303e21a643ec918f1faa117c1349071067e0afc2c3861f02fe128445682fb0efa1e043bf8fdb0f421d3c1d682071dfe3c3460c8e8c915b17d44fd482b82c2058c03083a5247620ac28f8561050e02e405a883b0fb232ec8c7483b949620ce51a82a111692086098849302b51f9e00c8017032e05fa307c36103de01f47ea809d13b243d22b0d14f10560a2a0b1c1630ac2183c8558a988c1f0584043829d0b6242ac54245618f7e48ec0b1808700c2021402381610792158406e81eb21be26022b0c401247510fe158846a876348ac1fc416382c21efc91d9091049a44ec7e2813b0c820f240fe8361167a0dec1d8815721ea074446a816301f202748c3843f046308c4479829b160510fe152849308ee3ff48c783410dc60c9c21f85610c1e2d1c0f28aef060a1e1c3fc8d7f169d183e484890d11b6243c182867d0c1e13444194561853e23c419388c511ea236447b83430c1e134491688a2887f2ccc14f88ec87631efc89d8fc5027619040b0923b212215841e48b3d00c20dec238843f01060ec40229020887f0d840f7807d03a203dc04e8a6287630ec421f8820876310fc3df913b1f8a04ec320847102c248ec8488567079207f41b08b3d00c20dec1d881ef100a43d412b8e3f0fce1fb441d8485168d1fb631186708fcf4604105443f853e0a7421f81ef11bd10fe3df913b1f8a04ec320847102c2) (ReplayFast.packedGroup 6 0x340c20985731aa214146a640d98aea00cc11f812900aa036455e8d33078a0f0c1a840d98db21b2c03a866f039606f40af871280eb15d4019823f01b201d48e28103157a34ca081c57500ea471408091ff0db2040c155800717ed040e081846680eb0364019812900aa01d41e283c307e20d466e78d79181a14146cb40758aea00cc11f8abd01b200cc2ba8d33186e2a8409f807481b3036423b81cb037a057c094805509ea071436c84f30ed20024273819f068e209206cc0330aea051403a8547047e00d455e80d922820d441c8874281b3072c0de847702be04a402a84f30db213d43b4800909ce047c3b640338aea04a402a81cb09ea06f436c84f3174a0eec0af8c87028a00cc611881701b21da4004862309ce047c4b4842f0eda31c206cc3bb190e072c0de815f0d9613d436c8aa280672e9401983bb190e15d40a281cb037a057c27a8887190210cc3e887290e0e0d4406c89748777072c0de83bb0202056441e43bb8932190c5d28c23102e279c029866714fe326463883bb087638e224cc6d90932014c0818747184648048804499839613d40de89e702b212624f3c56b0202001c5f149dda3fe3552452c12900aa22941e08cd1207e34aa4edd0d50e9a406429f8ba121ca33442c688a51a4d27061e18bbb17aa14141e28bbe937708ec408473f80861cfa008c4f509e600424b5cdab1b1a307c2828df2902f32049008c228d0f128c3438d4718ba10bc9008dbe8d0f128c2238431186e480469745f1890225a22bac1bd0396205c0808159175a31a40e784f5038a20f467f85f10d0e47fc03a896b19fa040c2ba48878d9613d436c91ff1545205e6348bad039e072c27a81bd038a30cc40b8cff110e125248bc03519b501d6029816700ea1642443cc33240233f401a8643122e199c53f8d0d110e33d248bc03500a604341218ca0902f480467e8c69102e33d42178dd6902f04a402a83c3078a33e46848bef0a0a33ea2f8c1cf03961b2c27a81bd038a1b6433785f08f132f645e1843b17651cfe5d98fe517b11c4e27a87688c9313d427b86490a2a205a35cc129078a015203ac713006a013c11480748be7009c13440d99902115406c43658a720d922f8c76919fd153e7ed87c90be50e5e67a81cb0db20b84670908b072e171a26fc0e10b8d009611d80248997147c87544c588aa3ce2252cd27114a33421ddc5ef0be232044c48c6486cb08ac87e41a59376275a094c4c50252129427a8621092904a62798129034a1b2c0de902b1382073c0e581c509be0eec5538cff06ca345a1ddc4c5039e072c27a81bd038a153c1dd84cb0ed20bdc67f454f8252069427987888a270bd456f44df898a1884252442d80a610b40b344cb8252069448b442d841a144c11b8ba48253131427a84cb087210b426f854f0252152c8d78c4c8a9f131426f854b099610e439f44df899610d421c86d3094a1b2c26186b9098a0b0c61b44cb8da6129436584c30d7213148ff84cb1a5e113c1618c468557014c0b382ab12f9132e26291ff0a96132c8d78c46899b001c60344cb898a47fc241854e898b1b2c36984c30d6a12960d284c5094a137a262c4f3099a276c26284cb13d9276e27984cd13d213444f344a5834a13cc25289db13b9129627984a4955b00fc71e4aa789ea2a7a551c66f0ed12a8633390a4834b06945508aa3154e132c1a3834b156d2a9e55181a509e60d1c5564aa395420694279834706962ac2550c1a509e62a8c1a38aa0954706945518c09068e2a9a604c34b03492a8e0d284c7068e2a8a0d2c4c3037a07140d24ab189a213145584c01839606f4333815a97e7007c0414ac9955219ba4ddc9bb137d236e1958c2490ab236c56482e10d8a2152554c6230c3614ba30ec6fb0c3a179a4a0c6851945212610081fd109124fe27181731789209649f8941128611f4554406980d220925e6cb9703412f2e050859d04cd2f160f581a0944707a4511819e978302fc01643e5966a0f9491d40a7819200d40539208977b15ec467868902fd2ed629786830af9198e2ae81fd0a8e198c7f59229141b166c297455f8aba15fa08cc55f1419007600e81188c33007430c4309803a0c225d7c01d22a109ee00e827a872700741c94709803a1c220d1c01d03451a2600e868880ff007403f43fb803a0fea0bbc01d02ed10ae00e842a94c700745314b97803a44a25cac01d210d1a0600e8680972700749114b91803a489a422c01d10892e1e00e923e970b0074766476f803a1dba30ec01d0c3920b600e882c8e4300743904577803a15da5c0c01d230d05b600e816c9673007459c4b7d803a46225bcc01d22d12dce00e910496e300748334b6b803a44ca418c01d10612d8e00e909e8ec300743b04837803a20da465c01d11952d8600e8fc8903300747e3402d803a00b2297c01d0a5d0a0e141877384e229aa396c8190e5a414a072c0e50be21dca486c90d07950de60e1837885cb08040fe82e493b3076c4ec437d83b60df245dc44311750aae11982aa8c13010c8ad45578a8e155a301c6030c1102566698094861f03e41874b498d0a37ba3bcc5410ef12cae29c925c965304b483d41df83ce077a37bc6f723f5120e8e28482800300046204b25800234a2591c00117792c760008d9e963700046cc4b1580023352585c00118f52be60008c0095d700046d24ac38002))))) (q (q (q (ReplayFast.packedGroup 6 0x1806930848c8bff163420c45f98b1a2fa22fbca5b0b0517c67cf834e8b5b3bd41128f2a8b0b16dc2f345758dae179a2b9c8cd11be0a3c45a454f8042008c00f85791779141610885810ab243b227bc8b507de290227ac5eb118113ce1ae88cf00a9043e07381890072153c393810e815f024c05744d981ba262c07f8b7c88ff2a6c549847f152d131e26a84c7139d13360bc8175005913160188fd2894b07a403d816d00a602c45b981a0894706e487b449986be04bc0294483822a04744f2446783de02d4029445b85620cc442a442d95ae0f2a212c25d02f244347f044138882123a1f8c06700c6014a1f6c635092619ba1e3c3c707da3b442268eb887db10d421b8ec0878f2a0476c435181aa034c09790b500a615dc099835102da02740bf43bb8cfa0cb41e343ab880a0f421cbc35b07b607ec0de8a0c80d3189c03485f70bf217742ef805480d321bc3134007800e01a21c8c0070cc50466003811886e3001c5da436d800e197a1b2c00715e50076003801c86a3001c46a4321800e16b2168c0070e2d0ab6003867a8267001c09942ab800e3af2127c0070bfd08d60039228844f001c8194209800e37fa0fdc007248507460039000839f001c40341cb800e23ba0e2c0070ce906f6003860081ef001c07b4167800e2daa02ec00700b904a60038682821b001c842410b800e20d2077c007119503660038fea8123001c8094059800e03ba02ac0070dc1014e00381d08067258423c895e8027004c0198a5309022942019c4872361004e495892d08f224ba007c00f000a0292008c03b00723a22004c7eb09b1001e048800909ea12540e781cb037a071467f8c8704722af40034009844e04f4321800700661b2c36c80090cde0554008801312ca14f42a08df28027001c62e843b01b1004601982270db21b2c004866f02aa19b409e864309ee13d48fc800706e2072c27980131312109421182e101c6009c2f6852521160ef402a8c5d186630ec0088c27187e07ec168805917ba082401e805280ab13dc27a803323f2001c1b880410c0e35ac6868cf3199a36340fd82d100b2307c156805381261c32009c007025201542798dbf188e150430b804108a61a54155810a8013089c09e8643000e00cc36586d923fe0024029867302ce043429b8155002601044b28cfd046a1612004c6670011089e11391ff012220f46d88007049e10f441e8007039e072c0de81c519fe1e14643424f907a1b2c36c8673044e024401981cf03961b2c0de81c50db2199c67f8c4d008a40ac90182e3129d089e36584f50db205a624b866e81b317bc5ee803d1fc9024636586d908ee0364048845502d247fc337920108ee072c27a81bd049d05a6003838109ea0c8462381690d0e11e423e8a9f044e25b2190c0070702128c0b4424f82b61da20b4c47709ea2a7c59880090be103661278033167a014c0b480d918ea0d94003424f800e00cc27b8bd106422fec6b3824f13210c8600383810d0e10bc4ee424f806613dc5e887a30ea6435463a409181222a9a0c1c05f21d1040e197879681b3001c1c08687085e128c8ff84cc812311dc00484f5165a001c1c0812900aa1a1c21784a323fe311c1d58d13020633f2004c12900aa072c0de86d909e60024273811b02b5001e04886b90dba1b2c2f38091000e1ae412740078122001c35c8d9701b22dd46c840078122001c01986cb09ea1b6424a91a70cd9036604886b900662cf46a88455030611dc04886b9000e36ac36584f50db215ac325866b167d024663880d917ee001c6a3812900aa13dc2a18091080e0f042e58d271a864354805902481232fdc01d80071a8e150c04880c523b61c2a0fad1db0211036669586dd039e1b2c0de84f703e902be86a803b23b501d629085190afd001e03a8bf723fe01d4697803303961b6427b80d91a6602bc61b800717a23484160839705c21dc484587ad098a32aa113c12900aa13cc310921082071b2c0de812900aa0eac1b686d309ea0714081822712be0b043108321130e0cac4ad422789ea121c59d41038d9606f4094805507560db40e584f50db22c244ba82c105d20b8456e40af80ea036469991ff1a5e00cc27a84f70202128c0818bd11a4211540578c0119ea050c4ba40af80ea02bc6a1410380ea34cc27a8a9f00ea014c08681670c862ab463840af80ea036469984a323fe34bc07380af168631c206cc07501222a84003803901b102460498091094903668ff80751a5e039c0198b3d1a422a840b3805919ea014c0fb83770e0a1d245958c7080eb46b4019c07500662ecc0818b9a806701d406c8bc7039606f40af86cb09ea1b645518033008601d42ba8351044e1d9406c8bc723fe2f0c21791770f321e8c3e4873108b61f445d582c1173d0d4603a80331736040c55e8bb2820701d401981291382015206cd0a509ea125c3218075006625549008bc301b2199c53f8bd917661e242f7873e81b3190c03a80330d961b64029866d085a04342418ca100862eca03ac575006608fc55e8075006a04a402a84f301b2351c2a182070ea21c8c0818d2b07822fdc6a18d2713b6024c3a280a885570604273410387d615d4019823f157a036401a80751a8e150c10387510e462fdc45283ca81b3036403a8033025201541e283c30c920fb44b580330aea08fc01a8543040e1d4438d918d122e) (q (ReplayFast.packedGroup 6 0x21b6582848515f90b2e18d82ca834b1e5c0d2832f06522bc23fdc09d04d51f7e84c8817215e0f1a3aec68916c6015239ec2b516c51a4606a80d300a512763ae805486131bfc18440f1865a276206fc9f701be03c4348849d0aba103c39e421f881e07bc1f88467043d1d061728e0d045e3b7a39ec405041a025c0f7900513b91a4607887fc8bd316f48df42e5844a08ec11c8e1881e3037c03e807b03de127417280f1030648d491790c5016a25d424c40f1893a468c0fe80df00fa01ec2f4812f01e21a4486280b508ce02742bb808502da05fc07c919105c11a4620285e9093a037c03d807d15aa43ac31f81fd01622de2078c0df0bd204bc24e91a303fa01f403d81ef01e2431405a84670cf7027440c40f1893a037c0f7807d0bd204bc0ad81fd21d6145428f895f01e22df424c8405131517a624e80df00f61cf41729165044225143488565029e19ec2f442e5893a229c8d180df00fa01ec37f82e50af2060c917840f218a119c0fd859b12e91cf6570923a8d23468c06f807d00f6088410d851f218a25d4233449da2ca42cc6de42e58dfe482a107c3f1043d037e53580df1f85082648b8e1d044a384a06fc4051bd2083c06f82090ff61f7c78990a30416058424e420f880a15d48f9820881bf101437f82091bd2179c2db820f01be0b947058b86841f1bfc2f385a523ce082431b91f2841308248b28a8484131014436869104121bc4107873d0e8242cc24f85e88e830a3c1b18740927338bc11d8ef48e832a3453a885713511cf63488f12841f1a441048a81041d1a4620286912166331a348c6ff244a1a42104c405041117a610590a30cfd08262f48f130de2127c2d682090e82468479e45e9880a1bfc49c832703d61bc454785e9041216b439e81c10166287c06d4209a11608222f4ca6b0bd124e654986f185e60b9c49c420f92862ad453d86f1041a083c8598a7095272a3c54b8c25153a13445484a8f95223fbc54b4a8b95222a5c2428a9a9503318455b4a7d822e047c0164a5b991a408a49eca8505e624f203fc6cf00fd294608e81150059290607b842882eb05d45c0467b88ee19ea4b8c5fd16c5027e24c809f170125168988a8b05ce29f2042c35d010907d601d81f48fbf1f7c54582f312891f7e17a82f9127513264fa891f05d227c2263c9db12ba0bd44b8417b8fbe131c4eb84c91689043602f90eb2342480c290810d093205ec0bb802d02ea1a4a266ca4f149213544ce4085810a133435c44bb82ee12ea512c4270f2905ee0bd81790d25288e15d82c4943f41e40cf49cb89aa272a26ccfcf09b1287651f82ed15b125364a68ad9136e3dac5694a0d925e28e41748a1e93db28dc1748a1c85630ac487a43a7874e0d3a4f4c0411c95229e2de91e685d726944cb82eb13350ff61fe8b2e893b229c24e49cfa406273a313c5150a42189a258c3bd09620f424f3c09f02ee0ef21d8c3b12085171e84e85c693bb119c46141278916049a4edc2f905e62c124e7d16b1089205640a907490332064016805902b51f9e3f385808bc71bfc18491910bc619b44e0c5b7155126465228a4308f22922113c6d9247a089a4c4c35d061a0364164424b9e3a092c708498783de20b48534975813a09a413381750b7a298a132d23304c90826802820d012e07ac5bb82088c0b1814163486d8df621b2244c96109122c5a4b5c74705c1257e3a390f492b705944f1495582c223fc845446988d2015249fc1bb03920562496c09d04d1245e11d822f1dc91b960de82c88d1f1bbc3728b88864b0c94345868e84131574104482d823a20b2403c6d70d9219ba3d9cf030f6610ec78b47e78ab648e22cfc35d00aa0246048880680ff167c03f4317862e12cc3f348ef8276125a111d0bd0cda18dc11148d58df6178a467c24f20fd0ede1db8fdc874f24fc3494007800e0e9a358c245045a386a0c8c62d03211aae35586b0919b06e42418fde91971b3c18882e091932aa433646dd80c60882189c01f0db9065e1899071069e065c1e748a5946a305c52448878c6e21ea437c52906c2015414587470aca088242ac5bd0a520d8437f8b9300a920f61748a24906b11dc81c4825889e0f1a40bc3c708a64262403c68b0a5d1b7600a86dc8ebb1d7431e852e8573206415c448192d22c242408b0c806700cc243847d16251f460f088968d1f1a3c2974077819201da386c70d1c0e050c722464d952a19323d6c4a90e551e2607b907e8d631ac402a478591a60f2a3b8c771089e11447ae47719eb6114c7bf4765889a3ac208cc11907491d1e31f863b0a5d0976294836104ba0c4c40c80528b33166402a474395520b22044c08911911cfe1b0881908cd1cc60dc81c709060562397c09901851ca60f4819e828b05144b7414d829a054c02947278236288a38bc0d120391c4e3c986cf10f51c360a2813f1da51b861108b9716c2014a36ec02114c51b6636786c50cd91586030923b0ac11b4e11a81bd05951b2e0688ba88d73053c0ab80528d0f03c401646839032405a339c6730ea119ee8a9847e839b06ec0e680dc8ceb46148b2858287df0fbc46245758d8e15d2339c0390e5e1c8c5ad42038ea2080a335c33d22fd197e138831304ed0fbe54783ef152d185e2a18ab28a0f197c28386168cc714fc2a18edc8cbf0334324c03b199e181a30bc0cd012641ac303c03b01d1) (ReplayFast.packedGroup 6 0x29ac609842d21b60f2c21f9070894f0d2438944818c6e277223ec47d038e1204014828b057e35ca240c2d909020b2223ec053050221e2216c6f109910e2670a8a9c85bf147c28b842c8047127c009c013234e0e240098047234e01b423e83eb22ea017c043802322da45fc363833d05bd008e009917500be008c00f8047234e2a1c4d68c7d2082208c295910288fb004c02391a7150e480c4d68c9b18fa292a1c4c7ed07190b7e41f89da80272a1c00982df07122234380836f230a1e0430a905f021606e41458a7287130e24543847d00260b7c0b0834107d601b4573890f2302281448f8a0314023efc50386ef09d631e422d88ff0fe627cc4fe83550cfa18ac3ff85cf0ba23ee21c4c01315ce3c4a16fc583230a021a009ca870026212c0b0888d0dae1b2436883890a5229ac487867f04ee09c441189cf240a23fc16f8045057e2894495438982c220d47dd810b0f7d004e54384a7034a004c006858f221645ac043847d07d600cc86d8a630b86093401780450abe25541c885310a32082c16682c902c60c9c1528a2504d2416c83f838914a629544cf8b7f14550e2611c8f1f1d263c0c7908f17071217bc073872d0f3d129e2c78013121e19fc4fb905b129e19fc33886210c1618dc41f804510c204d2240c25704322aa209aca4f145229241dd899c80272a1c09a81a5010e45ac01985c312aa004a0d2c51f0a2e15fa09ac58f08fa021c06a910b22d62a1c29481610ce2188430d8a8f002618d447f8079026a11b40df894f008a129c13b8271066a09344078087034a102426889c48027004c240458f88fa2a1c4d6858307d6243c33f8c5920b609dc13890ab066a09344d2892905ee28d223ec47d0d9229ac84a847d150e163c425ca6f0b06188c403458f88fa29ac0b086d10dae2a1c44680872206262c7e78f9f16ca0f4453d84c31936292c46d858f169911f6543847d010e45fc2d8833d146111f60438a8722d63f3c23e893b04e2212c0b080871f9e2a1c2c18079039a440c18e894f0b8601142358391144a2712425c84b08f924ee609893b2116170a425c161010e3f3c543858300f20734881831d21b6170c022908b0aba0e44235857f144a1204105447d810e05842b88fcf150e440c86d80b507a20f2c3d680dd0e56212c23781eb09c211f45818b4713a6292c5a780132302358249dc58310f210fc0c1821921b625fc2bf4913857e11aa378c6f114f20bb449d41498dee305c4a68149122525ce28b91e491b72c0c5a78b4711b62bba489c97312260f544ac41a581a606942044983892e1e1423a489189aa26fa23ec84b16650b2e2cd9237059609a2019d1e51825004e0198013053a11f44c1898c88fb11f444849d780aa170c55f497b89a613444eb448192f6120414e8012901320248a5431da2d6442c18e49e9807a27a2533c03b007e393a4e2cb3314ce290a0d2c3eb01aa06944e28b0694cf0a7457e4a09853a2a624e2c9bf07aa2b924dac9b51389276e7df8f1318f927664ed82708f5b0f2c3d683d092d310d47d84921852e28241748920863b298c88142b7856e341418e495193b2254456882ed12d1297e74b843d1e0907d604981f4946329b45a989f68cff460433f49a5934a297c533892314612a765b8828a92632e3486d82891c162dc2295d10b16c2480c2958a62898f131c4984a93a2ba2ce24dad1bd051e26d24d9d1bd052626ca144d1a300be468405a8288907f480c41f4a8d843214ba484c4011211243e77a8f590cfe2af22b3cb350ace243a543c0df010d295e72980391cbd13ce37f84f2885714a42154837a3322eba1c9c51707251a2e2948836856f1a2c15b468f8dda1a3a212c1db1f8102e605c842488cf0d842334a37825e420a156c361055903ee07d924494230cb48a249dd9f162de2463ca8713f60a6c46348e785f2239a4b5d00d043238fa289c51315a20bbc5884803900625aa4edc277066a32d41e5442d8a4a10b22d6c5ad205925ae51b88b7052a2842258c4b1079515ce2b9829105362ae2187c2c9061e0b32453c01717e510164b581fd05b9037e20288a701be3f3c2ba82e0931f1bfc2ee854f00a9037e20280de92cb09c4186826a81bf037c37f8201114e17942f3857b0e79037e20288a701be080415988e4880710e44128f9281bf037c201898f02c2036a1d5ce2b04763bc206fc40501bd0c36138830d04ed037e8b28201114e037c7e780db0aea179417191a717a2060c02f855d218a277412a82b516f214bc02285310a8e20d41e583bd0756127c254820b0f2a24ac11c8f031d263c5c4ed89649257295c51b82f712552a0610c85ea908b3e2c4224a7b88ee43ea50fca57230628da50ec6810f270d243c9425b84b609c207cc0f900a527b62668a490f2e28d2453c8a71f85277606f82572189229e06f88a704ed27664f6892a938f03a48939024938715e437f827b1591254617982e712a1229e6f491a701be09c46f4908b2166229a4dbc52916f90cbe4ce8a4f065e28d24ccc6ff0cd925d618d82c492cf271c17789b692bf0d1c5ca8b58925f04540ad431f925e0c7a4a1ca1d12cd20f641e8934922f283448b492f93860cbc1948a32863f269c4cc899a856f0adc18f41ad969625b45988b01035a274248bca61125e294c51c81ad134110265a589d1160210244e8910915d9229e19a8cb520d9))) (q (q (ReplayFast.packedGroup 6 0x57c0f491970e82037c04a80cf0a8e04e456d84fb0972086c2e841398a32037c04a820b07da04e427dc5bd152504e609c850110050fb604a8fb501be087484d90d1049a00a41a4840910da0a6c6c488f4819f428c055c00d02ba29fc006815d01be14a405583090af60fb482b91970e8217ac4e1811b0a4a045483f82e51322161c08081bb0b960254067882b0f2613ec18f88030fc22d443d944fb84b2418a067c2c30a9a09ba055c00d02ba29fc0069197019e02ac36b85dd21da2b6c3ba8e2f1e56013c32d40ab801a05748cb809501562b6c1c8d04b057a09da055c0cf0eea02ac006815d022a1d042f591970376037c7ac8e2f1e563dec1058803009e10ec32d8f6d0bbe233c09887e6819f0b947da40ab801a057404a82c304ed0036294809501560c241c8800c80530b1c7f182cc801b02ac04a861d019e1ac400680950f0214a44e185b70dfe20ac0fd894e801b1bfc29489c30b6e179c1f58781001a0c2430586210a9a036433b84fb196e00a227dc149141a254437484d109f61fd440e86a3064e09ca30ec0ab0a520c2404a861d0723083404b87170bba09ec1c882708e2f15ec29483090dfe48942ba85e720e604dc4b8866e84f71bfc294882b0cde07ec13d87df0439196e7ac8f790e2e3d9a30ec0ab0a5202544e187810726033c71780df1e5608bc2e8d1d11169033e17285d08157025417d84c7012a0bec2b580df135a082c7178f790b02428c2ad8f2b1ebe08bc30e83eb045e293445a8a49146a033c14a80ab0eb1187617d80df0a5218747b380d1117222f444a88b3117e35843748da1113e0d1c7aa86a10d3a196a3ebc5bd22ba1f5a3ffc239048a383a3efc25704a11f5e4ee802716711f062de88368f7b38d41178f2e89732b6c25c8a9e8f2b121423c89048f1f251470f476194122a123afca6b0bcd0ea649e89f68293250c0a483a88ebb15e44e088068e8f166c3494563a476158a27bc4f7149119062ad83e88a9b07fc2a641c98dfe19020ddc1bb0392057a1f6c5290dfe0574098902f0c6a1f041f681bb0bf61d748d24095812a27da3a0c1b920891cb63de88bc812b02543fe4641a16a18dc160866e812b190439682e50aba415c04a821f09f2183a396ca8b04351c4e91782e48de3213c50088531326281c4f986ef8b6a1092320ca8f13ee086e49c821b048a24e2319c6111eb102fe1f380bf21d10b963a082e5194918ae8308e6a8c2b072c29745ef8e8e0b8a2b1cb670742222c2b182e288df17bc494424b9c5e3cac7bb8e6d1eb208dc3eb42419e7a092c120846e85ef225445e82f7116517be50d82f1149909462ae82508ba324a45248487148516668d783ca8a9b153455445978a92157a2b8c13720e515362cb859b01b10c6618c817e8a03420440f446f847e390a1f8c3f121d111b67fd8fc508da11bc2b28cac843708e470841398972086c59a821d027248e227ac549241d122628084888657293c51a832b1451132e88e9114851b147c844828c89931e3c87844c189823c22218c4311ce9130678184311e0112de07a87608967062c385417782ee1302257c6a9039511f606f89cd18250a3e1af80f522ad03e6493847d12920a3c4b140f581ea03e2201c4f510090f1e3ef83c708a2100a23ec29d128d10fe36d86cd0cd90f564fb8a9b0ade2a621dec59b04e1086610c856887130a245c6433b84e209dc19d8cb486672f2c1998cb4863b16542cc431794d6436c60942cb8a3e211a141c96b0ebd06b629c911e832f289c14b8a0a8317010c533416383720fa20a4c2f305ce255a06ac18b226d00ce4da89b3053a46f2011d07f0f29004e0118013010e461424f4023950e008c01991a7008e46b46b9831c8067021c009916b02c22a1c0a481a50046198401981630b863e7c535905b0cce02d45378519032e035488581ad1e2a423a0d6cb67092d065e7e7898307a1058e543916b0292069401983610046004c33086690cce021c02f908b24061574141907903f615fc86d82cd02c60b24165834905b241340cb83170d21065e043816122d60ef20a4d10b22d647a4043802300262a1c2a68197087e0354069847d20b609dc13890ab064e0cd412681490f7e0f541d48a0d035a0e242e141ad944246f449081ac87ab0fac4f641ad87aa289a0a4ca870026008c043916b2216065c23e8277066a0c9c855827120b610fc23b91a300be422490290790a4218cc847860b0cca0db433b814912a212bc0ec849708c606b448b90c3075320f44a141ad8472091c52f83a882932a1c0098023010e45ac885819708fa09dc19a90ab04e20934193905b087e034c06a83eb08ee01b40d68149138911f65358c1314c60d8486d85c3008a422428f826902c60db491b8974887f008c2a6816123d2021c0098a871f9e10fc82d827121560f441e5859d1726260a21fc4c919622a620cbc0230a9a47a40438a8706be221c31b883f008a10fc06a819704ee09c443084cb037e11f48814197810e2a1c01191e90c6e20fc21f804506be004c5358c1321b6170c10c88ef1c161a4429781970b360db4166443f9f9e10fc25984cb04e112ce7e78c1316d224c2257c0550d22413c25b84b2877b07341e883cb0ae2015425783bc862f12dc18b83ce8b9f248c51344cb90f2382c2c784cb2069163e12b8a8c896712cc1e7452ba12241c432044c99f9e) (ReplayFast.packedGroup 6 0xe2412a8b8101ee11d436386cf0dae042c2e14747a0520f3c13880851969197e8d6865f071a09c428b851904d61a46013908e86770cec1e74565933a27542b789d2881b159488040b381be02cc27c8bb687cb07f41f240b381be02cc2c1840d029e125404f82eb07aa11f48238a910f7e19563d98a05132628044f88a0703b618b432a43e58f7e214204fc07d03de07f404f80b516fa0f248d090650ee1027e8d181fd00f615dc04f82211f8a14842b285e108e9027e8d181fd03de40340ac80f5013e0f922f0c1ef0aee2902206c0b301be17842c1867508fa07f48d1840d2115178605980d3029e01f403d85e109f211f40fe91a3010a05e4206c351062f037c18b41e793ea27ec50089fd13e627fc0f3840c8bc302cc2f0835b234611f22f0c4010166037c1ea8495029e17843df82eb08fa28144fd8993140227c4823862d13f2281a2f0c69101a607f491d81750aee05e40acc5e1201902ce0f780b309f21d1a059c0df0b0630a40f780d7016602c43fe815910ba20b23ebc1ef01ae02cc0588c29130d1ece3d984d309a226c23e7c7cf1fed1f4614e8b328f672adc26b89ae8f4f409c53747958cce160a3baca0713f628044c989fd0f1627fa175cb6704221252156c2eb08e90a3e03e807b06be07bc40c81fd059e07bc09e828f0f7e21245c0425d83de126412e82ac8ee30b741708565118517362e68a488ecb037c518475981be440a144c17505110c6607a809d063102be7428f231f7a02bc7d1474781be403a34bc09d04e10a2623e8179a342422414484670a3e24b20bac17902e9197e1ae865f0d2117368888b4683cb173434b41df83be0792397c1df0e5e07744714739940e1354500472f83be07944b04727935e2adc1968a8283cb07943e84287a1361b74143471794ee26a453480f114e11bc66358aa48db72af475243ab8ffe0eaa34cc42f1d211a3e140872e890706e40e3848302b51a1e4a991b68b8b23f436d42198b8a0862296c5291539148e34c84c30d1d0c262918308872714a41c9420184021a1a086c1fd02190ae629682b88dc307f437043978e020e5a1a8c351042101fe36b807e8dbf070c4c74227887e089a04fc1ef013d1b6e31b88c880d3151c03446b195c645f234cc381102d1a3e1c088248d170dac44d83688c77111c78d41378a4218ec09b461d93ca2dc47f042eb8d8e0baa2f9ce371c4e10ec71645d180be23422d3c5a7007200fc72e45a79d1e00ec7284199920e21720c9c19903260172280c01919c90f9e05d83e6876f00b405d83b680cb4244032923b0a2a32f227ec23b15790ade0328b34849f093c15b4231846220ea255c5db11e512765658b8880cb424491d868b00ca0a1223dc9e51fc111a645a8a4b07e62922201c5b310010eb634786e90de62e2a05dc0bb17810e4678b843b1e410d4e0cd819500a50ade84984ab08d2093c840429586a622b415b844d05290ade45689691f3103f686c80fd056d0d4e34c88bb1f3610bc7d94121802a0482175c6cf0dae1b6c24e4295886e3e3213dc47b0b4d081619882048493166c18d85f305a100a613d80290779075e06f85cb133e219445b886314a629640eb8a2a805309ec1758529143a00a4280827b0052092417282eb04e2465c30e83eb0cc2037c29485dd09e6100c23b8cb506a624fc08083cf0986284c06f917309fa1fd41d687390ba242c414a43538cc214a4279827104ee199c190859b06a62afc3fd83910591196e5248a29149e248c4ce461d8dfe16944ec42eb85ca27da173c2e705d5144e2898a1e85cf259c17a82e71371181627383c68beb032490f44af9c4a032473443918132053217bc4af071509ee17b802908060bdc12484770052465c13d83910c0a0d242fa460584ee0bda2fac2e503210eb642c83ac852b265414a889e8ba32bd445843ad8b960eb2280c7310bd5100e1a38726832328d45268a1b149e26740c88a4284f700a4251827a85ef00a48cb80df05ee045408e87c111810bde014919701be128c20140ab81560bda014c0290a020ef629485e28233125c08c847485db41fc2fa424b84960bcc1768acc84972564173894a82d30c6c3a340298a0200a45b386ff049618dc0b4424b8cce0922014c02906c20d6c12543538dfe14a40de83bd170d00a62e8894f0ba218141f5835300520c9c17288a48053140430282490cc214a42ee832109e6199c01446058a02037c91281c90ba314043c086df06620d0491083530b960b9437840298c0a00a22b9ce3b019239da280c49f049112e63b88ea50eca3ada23dd01b07090d4e23b824986a6465c0ae8249001a46448fb85e507d6037c04a81c9218e1bec23d8adb023a1f5a1a9c249001a46448fb85e507d60d4c86387030df6131c23dc0951e7a2294193911306550d4e06f809505f60722124c47b001a46448fb85e504922a7c1a9915288f700348c891f70ffa3eea124c2490e8209ee2f591970497037c0e44249801a46448fb8095049209ec17181b722c6131a124c00d232247dc2e582491f76092a13dc2fb104507262b985d0837714fc3d3870a819f08d423240ab81560bcc47340ab912e0bd444e400d812a00340ae8741037602ac2ae80cf03921c5c10e85dd2136153413d43ed8a92428a067c00d02ba29fc067413991f21e54480847b1215033e006815d022a0474055855d081e)) (q (ReplayFast.packedGroup 6 0x4a099c053093d04ae04380948227007c00b80838026014c041410d8ab60852085c5df0bba093a07fc435239501a6333806881ef13940d340f58032008404140c380b6030a06ec29b11d9034e1ce8472817316fc07a8e788167266c2e78a3e80e701cc83e91d6813f132437a40978bae0a8a03ec49d163101ee0de816900a9014e029811b00f6070c0298b6d00f6025c106835b00a60d1c23e407b813e07bc06f80b311d203dc03d807d01ba014c0f781c701622dcc0ad407d80a6037c04f88e901ee05b403e8583034a01d40f7814f02aa1ae42498661094a119c3f2878d16fa1e9c27c83210d56180c07f8311068e0e9a059c09f00a6037c47480f701a605b40e886b90e5202cc05c40f781be027c47487d6813f11d403e8053013e052c089810b0332129204fc1ef013e037c23a807b00a601f42158347067e401c06e409f80a6046c23a80d300fa01ec02981ef085604348af8347067e0d2c1f2816d0d723f5404f80f7239211d406981ef1faa1ae41f5807d00f6037c23e8317043e189c82f85270ec2079a07bc1ef00a601ec03e842b068e03da086c053071a0f1428e88890949042e4db835281670d1c0294085810a0e44260409f825624ba029c09d03de014c824409d82161d9202cc53f21c233da029c05301be0d841ad910280a7014c0f780df165202cc03e80d300b223a433a8819013e027205cc67503de2ca403e80df11d2206404ec47d062e157404e821e813f02cc06f80590172151c04f40b98166037c02c858301a607bc0298b2900fa23a440c802700ea201c59c81830422423c09981d0813f01d4069855f0a5a17da02cc0b302c202cc069805303de016405c81311faa23fc8a986c722da027a05cc0590166034c03e8053165207bc05c876d078a0efc28c851d0a961e2440c86710976043428a82210f7e3ed41058775208e1e3a05cc0590166034c02981ef01720a3c086c499013a23ac18b40b98166034c05c81d102960164294817502f21efc4fb40b98166034c02c807d00a62ca40f7815b037e04ac07b80b9111a417c1b787ed0c42186c0868529058a206425b82bb23420c8c2b482610a5d043602981ef02b606fc03e80df069e097460940b980a602cc02c81ef02b604ac07b81bf00fa073408681770a521cfc05c9218839b037c82385b123421efc1ea865513f505de02980b300b2034c0f7815b01ee06fc03e8b29021a0974294873f115e0d3c2f886250d5e1aa4437410d81be304a07bc2c9144a2a4202cc0b301a6014c02c813122a61af431c85290bc1016605980d300fa014c59481ef01ee052c0e88059039a0af4086807d03de0a3c8b782dd013a1b5c31f847b21d5043602980b301a604340bb41cd8a5219ec136410d80fa2ca40f78529021905de05980d301ee07448d087bf10ba04ce05980d300fa014c59481ef0d2e206207bc0b300fa014c0f7815b225a04ac07b876d0a32152c84740f780a607bc0ad812b225a02cc069807d165203dc099888d167246843df856910ba206412d8aa8826709dc02980b301ee07bc896815b066a0d243138cad0f7e182c7da813481ef07bc0ad812b037e44b4335807d1652037c84782c90572289407b8808821b206407bc255071103d640984308167014c8d5409f8a520a22042c63b0981014e02981ef20920734059808501be160c02980db1f9e125404f87be810b014c7e781ef13161f9404280b389f21d62042c85d0166014c06d81ef01ba02c404280530166239406d81ef01ba05540b080b100fa01ec24a80f50842136488086cf02ee0ee44b240f593020f2c3958a3c810b25cc1c6405388ea05540a7807d00f603dc27c849307d602cc23b80df00a60d841af86cd06ba1b5432f83df010a01d433380f5012e0d841168809185e114c68540f5821a250407a410d94860c7c09a90150066065c22684530dee256a07aca430846148c3c984e6810b2c3c21f860b06ba0d840698477010a04d427083610e8d021606984a70e8d014e23a80f70802034c0a7807d00f602cc0f780df00a60214294857701ea469c0d289e7079e139c086835104e10436917886881eb07bc07b849308ea034c0a780b3010a14a42bb807d00a610048fc815501ea0434099821915261b242e085c4821b10041c4872b0ee103d6332831904e1021606f80f511d203d406f81a508ea053c06981ef00a601f403d80b3010a1fec13840f581ea241c23a80d302aa053c03e80f709f2124c0f780df0aee0aac086847501ea46843df40f588ea034c0f780f7016603d42b085290ede04cc48d8b808edf11d403e807b01a602cc07b866702aa07bc1c4922f04aa170c3b782c88ac307bc07b849308ea034c06f80f500ea1e2433381a5234e053c029815500fa01ec0598a43078e14a404285770ff628f427340f590ba11d407b8493080247e4069856101ea0e247f082191ae6170455440f58ac211d4069814f0aee10040aa80f7016607bc12a872b170203d43328771894e0f3a332d1ad059115860f780f7092611d4069814f0aee0aac03e807b010a055427c80b301be1584086c2110c6e43ac28a851f071a21ec08684e70cca0f1c40445618cbe1584253c4a709cd158623b8a43078e182c909813488eb14a43eb4197832e28ba07bc0b30802125407b810b81be19ac88140f7826207bc1b091c7016a14a42bb856102b2) (ReplayFast.packedGroup 6 0x40a0a3c939205903962de836f03fe1dea044c48b084a1fdc41385b30ff21fcc26a84eb0dda0bc416a862d024a022432c919f1f960c7c0a385530ada19e4072405980b20a7c16b433b890617aa199c52513861d5a05fc5bb226e02fa191c44d001d02961f580a4863f0d64201425984a609642e44319a35e14648dd431786c20d6c0e4430d8aba15c209bc1fd16c616f409b85e88603117c8e4407780ee1c6426242ff8312391a17bc46d0acd039e07387ce85c30f441e783ff0e55037657e80dd14850b1690d87c1100501ce02880728573183c4fb42af8a42327c11042a3871a14545d342918a7a4092124c6c504910a3e023911681a718f40694175870205d20efc1df0e5d018e031868e8233478408c4289862a2622141c6af05ed07fe0ff839684ff14a430e42498da2092213ec28316cd09ae0ff858e84cf186451d41c98eb20722078c1650dce0d6407888430bb209f44914237a0624422119c33515c907768188922837f10942da8ae4828b48dc16340e18fda1db2045c1e9179901664798ac50522292a027c04f006e14f44be82370aa61e643e18ba910660f8c3aa85d303ba1cd44f0400f80b2003c74c40599d3208ec11e82b8801f0b8474c800f077e3b141e28ed91dba395c0df866300b1003e045828f1c123b240078edd0bb20382007cec901160a3c70482331cae032c1358c5b0a9219a40a28ec3102a0f642ad8eb7001e3a643318cc31d421b9456b42339d923b140458549028a3b0c40a83d31d6e003c74c85071cad051675b8267001f022c1478e090a92003c119814484cf022c14782671c1109ae045800f0b05099e0288edd1cae032c87c87070e9633dc74c41bf81160a3c7048549001e08a40a2c55f1d39022e72b8edd1db63a6411e8edb01163b242ea8e990a7233dc426841881170b1474c8edd011633dc3a48fdb1db614e413f408b811638240a7814480b3024c67b80590bf105160458e091d323b6c11585d11d3901662c681bf099e0162070ced500da003c75b815d0289022e72b8edb01163b72052c0db0955022e2eb8533019200c4036800f138e3b141df807d81b623ca012c53d14b5003e1448e091cae03240188edd0b963a6411d866324121d243a8874d01c21c8c3b382a304f20094661800f014a143c2c38ea1011609ac1338301061a0abc03e42e1957a3b02162c3bf1d890a26162828f1db63a6429c82e11cae3b0408487491fb60bfc1448edc85ff0a3c2f242e1858a2af474c42c5851e369a15cce09051e3b6a155c32101290a561898082851f0a3c8d38ec0851f3a643bb8eb685130efc762827f8b1a024c0df805907660f142678ed884f7071c17086dc84c33ccc320857c84471bfc111424f8dfe19ba109cb07149e0a6c47b40af8bae02ba0bcc1791125059e29481671709083608d81e922bd06b62cd8c9d01de1a2403d8404834b43543a887230e923f6c01d858d01260ecc87280a909421d120c9c1b9038e06920c6c1b9038e056a0aac0511375025e2c190a3005100d62a18035047e081a03ec07d1dda00ec733407d812e3ca40aa8f510aa63bb4115807d1e92041e0d6810682ab025c794827b1c46013c776822900fa3d240aa8f430a8a1b2a0aaca7f05910436068881080fb01f47a940ff808a055482a407d9dda025c794820d1e8618243a690190ea21e8439187490eaa3f6411290ff008604347a8824f0782399c7a7850901fe11042278f371e963d3475181ff0142064c2d480590b96142c130818d09a63d0413f80a50016084c13c833317960cec03e427f812e3ca4776822501920a647118ce31ac63d12130c6090ea21c8c0218545044a000c88c829900160f720c9ccef0d42135c7a080030192388c02281550e12064c82a424f841a3d0c0868f511dda025c79486090e9a40642a28f47204a1d4439187491fb61d541128e670512029c8ee82991c460f4c6718bd11e89083604b8f291dda08941df83c51cce3d4c7a38f4f040733dc29f858d012606fc3a480591fb64582086c0971e523bb4112810d1e860efc7a98e671e8e175c2ff410d812e3ca477682251579025e0868f51012e175c7a940979ea6080c04b8f470b1a3bb40868f51047a10647334097812e0efc7a480cd1ccd080e776810d1ea208f429c841b1e85025e0868f511ea608347768cf119da3cfc73385d7047a14e401d81091986093c20c87510e9a194432385890b161c8c3b386c3014a025c3b1808d04fd04367768e67007609ec711823b0406399c13d8e2301923bb411d871b021a0a3c7a2410d8f8a1c8c733827b1c46032491d83d3021a3d247a985d907f104360868f431cce09ec71180c91dda0efc130410d84f6388c27e8eec80d701ac086428f80a243e2144ce6704c23bb213dc289234e09ec7a142899dda08e479f427b957a3bb20d9c05f0105023e3e981b3011e1172136c7230eb509863038f4684bb053c0aa808684b714f413d424f99ee10643a5850b1fe508b65368291118908662a386670432119210fc52912bd086635686a7046a185210ac0df214607be043802883a326b457441cd8fd20e1a0e1c6d90d6906fe01d82ff164102e600987fc805702e401541a5808a056a0ccd07f052905e60bc84490d3105e678084331d15051e24581e110ce051a0bbcf5b0c223bda0bac18b13d105b606f8b4682d309c4547414f80a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0a114c229164a020456187b907862c6a040c4f101022c2a114c03d24cd001e00387c6840f08a428d406ba1aa31ba02bc4f10101001e003800f09e20c5c02b806b074e0e4469a406b80ae001c007806b078a081c1e08d24840f13c46378081a3ba47bc3dd406b8a76111c1e0924880af003c003853b07aa015c035808109e20f042868d248103015c035800f000e14ec278803d24ce114c10383c101020e5a103c4f107820eba05dc4f109de1552040c05700d60d9c05d849708be118c10380ff008a066c0ca835b00ba0202103c0070782003c29d84f10a1a2ee46a5820718ed02ee1b3852901e613b4275811d017605342568b4086cf13c427684eb06ce2d7a035c05707aa0c5c00780070a7634d4035803d24ce36cc1ee8bc901fe1aec275905b156d0f7601e8c85070a35ec3cc83df0f4a08ac6ad405787aa015c1ecc79b079d06961da8b4080af003c00383d5078213ac54b869d0a76015c19e8d0f190a344202bc4f1034a0f741ec805687bb184463b43d9807a13c4275921f05422c020d2cd25034a31ba1eac317000e0f142788391991243543a48fdb23ba0f5218bc00f000e14ec278869b089a10dc2288391062e34b41df83af8a1a35c21c8c443089a1a6c29d84f11a620efc2868d76862f001c007869b098614ec278831707220ebc1df8396875f13c41df91af0a3246ec2868d4a8723347c1ef83ce862f1a6c29d8391186a31bc34d803b07362ec490485ab062d0e6e27684eb01fe060426e82298452435218bc4f109de014411d839b0a160c5a1c8c3bf09e20e441cbc50d18790e462788a7f0722143463b439189e214346c0825d1772054e3098590800f003c27884ed000e35040a98c93078a37742288c57077e29fc6c38de70126102c1d742fd89de13ac3258601054d054e0038d41077e361c17e85491bce324c08481530e910bf604980071a8213c427683af0f6e1fac8d78c57072e0f146ee41539fb601ba003c03d000e3734007844709de13ac48e879f0fb612343278d06800f003c2a083d91aca0f746dd845f07be361c17e8391089a315c8408ddd23fa148424b84ad02a6001a1efc45f07ae026a1eec00f0a8210ec17e84151b0e1f341e0879f0ef237721ecc03d001e150427884ed09de13ac642844b1b0e36ec1ec8ddd0ef211343cc879f0f4a1fac115839509b62f4c0268189029e37ac62b43d989da13ac2548b4087ab0efc6bd43c78486410a1d6d1cb17c10e9e2239250872f13b427592568723114c17e438989da13ac3bc844d23a90bf603787b11555090e38782a684531d4c3f7406b889a114c627400f801e37c202bd1dd1f9a0a42007cc97001e015c6a2806b1ad2107c115406b983a015c6a2800f0a7e297455e8c850452090c6c58ccb00d637b2115c4f109de492a02bcc1d001e29741df80a71b15003e5eb814f17ae307452e84f1045637b48d38d45001e0f046c591dd00ae1eea007d1a71a8a307427784eb1bc2004c09e800f1ba611049069122801f097417e800e8457307452e83891a8a0f141df8de11b16080c11585d119950e266ce925a86f30e143d8925e840f010c27884ef0476014410385ab07290dc62718159092d0436028810c82ab14fc0aa436d9c4e2af4706436584ba025a096c529002a007c09683530d05067e1a3819e86c309e41ae435f80ea18c4127406180c20f9a1aeca4306ba037c3e8435d95fa16c456043178a7e462a17fce0705fe37f20d6c31703590d6e18b8d6e82cf0c5c0b34219862e0862085c317021501a618b806880f70c5c03d420f862e083a1a9c31706a50a0e18b8282819f0c5c0674119862e0462124c31704910d6618b86d286a30c5c1f8434f862e233a1a1c3170a990c7618b831c86470c5c4eb4007862e001a0a6c31702990c8618b86b8863f0c5c37042f1862e0dc2176c31706d90b5e18b836485ab0c5c19042d1862e0b4211ac3170469088e18b8fd4839f0c5c0e741cb862e072a0dec3170379079e18b882880bb0c5c02e40d9862e036202ac31700a90796022920283ab0c5c37d86850395060e3ab8464826b04d40c1887307a904d609a8469116a060c5268a4b149e17341d684eb0aca13344ef87f30fea20740ea8a2906aa19f419686a50d4619140f241d593ee443c55d4135830629345258a4f0b9a0eb427580531f7624a40f38565084a1fdc3f98733104e16c450785b3026a0cc422d8a1b08de0b543168fcb105e075209aca4f145204d4322919e83cf060c4fb834322fd060e5268a4f0b9a28d411880531f76131c6b0856503062edc45081c8830728d45278a290efa290a094c44f064503be0e39096815b13e418b81290c6e03bc37f80ad193e04bc10880530a520b34310862316c607ec0c191f702ba270c80b85d1063a1a347714183815a03bc09482cd0cce1bfc2948c9f0c460fea094c3170c6e03bc37f90b50566327c10885290582047408d866d0cde42f4418857b170e29fc0a68b6302520c741bc86891dc503be0298804815b014c402831714d642d415f86370562084429486ff133215ec85e80ef069e28dc1088053023607a4410913b216a109c15986370562327c056852b0ba2231c1f782ed078e132c11c84e303cd02b602f8183044602b2155c31705550246367809083ab075454442378fe61e0c11b41f99246183431481f8803b04bc00e410389aa) (ReplayFast.packedGroup 6 0x1461e8c570a7a321201ac00107020f62003cd53000e00041c084ed09d606941e7400789d613c42768b5d0086013401b83c1034e026c000800716aa013c02b8c4f086a11046228c4b08420c0461c834b006a01a4629405789d613c45aa84ed16ba010c0d3809b006e0004003844f089210f46d98dc308420c041a58d5b00d200d46ec404f8086000462b844f1bb9013627684eb09e22d740008381009d010e00382c307ee001c02183f70f3600041c083cf009e13ac02689d0809f138c1e7404d87ee13842618101000e182c36081af03561afc275804d031e1cdc39d878310721a8c57d830b049a09c455b404d87ee138c27584e106722b9c3934043858205f201bc0010c222c2a01ac005000200f41e3400f8a8e177c06c800983961602000c4ef09d62cec0048035186a00140078001008634d2000c00f09d6001c01a8009186a00144e881871a1e1acc5a584f1164e00041e08d2507fe01bc6a08b470f76168463787530965003e6a98035000213c4275800f006a347c0048889000a001c27884ed09d62d04593888106fe05cc1bd835b034223c40dc81ed16020a6c01b85471a8234ec6378ba319ed00de0d187210a3e034c1f482ad093e12d417640358002002400384f109da13bc275854b006a00dc26183bf16822c9c59d888106fe05cc0d1872103420e740b14037801200041e28035030200146278039077e35ec0378fed163d00d600284f1077e0f1401a8031006e01040c48ddd0bea35ea01bc3c5077e13c46278c57187a01043e384d7184214fc2864035800e00d48d68b9c806b0f1400391ad00862f22000c009000a2c940008035006e2c6c021c189008313ac4e8403787862b0c0408aea806b354c0c08005000200e40d388e1066e2c2c0028aeb079a43548388751239a2c52004c007001247145924009800a001c8e2924d18de001c00491c507ae349402b8d40801f0f3c1eb8b268013001c00491c51a3d002600480350f5e1d4c0078d40806b13c4277822b072a2ec402680450105003e0358009a38a001a002c007001e2f6c00291c517e900163e380090882303c2178c05000a2fe40078bdb000e010c3dd875315f22fb45f08185182a151c2ad810b0afd0016004800f17b6001c00287a90f6a00d4220842f181e01046024035800a1e943cc83ac800b00140078bdb017608ac5f381e5173100160048005181e110409e84ef09d6104c3ed879f0759001600484ed09de00d460a8537006e1f543ed8fdb0f921e7c0218c05085e0e1c00284168087003c5ed8007008317ec1548040806f00d460a813d001213bc27584910ca62fb201ac03517f2003c5ed8043008a00da021c55b15f2001c2a3800908ee0e040078bdb0b0215fc085802906860bda01bc03517f2014c90b4035827a003c5ed84f109de00d45cc8045006e1f543d28395009a020a01bc00f17b604f401a8b9917da05440228009071e001c294847709de13ac2478491085e194c6028c15199217ec07980fb0a8e454c11182a902ce026403f4035806e08ac3d7871d1a062f8411f8bec8013302c0078bdb001209745cc40099816001c0078af9001201a460a8c1b0c1625f4027879917ce1e947ed822b24be2fe41818bfc80131a540758be109da13ac02191cb006a1e7c0048c0e81d7306c003838101d603fc2a3862481d72be400384ed09de17b42fd85fd180a2fac21a80eb181e10741e087cb04522ff207fc381001e2f6c00380ff182a199c1b240ff89da13ac07f8c05086a303c2708b4081ff1a5460d853d001e2f6c00384ed09d646948dd84e117f2303c15387ab0f4a1fac3cc84dd1036060407f8b9880832ff492f8c1a801f040457c8007001e303c0e68153182a151c03486670d2a306c0208bf5235a0efc5f08bfd093e14fc2d180530b96101c2518260808313b4275844f008214f48ec4153801e303c1038bf904862fd4227815284872be400384f1235a2e641df91df18362ff43d482298f6a497a103c1cd001e303c00387c70872113c6028bf50bf6117c80f9106839b302c0078c0f088a1f1a007caf9001e0f145fa400f801e2be4003843d008211246028c0b0bf6073460a854700d2199c35386ad092a072c294846105e1073657c85370782306c1bc8bfc82a7090c557400f801e2fd4020803595f20f045fe82071835003e1e28af8800f001c0a98035001e0f14607400f800e07345ed8c1b006a054c0078451179e0efc5fe41cd800e07346028c1b006a054c00783c50f72303a0e6c1cd006a001c60d8153001e0f141df8c0f179e2ff20e6c035000e306c0a9800f09da13ac5f081cd17320f141df8c0f17fa110c34d925f18161edc07f87eb030213720e6c007006a054c53f8c1518360efc5fe925f13921eea01ac00717ea003c01a8007181e11340e6804317c107360078541000e306c60781cd0a35081e66e925e806b054c003800f0782306c5fa8bfd0b1a497c3dd8fdb0ea61e644068fff17b60eb4003800f0876111c6028c0b17c2001c60d800f1fae2fc40ce8bed01fe00d45cc415395f2001e007800715d60c5c58d8b0b02a6000422881890ce61f8a0a9c20713d61a6c1c48b25045229940a983191429081e221820682a708a4532869b07122c940a989eb08860bf453f8b1c82a713c453f839b163a054c5914317800e2bac58583170c222c9218bc3c300ae)) (q (ReplayFast.packedGroup 6 0x15e42de80df0a520a1c1a1882b10aa095c05b812b21160a540c9828a800713e4009400180060004755800b078a3a92005ceb51c9a1dac74440039d12000c759823d0db63a240018eb3047a393475880011d563ad4101800a80073ad40018e011d1239340008eab014e013c005c3bf1d51000e7448eb1029e021c02691a704ee3a9400182251d36422c2ae800b1d5e01bc22080dc80170e2c25c8dd68007000475590ff01361104757828300d1000672680011d4a0fac00880031c0200048d38ea480073a2411d81171d69000675a85d91c9a00047008381009e3a22000c0711d6600f41c083eb185a3ad429e80cd004a3a7c597825b07fa0ec489c87990f461e7428585110b12162c1e9800b011a1e94392901917a21eb400185a91d4e3ab40ed86e906ae115c021845908aa0002038ceb5236a1e8c3a990d51d1100460388e01008e00440d987be80233acc75a8eab1c9a176c7448011020e142c20c40719d663aac2ed806d01a2179403e404f89fa3a92026c0e5009e01c4500808901ca013c0388701026e172c535804d13e246141b783db0dfa07ec53988ab037207b4152832706223f841f989ab13e609345bf404d81ca013c03884f9123e0494072804f00e20d0437e897906aa03940278071140e13e448f81e1026e1bcc044922106de26ac0f9842502ca1ce419688ab0fe60e7c063804c8113039402784f9151d013e4fb813718be04dc072805303e6004c1b48095208e11dc0758937009e0a4c53a856f05f229dc4358a71064e0cfc19889ab14d21c5c0b2837d09aa0eec2ec853b03f2049a027c053026e03ac49b8013012a11dc07281f320561b1c1b48327208e214c5028a0113de281c0f0833f066226ac4f9808902ca1ce44d1867d13e203c43f981b1009d04de4fb8a9901ca465c0098071093e0252075c5b101cb0ae406f8bb6816f1bfc2bd857905560a1c048859b01d501c627c80130ffa03943808fe9016e01c43c08a7280e304dc072814507fe01c20a2d14f0aba4244380902b037206dc1b580d50aa207fc0fd88cb209a0d148a6407181ca453c2ae813721220d0c380836b202202dc27c80130b2e1e040388095055648dc18a801f0a5646e41c18e030de104de3c08a6a8253197418e8004816f039427c8013016e07cc5f240e58e0204a4072878107e9039609480e50f02037c11640e58e0240ac0dc836b025215ec18484f9002603942de909b24661e040aa412989f2004c380916d023e466c1d5411fa2da101a08bc0cb0a7e2c844088751001609b207bc277012903ce82d80f3077a00de82d803701e736e462c4037802604a4014855d01be14a401b812b0cc2047c2bd8013025200a429480f316c60ad409b40f381be00dc6dc88c101be14a40098129005215742bd86ff03f61a2401b812b0cc203cc01a80f7037a01ec159804b04fd03de06f8037025603cc00981290052157407b846a806f045c0798013025200a42ae8035028a058c0a98217211a0954025803682a718dc0a9830c82c7004c09480290b7a16ec2db8e410bba007c48641178af6004c09480290a5200d40db8117028a11ac39e81538c6e15ec37f855d0a5207ec344807b211905162bd86ff01e6004c09480290aba14a410e85e904a2095c1a383590a5d045e00981290052157406f85290256198408b811f843a17a41289233055613cc8ac411781be04ac0db8013025200a42358497056a15ec37f855d0a522d8c5c381fb0d12166c15b815881e703cc6dc905b18b103ce00981290052157437f8117023e20c4079821d0bd209449198343028a28641a382d1058d05161558249028903ce08f8013025200a42ae81170dfe15ec06f85290c6e416c09581530b7a03cc23d805504be06b413e849682a7037c82d86ff20222302094c549235e416c0a981290dfe1d7a0a9c12902a60f14444887911c2488421641538252054c53f83c511c248841d44155a46e0aaa0a9c1290af21bfc0a985a50439054e09486370dfe152429492250bce1cf41864129802604a40a9905b0129054e2a490a316ce126a094d1791045048e06f854903dd042e3438a0c81ff1a0416a40fb836a2102059c505002501be0f8912c80af10040a780df0f4e2e3c2d8806f029e30a407d80df0b0621e43d380b5050a09347cf83eb14d6096413b832700a6076436485af0dae037c172866f08ee03fc37b85030fe61e0c0598c17029204144918057060e0b4c4cb4105924a0ba450b40ff83b226845068a6114721bac51640fb8802037c5bd877280df037c36886c900dd03de4448c9d06e103ce10b848081d7099413440d39f0e3c4456390fe81930d1c27340bb87a2179c37d8784813704a487f40998132397c7088f031e3e3c2c0648c0281332af471d8f970ae605547c2408f91f646b406f86670a8e09741c58757042a03d40c185b90ab2141414181c514450206333855709d2098c10c407f9dea3dd47bc8e6d04063d8a037c547039615fa035c52916e100d61a580350026195c1a6916701290006000808e80af00048cf404f8002048a026c0010e29010e000880080831abc3548054806f0a0418f4035823603da003c0071696274426b8b30800f25ec4e58b36800b151c11a852e8003001c02084eb166200d401b83c109e213ac593800108020ffc08288f1168e25b454b82a10fb22c02000c0430002) (ReplayFast.packedGroup 6 0x20c0a8805d0056017c108805b04ba485c0a58079234e1bfc294811b13860ccc2a7859d0b2a0ee414680d902fe081401f8335009900fe07a86b704ea139c0cc87908057053c04380450106017c02d825d242e052c03c815100ba03d48d3857b0a520f2c1e785dd025a153c36f800f0c622e4c84085870006172c02282c5005602140dd87e0807709c43c8402b805600ec042402f805e37d40ba807f011a02248d6803f078a0f0c3b691a70a2a35cc030890900d60f82030cdf502ea01fc01f91a7078a46b46b9811100da169a01fc17500fe37d48d6802f071a469c28a85170a3a35cc36c8267007e023c2d383cd022201841da806c80c30e3428e817b00da018c010806080c70edc031808b0a01023e01f8df502ea01fc0468089071a14748d691a70db2145c28a82670a3200bc1df808f0926329c0bd808b00be0234044808f1bea05d403f83bf071a14648d691a70db2124c653851d0a2e1454133803f02f6055c0d082eb061d00fe04c803f0076395204cce6100723a52047c0131be902360ba807f005e434c0ba807f08ee00bc07040899ca600fc52b407f8316396c01c8e8a80fb01346fc827104ee389c706803d1c6a389c2a280290aba172c1a483351bae1c2c0dd874d0b1a406471485a9196a00141c58e370be61a6c4698e3080e330a443c406d829e466a035c2a30b2612f41474067811e1e52028c6670716060c44781d50b05011e333838b0ab61564880400d9dea0034319402d80be01f42af400d801a38bc023820b0ed900360168f7700da00340368146805b00b47b3856b00da39b406585e5014900b62b5806d048240b412083c5077e01fa006ce2f001a13d47af805100ce3d9c1df85970b0601d473683c51ec63cac0188f751ef216340fb802d1ef620ac34d8a3b045e293a033ce2f001a13d47af8ef50436043429f8f78805b024c1ba91c500020624054871f1fb61c141d98bdf01c612842148f6c8047008c016806705920b6491740238a8e06dc2ae807100d615742a3838b004615fa03ec00521d100b62ae806721d201ac016802311de0882016c06714fe157411082d9027600b4017857f0a3214c411082cf210201f47778ef31dd6171c1c2407d8e1618443a48f3b09be3d5a016c06701da43a40fe802d12360132038c58106de0722035c55d081d00260358fe0800f01342a485290bba177c004800706121a2434086cf14fe09c42cd807b0e85001e2a490a320ee16042ee85df00121b3c8d38a7f078a0fac026827704e2093418a876d093e440400c82d703aa0dec32d80070411002616a800880df23d447b88f111be215c4514069804241fa031c1eb1799015601989e32029013e398828a8087170c0e440118b2e0b92002c0050d8e177c0118011012a010c098847317a2453415880d480870044021800b08fd00460218023000a177c363800b0b7a14a419d855d081e00448ae801d009e469c54f80bb08e1004600286c70e06008c02a833b0aba103c02186fb001616f4358801104a23f14841915502ba0934129915305ce0404289848508f2134c57b8a11170501560218023000a177c363800b01be015400887410bd63f148a9862b027101560218023000a1b1c00590ed009e255454f404f8b7a457429480230e82057484d825514a1010e011800b0b7a010c10590a305161d048d385ac8087008c002870301be0cec15c8023090616f4021831301be008c00286c70df61c0c2ef86e30016426c879824d04aa095c84590f5054a14a400e855d234e0abc528852f225a151c0e9804f02c2015489b84f701a5015611c8976809f09dc193804f00aa018c65984ff0fe61e0c183830502ca22a2031c8e305ea242a02ac8d705ea2372027c8b9113e22fc45882370849010e01180050e06177c00585bd01be02543a0909b04aa202c0ae852904361cb48ae8a508047008c00980050e06177c00580df101602ac7178e6d1ef23d9c10d81171de9008e00589ac800b16f40118005008a0a52002c00b0046010c00287410bd61574207815f03d2426c12685a507da16f404a90f3232e1d5c1f58fe9247609dc193804f0986015410d8063022a047427d8adb08121e5c43640639282424c2368a9e80ab3ed404c404f812a002c0118043000a465c3a0909b0bd60fb42ae840f02be07a41708941022a047427d8adb000e05da021c547238a025a002c005001616f402189330d3e09441f6900d0ed2086c04c4043800a169400580df008606e40e380c100c6458c16e802905ca208c1e283bf1f7601fa021c09505f6002c2f590a3098e0742011c0050592002c2de85470046004c851818d0515008e011800b0083151c04b4023800a002c2de91a70a9203dc2c085590592010406740058b7a06f40028011012a008c0218019004248bc01481230ed9010e0de90d10575008e3a0815d21e63f8a008c01321160cea002c5bd037a1694005852922ba00440898013052a04bc00e9235005e01140ad81b90fe2426c54082db000a015418d8269215648d402a86930942428c06f80f5002604f48d383eb0046454c4c2923a8047008c1a78a9f03ae082c11c8e931e2e039c7904011801616f4294923500220a2c01481c70a9217ba008c095001616f41f682b3152626f413b400b90fa15e406f800b0c6e093c1a1909b126609ec24182bf04de04aa005c87d0af6))) (q (q (ReplayFast.packedGroup 6 0xc401583eb099a1e5a01ac03301be292a019c035013a16c40158033006100d614e809d0b622c1c14e804d013a0fac01580310b62014c0ec889121a2037c37b8399006a2b9411b804c806b00ac4df403387d6014c06f8b4f13a625bc58182f3020500c6026866b1602292414e816c805b1f740b5402b809a053c10f401b890200dc0254019a1560132008c6210022014c01a802a80230d240264001800246bc28e85190092053c0298b6f1852004482a909303d60152008c14f185200640298001092e47848d7851508021e1c07783a516b20482000c04d04ee09c40a780df0002004402980b88003053c1e2803d00020efc06f80c50692292c00d84cd015d006e0a78c290032037c02b85970046160c03a88790cd2198434883228033014c00c800d003646144d6401b8032003402981690032003400d802d0062121c57e403180a62572016c01b0062072400c800d029e0fac0298279016a2d64547835d04ee0c9c01689148063006c00c800d090e0d840e4401b839205b4580814f016a035c0e98b6f16b2093400c83bf152e2744129840915da2d24194809f168100660a780950cd600c40a780df0032006c2cb80708037053c04a80190ce230a44898276803310040a780df003207cc08f81a916de30a406b86c701620b8c04a82cb041d006602984c680030004020801b077e014c062849f135a3c7c7dc8fa11d0214e43244001829e006400080410ce24714386905f00360f141df805316de12fc5e280330c5e2462019ce871c8e3e9404980768033010400083c5077e10040a78053007200642a586d9092e01845b784bf0066014c0628951021605242688e871f7a3e940fa8f24807301041e28621007500ce2b18158803301041e283bf0802053c0298b6f185200cc36486d11ae612fc88380150032223c08c4033a35e46141e2814f16de2f14614801b0002014c021804d00a6037c019899b1222436c17489971c1600e2021c2ff1252133409f8ed68083015c06f86750b2e010a00dc14f01be006c2cb8e168063014c4a7401b8002053c12382451c9100060a780df0002190c00d858322e1006e000864301be006c8238583026a3e0200dc0010c86053c1f5805301be3eec00d8135114a01345b78035240e10440e4401b81be000432185831f0100060a780df00363e042cb87bd00363e040a78e71077e3d9400083c5018a38d40188a7f008d006e0a78e351ce200c41e28f7d00023e0c20080df018a15ac29a801b149a01140398f6100be089c7b88701086e271200dc56b029e0102000c01b1f02000477d401ba38a053c02980df00ae19d42cb801b0b8603e2000ce71029e38d401880c5238a00041e28f7d03120efc7b2809301461c8c3a88108808f024c7be8f830002062405187230ea2185c77d404198563e0201ec1eb16b207040d0403984d6170a01bc0170401009613b804c8037008c00d800d02820002011c03900ce199c020401b804a47140008023009a37e400d862b01b638c40c488e111450096011801b07a1008e01b80251bf2008c71a4025804a00de1e283bf1c6238a401b8667000e160a012c025079d00e688380470032014201bc00d238a00046fc8e35088a00e40c48093163e043c38f8e2d1fb6473c86984a10032223a012c3bf0a8e00942ef80290bba14a404b855d025100962a3836d0abe0b92011ce2722461e7480c87a30e4a00f41e08e2901d20a4414f836c803700dc06d862b1c56009400d85d91c69006e00d8022804b38ac6fc8e2701b618ac71a83cb0bb2009471082df0142018c47940239c4e38dc011800116ae3832011c8f300fa00a40268023033a0d4c0cd819504e60a041a8406380fa00a4486802306a60f2405f401b9c4e14a400d808107161574014401b803623b201bce2b1c6a17643158df90a920f0c2cc8e29000200e44e3853f1c19008e2ae840f006e008a02fc45f00bd01560f38054803f005400f821710890186380923c808b01143388a4c80bf0e841d1852100d101560e78a7c808b2a54326800c807f1b140484025807a009201dc6f9038500be2de828680570b3400b90ee803700342248000802f005400d801714fa29440268045020200fc06f827718520af4161802f0ffa00ac2358582805f09dc1a48335064e036c1f5866b01be00bc019819702ca133480a86f700a900be13b8349066a30a4335803b016a036c017922f00ae0a2a017c0db07d600bc6b990db00bb093432d403b8cd611ac806803a807f013401f8277067a08c202dc24b020a289a01fc0150036005c53e8a51009a011402482fb005209dc85582bd058600fc015922f0bc600ba01fd00d007618dc24b824e8077126c3b484c7001900be7dd8190805b134c3cb402b8e261ff2007c04d04a60722001c14f0a521bfc2bc857b01ea021c01580030cce198400785dd01fe0b542cf868905920b4403d82710159003e001814f010e229c8d386ff1fce1bfc2c292250962030c1904003829e021c01680ad211600ac017803f01f6063445380f5234e1bfc2e585290006002c3ae85e71386161c02d803b05a20b24007868d0f22223c1b981bb02f100ee2bd85790a5213cc19286350cba289401d405b8512240a016c2710af600b4059814f005603d42bc834306be423a01fc03f005615e41a182cc807f09d4026402b829e03d44538087008a) (ReplayFast.packedGroup 5 0x15e42bd82d501fe1a2401f8213002a03cc0bd801f003a1ba427f80170fe60ddc438802d10fd007e46f88b505e6226200ec61f1491005e00885cb002e0a6c42d899d0dde28a200bc875037e26fa00ac5290392004400585bd01fe084c16a857b0af200fc344802308ee0024043804d244a0fac0078e7317fe1a7434d84af019239ba007c8df11e23e9c46c4009802e00440e485bd0a52003c00480ff11a90026008800f002e14a400480230bc5002600e8011002e003c06e86ff039216f40268529004a00540fd8c9f0db22e1c001857b04ae233400440158dfe42f424985bd2112088436e801500421ff4869834f0af60b542a78689029a181200ec2130022005c00780dd092611dc0e4804d0b9622d442d885f146a292452281e309a2007c00e860b004a26743c586ef148e1c445144025a006013200fc32f041a0caa00ec4770b7a40dc33b82d510f9003e00b801d01ba01348558477001e416c00f400f83920044026800f066a3724032802f01fa103200fc01b146a29345278a490efa28a200ec495002d006e00885cb00de0a6c43a8877160226fc57286ef160d005e2948017004e008407a8a5102b9005e0e4801100160134002801f002e2b6c006801b20760a6c09c401b9f8a006a00bc011009a00142f283eb0b7a2354005852909f6457400b801d031a057484d90f302c2093447f865b053604e433f401f800a17941f585bd11aa002c2e58529146a21d443b8b05160e2c0400f8acf09f6457400b801d031a26fc879874f15c9007e00282cf05de3f140068aff003746448a9401184620044026801b116a0a64507910f08d20d0419e906f00ba1a2a00dc011053e013402c910f11b20d1443988f111ee228c00d824d02de1dfa00dc33d0d1500460088883153222145818a4b00b2443c577801b21220d145a78873168e466c3a789d2803700445818a99149601648878aef11e609344428a9911060d144398b47169e274c19690cc80230d8c1184001829e036c0088001208e014c00d84c700a626b4006401b826600460088001804a0c9c015804d003e00c41f58033066a000400d803500a60fac5268c4303ba244200fc01b00020c9c019803107d6014c00f8934806b014c492801f98862932000c0010037013419e8b07003600ac026833d00620fac0ee89be8037013419e823280030fac0268031006e00e4029833d03ba00d414b8103066a00cc000814f1416016c31b801f185211ac48d801a807300ac019899c806f00cc01589a7064e00dc0268335067a00c401a86f3006600ac0a783eb00a605245198165007230a423582a520622dfa01cc935028613344f140378066)) (q (ReplayFast.packedGroup 3 0x4402682fb0022002400187bf009a0724499824d04a600642f283eb0cb617ac0dc81c10a522e440cf40038392004400284770046006402680091266094c12685eb017a0e4c003801301ea37ac82d80030eae423c876857507d6006c32d4007800a17ac0e385bd0a5200a402782e5000e152445a8a35125217bc85b862a8013013400490ab04250026004801100160724006849f0009003600a80090022002c26381c9009a17941f58017001a237c47a88990206122c4518171001d0036004800b098e127c0068fbb0536122200bd2150021005600e88f0801700440e486ff218e0724008800b08ee00240ef85bd0a52) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27268 : (runProg 6 (evenMask 217) (s27268,get4 s27268 0) p27268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h84 h88 h90 h92 h100 h102 h106 h112 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5204 u22 22) u84 84) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z2060 102),(R Z6075 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2953 113),(R Z6736 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1167,(R (R (R Z5353 u22 22) u36 36) u100 100),Z1167,Z1167⟩,⟨Z2249,(R Z6212 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4890 u112 112),Z459,Z459⟩,⟨Z1447,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1447,Z1447⟩,⟨Z2478,(R Z6476 u92 92),Z2478,Z2478⟩,⟨(R u127 Z3297 127),(R Z7251 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,(R Z5043 u112 112),Z671,Z671⟩,⟨Z1712,(R Z5859 u112 112),Z1712,Z1712⟩,⟨(R (R Z2697 u84 84) u100 100),Z6619,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3586,(R (R Z7685 u92 92) u118 118),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5244 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨(R u90 Z3004 90),(R Z6781 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4757,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1202 24),(R (R Z5398 u22 22) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2295,(R Z6246 u92 92),Z2295,Z2295⟩,⟨Z3197,Z7081,Z3197,Z3197⟩⟩,⟨⟨(R Z507 u106 106),(R Z4922 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1496,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6536,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7286 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5069 u84 84) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1812 u100 100),(R Z5962 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6644,Z2764,Z2764⟩,⟨Z3639,(R Z7810 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R (R (R Z5269 u36 36) u84 84) u100 100),Z985,Z985⟩,⟨Z2147,Z6143,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z6873,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4784 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7136,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z580,(R Z4946 u22 22),Z580,Z580⟩,⟨(R u90 Z1539 90),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),(R Z6563 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z7587,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),(R Z5141 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1952 102),Z6007,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2847 127),Z6674,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,(R (R Z5309 u84 84) u112 112),Z1069,Z1069⟩,⟨Z2218,(R Z6172 u82 82),Z2218,Z2218⟩,⟨Z3105,(R (R Z6913 u70 70) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4852 u106 106),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1390 u92 92),(R Z5639 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2382 102),Z6412,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z7180 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z617 u92 92),(R Z5008 u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6592,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R (R Z7658 u92 92) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z765 15),(R Z5177 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,(R (R Z6035 u70 70) u82 82),Z2024,Z2024⟩,⟨(R Z2906 u118 118),Z6699,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),(R Z5209 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2083,(R Z6082 u70 70),Z2083,Z2083⟩,⟨Z2961,Z6747,Z2961,Z2961⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4661 u106 106),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1179 u88 88),(R Z5370 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2258,(R Z6219 u82 82),Z2258,Z2258⟩,⟨(R u127 Z3162 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,(R Z4898 u112 112),Z481,Z481⟩,⟨Z1470,(R Z5732 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R (R Z6488 u92 92) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7256 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z5047 u112 112),Z689,Z689⟩,⟨(R Z1737 u38 38),(R Z5870 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6624 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,Z7751,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R (R Z5248 u36 36) u84 84) u100 100),Z973,Z973⟩,⟨(R Z2134 u106 106),Z6112,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6821 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4767,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1256 u26 26),(R (R Z5404 u22 22) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,Z6255,Z2326,Z2326⟩,⟨Z3210,(R Z7110 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R (R Z5765 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6543,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,Z7331,Z3413,Z3413⟩⟩,⟨⟨(R Z723 u70 70),(R Z5073 u22 22),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1817,Z5968,Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),Z6651,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3645,(R Z7825 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4054 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z989 24),(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨Z3082,(R Z6881 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u24 Z365 24),(R Z4796 u22 22),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5503 u112 112),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2352,Z6290,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z7157,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,Z4963,Z590,Z590⟩,⟨(R u90 Z1544 90),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2570 113),Z6570,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z7617,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5149 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),Z6015,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨Z2855,Z6680,Z2855,Z2855⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4243 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1074,(R Z5315 u22 22),Z1074,Z1074⟩,⟨Z2229,(R (R Z6188 u82 82) u92 92),Z2229,Z2229⟩,⟨Z3114,(R (R Z6971 u70 70) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z424 1),Z4858,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1400,(R Z5659 u112 112),Z1400,Z1400⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5843 u106 106) u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2645,Z6599,Z2645,Z2645⟩,⟨Z3553,(R Z7670 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z785 79),Z5186,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,(R Z6040 u70 70),Z2029,Z2029⟩,⟨(R Z2910 u88 88),(R Z6704 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,(R (R Z5215 u84 84) u106 106),Z939,Z939⟩,⟨Z2096,(R Z6088 u70 70),Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R Z6759 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4681,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),(R (R (R (R Z5375 u22 22) u36 36) u100 100) u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2267 u36 36),(R Z6224 u82 82),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3166 127),(R Z7047 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4904 u84 84),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1480,(R Z5736 u106 106),Z1480,Z1480⟩,⟨(R u49 Z2520 49),Z6503,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R Z7273 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z5053 u112 112),Z695,Z695⟩,⟨Z1783,Z5938,Z1783,Z1783⟩,⟨(R u49 Z2712 49),Z6632,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,(R Z7757 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R Z5256 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2139,(R Z6123 u92 92),Z2139,Z2139⟩,⟨(R u127 Z3045 127),(R Z6825 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4772 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R Z5411 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,Z6262,Z2330,Z2330⟩,⟨Z3219,(R Z7114 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z545 79),(R Z4934 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1527 90),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,Z6551,Z2541,Z2541⟩,⟨Z3420,Z7374,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),(R Z5087 u22 22),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z5991,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6656,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,Z7836,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4190 u22 22) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R (R Z5292 u84 84) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨Z3089,(R Z6894 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u24 Z372 24),(R Z4809 u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1343,(R Z5601 u106 106),Z1343,Z1343⟩,⟨Z2360,Z6312,Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z7162,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z602,(R Z4984 u106 106),Z602,Z602⟩,⟨Z1553,(R Z5817 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6576,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7631,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6020,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u24 Z2866 24),Z6686,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4475 u36 36) u100 100),Z158,Z158⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5323 u22 22) u112 112),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2238,(R Z6196 u82 82),Z2238,Z2238⟩,⟨(R Z3121 u92 92),(R (R (R Z6980 u70 70) u92 92) u118 118),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5671 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6447,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7231 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5019 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5847 u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6607,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,(R (R Z7676 u92 92) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5195 u22 22) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2040,(R Z6059 u70 70),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R Z6711 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z5236 u84 84),Z961,Z961⟩,⟨Z2107,(R (R Z6094 u70 70) u118 118),Z2107,Z2107⟩,⟨Z2992,(R Z6767 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4741 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6232 u82 82),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3188,(R Z7052 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z496,Z4916,Z496,Z496⟩,⟨Z1490,(R Z5749 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6520,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R Z7280 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z709,(R Z5061 u84 84),Z709,Z709⟩,⟨(R Z1789 u36 36),(R Z5955 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z6639,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7762,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z981 24),(R (R Z5264 u84 84) u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2143,Z6135,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4780 u84 84) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨(R Z3227 u118 118),Z7131,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4939 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,(R (R Z5774 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2545 49),Z6558,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7429 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),Z5125,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1905 102),Z5999,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6664,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7846 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4211 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,(R (R Z5297 u84 84) u106 106),Z1058,Z1058⟩,⟨Z2204,(R Z6164 u118 118),Z2204,Z2204⟩,⟨Z3096,(R (R Z6901 u70 70) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4839 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1381,Z5607,Z1381,Z1381⟩,⟨(R Z2369 u38 38),Z6336,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3258 127),Z7169,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4991,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5821 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6584,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7647 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),Z5166,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,Z6028,Z2015,Z2015⟩,⟨(R u24 Z2875 24),Z6691,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3727⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4516 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1129,(R Z5341 u22 22),Z1129,Z1129⟩,⟨Z2243,(R Z6204 u82 82),Z2243,Z2243⟩,⟨(R u63 Z3126 63),(R Z7000 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4883 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z5702 u112 112),Z1414,Z1414⟩,⟨Z2465,(R Z6464 u92 92),Z2465,Z2465⟩,⟨(R u127 Z3291 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5038 u106 106) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5853 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6612,Z2678,Z2678⟩,⟨Z3578,(R (R Z7680 u92 92) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5200 u22 22) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6067 u70 70),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6719 u70 70) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5205 u22 22) u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2066,(R Z6076 u70 70),Z2066,Z2066⟩,⟨(R u113 Z2955 113),Z6738,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4577 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1168,(R (R Z5359 u22 22) u112 112),Z1168,Z1168⟩,⟨Z2252,(R Z6214 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3152 127),(R Z7030 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z463,Z4891,Z463,Z463⟩,⟨Z1452,(R (R Z5714 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2479,(R Z6482 u92 92),Z2479,Z2479⟩,⟨(R u127 Z3299 127),(R Z7252 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z676,Z5044,Z676,Z676⟩,⟨(R (R Z1733 u36 36) u38 38),Z5862,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6620,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3589,(R (R Z7687 u92 92) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5245 u84 84),Z969,Z969⟩,⟨(R Z2130 u106 106),(R Z6104 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3006 90),Z6817,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4758 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z5399 u22 22) u106 106) u112 112),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2300,(R Z6248 u92 92),Z2300,Z2300⟩,⟨Z3200,Z7106,Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4924 u84 84),Z512,Z512⟩,⟨Z1497,(R (R Z5762 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6538,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7287 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z720,(R Z5070 u84 84),Z720,Z720⟩,⟨(R Z1813 u100 100),(R Z5963 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),(R Z6646 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3641,Z7812,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z986,Z986⟩,⟨Z2148,Z6144,Z2148,Z2148⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨Z349,(R Z4788 u22 22),Z349,Z349⟩,⟨(R u90 Z1333 90),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7144,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,(R (R Z4948 u22 22) u112 112),Z581,Z581⟩,⟨Z1540,(R (R Z5781 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u49 Z2550 49),(R Z6564 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7596,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R Z5144 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1955 102),Z6008,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z6675,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4225 u84 84) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R Z5310 u84 84),Z1070,Z1070⟩,⟨Z2219,(R Z6176 u82 82),Z2219,Z2219⟩,⟨Z3108,(R (R Z6914 u70 70) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z406,(R Z4855 u112 112),Z406,Z406⟩,⟨(R Z1392 u92 92),(R Z5648 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),Z6416,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z7183 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,Z5009,Z618,Z618⟩,⟨Z1606,(R (R Z5839 u106 106) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R Z6594 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R Z7662 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),Z5178,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,(R (R Z6036 u70 70) u82 82),Z2025,Z2025⟩,⟨(R (R Z2907 u88 88) u118 118),Z6700,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5210 u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2084,(R Z6083 u70 70),Z2084,Z2084⟩,⟨Z2965,(R Z6748 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z194,(R Z4665 u106 106),Z194,Z194⟩,⟨(R Z1180 u88 88),(R Z5371 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2261,(R Z6220 u82 82),Z2261,Z2261⟩,⟨(R u127 Z3163 127),(R Z7043 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4899 u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1471,(R Z5733 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z6490 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z7260 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z690,Z5050,Z690,Z690⟩,⟨(R u102 Z1757 102),Z5872,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2705 49),Z6627,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7752 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5251 u84 84) u106 106),Z974,Z974⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6822 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4768 u22 22) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1257 u26 26),(R Z5405 u22 22),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2327,Z6256,Z2327,Z2327⟩,⟨Z3213,(R Z7111 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4930 u84 84) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R (R Z5767 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6544,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,(R Z7338 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),Z6652,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3647,Z7826,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4106 u112 112),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z990,(R (R (R Z5274 u36 36) u84 84) u100 100),Z990,Z990⟩,⟨Z2152,Z6151,Z2152,Z2152⟩,⟨Z3085,(R (R Z6884 u70 70) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z366,Z4802,Z366,Z366⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5505 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2354,Z6291,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z7158,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z593,Z4979,Z593,Z593⟩,⟨(R u90 Z1545 90),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2575 113),Z6571,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7622,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z6016,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2859,(R Z6682 u118 118),Z2859,Z2859⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4255 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R Z5316 u22 22),Z1075,Z1075⟩,⟨Z2230,(R Z6192 u82 82),Z2230,Z2230⟩,⟨Z3118,(R (R Z6975 u70 70) u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4860 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5660,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6440,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5015 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5844 u106 106),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,⟨Z3555,(R (R Z7671 u92 92) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z786 79),(R Z5187 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2030,(R Z6051 u70 70),Z2030,Z2030⟩,⟨(R (R Z2911 u88 88) u118 118),Z6706,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5218 u84 84) u112 112),Z940,Z940⟩,⟨Z2102,(R Z6090 u70 70),Z2102,Z2102⟩,⟨(R Z2989 u26 26),(R Z6760 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4718 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2278,(R (R Z6227 u82 82) u118 118),Z2278,Z2278⟩,⟨Z3175,(R Z7048 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z486,Z4910,Z486,Z486⟩,⟨Z1481,(R Z5739 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7275 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z703,(R (R Z5057 u22 22) u84 84),Z703,Z703⟩,⟨(R Z1786 u36 36),Z5942,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6634,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7758,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z5257 u84 84),Z978,Z978⟩,⟨Z2140,(R Z6124 u92 92),Z2140,Z2140⟩,⟨(R u127 Z3049 127),(R Z6826 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4773 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R Z5412 u22 22) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2331,Z6264,Z2331,Z2331⟩,⟨Z3222,(R Z7115 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z550 79),(R Z4935 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1528,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1528,Z1528⟩,⟨(R u49 Z2542 49),Z6552,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7389,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),Z5091,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),Z5992,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6659,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,Z7839,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4191 u22 22) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1051,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1051,Z1051⟩,⟨Z2156,Z6159,Z2156,Z2156⟩,⟨Z3091,(R Z6896 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z386,Z4810,Z386,Z386⟩,⟨Z1345,(R Z5604 u112 112),Z1345,Z1345⟩,⟨Z2361,Z6314,Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R Z7165 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z604,(R Z4987 u112 112),Z604,Z604⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7632 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z758,(R (R Z5154 u36 36) u100 100),Z758,Z758⟩,⟨Z1977,(R Z6023 u118 118),Z1977,Z1977⟩,⟨Z2870,Z6687,Z2870,Z2870⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4498 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5324 u22 22),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2240,(R Z6199 u82 82),Z2240,Z2240⟩,⟨(R Z3122 u92 92),(R (R Z6981 u70 70) u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4865 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z5683 u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6448,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7232 u82 82) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5020 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5848 u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6608,Z2669,Z2669⟩,⟨Z3561,(R Z7677 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5196 u22 22) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2050,(R Z6062 u70 70),Z2050,Z2050⟩,⟨(R u49 Z2930 49),(R Z6712 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2108,(R (R Z6095 u70 70) u118 118),Z2108,Z2108⟩,⟨(R u90 Z2995 90),Z6774,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4747 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1199 24),(R (R (R Z5380 u22 22) u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6234,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3194,(R Z7056 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z497 90),(R Z4917 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1491,Z5750,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6524,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7282 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z710,(R Z5062 u84 84),Z710,Z710⟩,⟨Z1791,(R Z5956 u70 70),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6640,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,Z7765,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R Z5265 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6843,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4781 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5457 u106 106),Z1287,Z1287⟩,⟨Z2343,Z6274,Z2343,Z2343⟩,⟨(R Z3228 u118 118),Z7132,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4941 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1535,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1535,Z1535⟩,⟨(R u49 Z2546 49),Z6559,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7568 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5128 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z6000,Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z6667 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7848 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1059,(R (R Z5299 u84 84) u112 112),Z1059,Z1059⟩,⟨Z2210,Z6166,Z2210,Z2210⟩,⟨Z3097,(R (R Z6907 u70 70) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4846,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,(R (R Z5615 u36 36) u100 100),Z1382,Z1382⟩,⟨(R Z2370 u38 38),Z6338,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3259 127),Z7171,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4996,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z6587,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7648 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z762 15),(R Z5173 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,(R Z6031 u70 70),Z2016,Z2016⟩,⟨(R u24 Z2878 24),Z6692,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3729⟩⟩,⟨⟨⟨Z172,Z4541,Z172,Z172⟩,⟨(R u24 Z1130 24),(R (R Z5348 u22 22) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2245,(R Z6207 u82 82),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z7017 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4885 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1415 u26 26),(R Z5704 u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2475,(R Z6468 u92 92),Z2475,Z2475⟩,⟨(R u127 Z3292 127),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5039 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩,⟨Z3579,(R Z7681 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5201 u22 22) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2054 u38 38),(R Z6068 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6726 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5206 u22 22) u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z2072 102),(R Z6079 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),Z6742,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4579 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1176 u88 88),(R (R (R Z5363 u22 22) u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2254,(R Z6215 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3153 127),(R Z7031 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,Z4892,Z472,Z472⟩,⟨Z1468,(R (R Z5715 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u49 Z2509 49),(R Z6484 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7254 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z678,Z5045,Z678,Z678⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5864 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6622 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3591,Z7736,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z971 24),(R Z5246 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2131 u106 106),Z6106,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3009 90),(R Z6818 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4761 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R (R Z5400 u22 22) u106 106),Z1235,Z1235⟩,⟨Z2303,Z6250,Z2303,Z2303⟩,⟨Z3201,(R Z7108 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),(R Z4925 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R (R Z5763 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R (R Z7288 u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z721 u70 70),(R Z5071 u84 84),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1814 u100 100),(R Z5964 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2775 u22 22),(R Z6647 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3642,(R Z7813 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z987 24),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2149,Z6147,Z2149,Z2149⟩,⟨Z3073,(R Z6876 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z353,(R (R (R Z4789 u22 22) u36 36) u100 100),Z353,Z353⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5470 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2349,(R Z6286 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z7151,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z585,(R Z4950 u22 22),Z585,Z585⟩,⟨Z1541,(R (R Z5782 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2551 49),Z6567,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),Z5145,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1961 102),Z6011,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2850 127),Z6676,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4227 u84 84) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,(R Z5311 u84 84),Z1071,Z1071⟩,⟨Z2223,(R Z6184 u82 82),Z2223,Z2223⟩,⟨Z3109,(R Z6929 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z414 1),Z4856,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5653 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u102 Z2394 102),Z6428,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),(R Z7184 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5010,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u24 Z1617 24),(R Z5840 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2635 113),(R Z6595 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R (R Z7665 u92 92) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z767 15),(R Z5179 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z6038 u70 70),Z2027,Z2027⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6702 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5211 u84 84),Z917,Z917⟩,⟨Z2089,(R Z6084 u70 70),Z2089,Z2089⟩,⟨Z2966,(R (R Z6752 u82 82) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z195 1),(R Z4678 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R Z5372 u22 22),Z1181,Z1181⟩,⟨(R Z2263 u36 36),(R Z6222 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3164 127),(R Z7045 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4901,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1478,(R (R Z5734 u106 106) u112 112),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z6492 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R Z7266 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z691,(R Z5051 u112 112),Z691,Z691⟩,⟨(R (R Z1762 u100 100) u106 106),Z5882,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2706 49),Z6628,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z975 24),(R (R Z5254 u84 84) u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2137,(R Z6121 u92 92),Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z6823 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4769 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R (R Z5408 u22 22) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z6258,Z2328,Z2328⟩,⟨Z3215,(R Z7112 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z543 79),(R Z4931 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6547,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R Z7340 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R Z5083 u22 22),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R Z5984 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6654,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3649,Z7833,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z4174 u112 112),Z88,Z88⟩,⟨Z1023,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨Z2153,Z6152,Z2153,Z2153⟩,⟨Z3086,(R (R Z6889 u70 70) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4803 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5587,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2355,Z6292,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7159,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z595,Z4980,Z595,Z595⟩,⟨Z1546,(R (R Z5786 u36 36) u100 100),Z1546,Z1546⟩,⟨(R (R Z2593 u82 82) u118 118),Z6572,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,Z7626,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5151 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z6018,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2860,(R Z6683 u118 118),Z2860,Z2860⟩,Z3703⟩⟩,⟨⟨⟨Z141,(R (R (R Z4274 u22 22) u36 36) u100 100),Z141,Z141⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5317 u22 22) u36 36) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2236,(R Z6194 u82 82),Z2236,Z2236⟩,⟨(R Z3119 u92 92),(R (R Z6977 u70 70) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6445,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7226 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),(R Z5845 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2658,Z6603,Z2658,Z2658⟩,⟨Z3557,(R Z7673 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z787 79),(R Z5189 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2038,(R (R Z6055 u70 70) u92 92),Z2038,Z2038⟩,⟨Z2912,Z6707,Z2912,Z2912⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5219 u84 84),Z941,Z941⟩,⟨Z2104,(R Z6091 u70 70),Z2104,Z2104⟩,⟨(R Z2990 u26 26),(R Z6761 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4734 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1190 24),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z6228 u82 82) u118 118),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3177,(R Z7049 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4911 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1482,(R Z5747 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6514,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7276 u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z704,(R Z5058 u84 84),Z704,Z704⟩,⟨(R Z1787 u36 36),(R Z5947 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6635,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7759,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R (R Z5258 u36 36) u84 84) u100 100),Z979,Z979⟩,⟨Z2141,Z6131,Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R (R Z6827 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R (R Z5413 u22 22) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,Z6266,Z2338,Z2338⟩,⟨(R Z3224 u118 118),(R (R Z7116 u92 92) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4936 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1531 90),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2543 49),Z6555,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7395 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),Z5099,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),Z5995,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2824 63),Z6660,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3665,(R Z7842 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4202 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1052,(R (R Z5295 u84 84) u106 106),Z1052,Z1052⟩,⟨Z2191,Z6160,Z2191,Z2191⟩,⟨Z3092,(R Z6897 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z397,Z4827,Z397,Z397⟩,⟨Z1364,Z5605,Z1364,Z1364⟩,⟨Z2364,Z6323,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7166,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z606,Z4989,Z606,Z606⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5819 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6580,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7638 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5155 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z6024 u118 118),Z1978,Z1978⟩,⟨Z2871,Z6688,Z2871,Z2871⟩,Z3725⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4513 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R Z5325 u22 22),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2241,(R Z6200 u82 82),Z2241,Z2241⟩,⟨(R Z3123 u92 92),(R Z6995 u70 70),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4866 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5694 u112 112),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6456 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7233 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5036 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5849 u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6610,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3572,(R Z7678 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5197 u22 22) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6063 u70 70),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z6713 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),(R (R Z5240 u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2109,(R Z6099 u70 70),Z2109,Z2109⟩,⟨(R u90 Z2998 90),Z6775,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4749,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1200 24),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6242,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3195,Z7067,Z3195,Z3195⟩⟩,⟨⟨(R u90 Z499 90),Z4920,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1494,Z5751,Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z7284 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z716,(R (R (R Z5063 u36 36) u84 84) u100 100),Z716,Z716⟩,⟨Z1808,Z5959,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6642,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z7766 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z983 24),(R Z5266 u84 84),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2145,Z6139,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6847,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4782 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R Z5460 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2344,Z6276,Z2344,Z2344⟩,⟨(R Z3229 u118 118),Z7133,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z565,(R (R (R Z4942 u22 22) u36 36) u100 100),Z565,Z565⟩,⟨(R u90 Z1537 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2547 49),Z6560,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z7573 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R Z5134 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z6003,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6668 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3689,(R Z7849 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z5307 u84 84) u112 112),Z1063,Z1063⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨Z3099,(R (R Z6910 u70 70) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4847,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1388 u92 92),(R Z5632 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2372 u38 38),Z6340,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7172 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z5002 u36 36) u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5828 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6588,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R Z7651 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5174 u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,(R Z6032 u70 70),Z2019,Z2019⟩,⟨Z2891,(R Z6695 u118 118),Z2891,Z2891⟩,Z3733⟩⟩,⟨⟨⟨Z178,Z4543,Z178,Z178⟩,⟨(R u24 Z1132 24),(R Z5350 u22 22),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2246,(R Z6208 u82 82),Z2246,Z2246⟩,⟨(R u63 Z3128 63),(R Z7022 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4886 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1416 u26 26),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2476,(R Z6472 u92 92),Z2476,Z2476⟩,⟨(R u127 Z3294 127),(R Z7243 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5040 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5857 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),Z6616,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3581,(R (R Z7683 u92 92) u118 118),Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5202 u22 22) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6071 u70 70),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),(R (R Z5207 u22 22) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6080 u70 70),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2958 113),(R Z6746 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4580 u36 36) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5366 u22 22) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2255,(R Z6216 u82 82),Z2255,Z2255⟩,⟨(R u127 Z3154 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4895,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1469,(R (R Z5716 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u49 Z2510 49),(R (R Z6487 u92 92) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R (R Z7255 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z688,Z5046,Z688,Z688⟩,⟨(R Z1736 u36 36),(R Z5865 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R Z6623 u118 118),Z2700,Z2700⟩,⟨Z3595,Z7749,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R Z5247 u84 84),Z972,Z972⟩,⟨(R Z2133 u106 106),Z6108,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6819 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4765,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1248,(R (R Z5402 u22 22) u106 106),Z1248,Z1248⟩,⟨Z2318,Z6254,Z2318,Z2318⟩,⟨Z3209,(R Z7109 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R Z4926 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6540,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R (R Z7290 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u70 70),(R Z5072 u84 84),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1815 u100 100),Z5966,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6648 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3644,Z7824,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4012 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2150,Z6148,Z2150,Z2150⟩,⟨Z3080,(R Z6879 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4792 u22 22) u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5491 u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2351,(R Z6288 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7153,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,Z4955,Z588,Z588⟩,⟨(R u90 Z1543 90),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),Z5146,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6012,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2852 127),Z6678,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4241 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,(R Z5312 u84 84),Z1072,Z1072⟩,⟨Z2224,(R (R Z6186 u82 82) u92 92),Z2224,Z2224⟩,⟨Z3111,(R Z6970 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z415 1),Z4857,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,(R Z5656 u106 106),Z1399,Z1399⟩,⟨(R (R Z2397 u106 106) u112 112),Z6430,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7185 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5011,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z5841 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6596 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7668 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z768 15),(R Z5183 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,(R Z6039 u70 70),Z2028,Z2028⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6703 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R (R Z5212 u36 36) u84 84) u100 100),Z922,Z922⟩,⟨Z2095,(R Z6087 u70 70),Z2095,Z2095⟩,⟨Z2977,(R Z6757 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z199 1),(R Z4680 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1187 24),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2264 u36 36),(R Z6223 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3165 127),(R Z7046 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4902,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R Z5735 u106 106),Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z6495,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7269 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z694,(R Z5052 u112 112),Z694,Z694⟩,⟨Z1765,Z5891,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6631,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7755,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u24 Z976 24),(R Z5255 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2138,(R Z6122 u92 92),Z2138,Z2138⟩,⟨(R u63 Z3036 63),(R Z6824 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4771 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),(R Z5409 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨Z3216,(R Z7113 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4933 u84 84) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1516,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6548,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R (R Z7341 u92 92) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5084 u22 22) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),Z5990,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6655,Z2806,Z2806⟩,⟨Z3651,(R Z7835 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4189 u22 22) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,Z6155,Z2154,Z2154⟩,⟨Z3087,(R Z6891 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u24 Z370 24),(R Z4806 u106 106),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1341,(R (R Z5598 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7161 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z600,(R (R Z4981 u36 36) u100 100),Z600,Z600⟩,⟨Z1550,(R (R Z5787 u36 36) u100 100),Z1550,Z1550⟩,⟨Z2594,Z6575,Z2594,Z2594⟩,⟨Z3493,Z7629,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5152 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6019,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u24 Z2863 24),(R Z6684 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3706⟩⟩,⟨⟨⟨Z147,(R (R (R Z4276 u22 22) u36 36) u100 100),Z147,Z147⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5320 u22 22) u106 106),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2237,(R Z6195 u82 82),Z2237,Z2237⟩,⟨(R Z3120 u92 92),(R (R Z6978 u70 70) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4863 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5669 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6446,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5018 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5846 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2665,Z6604,Z2665,Z2665⟩,⟨Z3559,(R Z7675 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5193 u22 22) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2039,(R (R Z6056 u70 70) u92 92),Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z6708,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R Z5235 u84 84),Z960,Z960⟩,⟨Z2105,(R Z6092 u70 70),Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R (R Z6762 u82 82) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4740,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z6231 u82 82),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3182,(R Z7050 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R Z4914 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1483,(R Z5748 u112 112),Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6516,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7278 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z707,(R Z5060 u84 84),Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z5954 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6636,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7761 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5261 u84 84) u106 106),Z980,Z980⟩,⟨Z2142,Z6132,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6828 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4777 u84 84) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R (R Z5414 u22 22) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2341,Z6270,Z2341,Z2341⟩,⟨(R Z3225 u118 118),(R Z7117 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4937 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2544 49),Z6556,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7422,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),Z5116,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1901 102),Z5996,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),Z6663,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,Z7845,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4209 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1053,(R (R Z5296 u84 84) u106 106),Z1053,Z1053⟩,⟨Z2203,(R Z6163 u118 118),Z2203,Z2203⟩,⟨Z3094,(R Z6900 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4838,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1366,Z5606,Z1366,Z1366⟩,⟨Z2367,Z6330,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z7168 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z609,Z4990,Z609,Z609⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6583,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z7646 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5156 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,Z6027,Z2004,Z2004⟩,⟨(R u24 Z2872 24),Z6690,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3726⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4515 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z5326 u22 22),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2242,(R Z6203 u82 82),Z2242,Z2242⟩,⟨Z3124,(R Z6996 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4867 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5696,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6460 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7234 u82 82) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5037 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6611,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3575,(R Z7679 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6064 u70 70),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R Z5243 u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2121,(R Z6100 u70 70),Z2121,Z2121⟩,⟨Z3002,(R Z6777 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4751 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1201 24),(R (R Z5397 u22 22) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6244,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3196,(R Z7070 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4921 u22 22) u84 84),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,Z5752,Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6535,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R Z7285 u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5066 u84 84) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1809,Z5960,Z1809,Z1809⟩,⟨(R Z2750 u118 118),Z6643,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3637,(R Z7768 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z5267 u84 84),Z984,Z984⟩,⟨Z2146,Z6140,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6864,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4783 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),Z5461,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2345,Z6278,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7135 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R (R Z4945 u22 22) u106 106),Z579,Z579⟩,⟨(R u90 Z1538 90),(R (R Z5777 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2548 49),(R Z6562 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z7577 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5138 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1951 102),Z6004,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R Z7852 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,(R (R Z5308 u84 84) u112 112),Z1065,Z1065⟩,⟨Z2217,(R Z6170 u82 82),Z2217,Z2217⟩,⟨Z3100,(R (R Z6912 u70 70) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4849 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1389 u92 92),(R Z5636 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2374 u38 38),(R Z6344 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3261 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z616 u92 92),Z5006,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6591,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7655 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z764 15),(R Z5176 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,(R (R Z6034 u70 70) u82 82),Z2022,Z2022⟩,⟨Z2902,(R Z6696 u118 118),Z2902,Z2902⟩,Z3735⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4571 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1155,(R Z5352 u22 22),Z1155,Z1155⟩,⟨Z2248,(R Z6211 u82 82),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z7026 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4887 u106 106),Z455,Z455⟩,⟨(R Z1420 u26 26),(R (R Z5711 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2477,(R Z6474 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3295 127),(R Z7249 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,Z5042,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5858 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6618,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3585,(R Z7684 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5203 u22 22) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z2059 102),(R Z6072 u70 70),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2952 113),(R Z6731 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27268 ok27268)
