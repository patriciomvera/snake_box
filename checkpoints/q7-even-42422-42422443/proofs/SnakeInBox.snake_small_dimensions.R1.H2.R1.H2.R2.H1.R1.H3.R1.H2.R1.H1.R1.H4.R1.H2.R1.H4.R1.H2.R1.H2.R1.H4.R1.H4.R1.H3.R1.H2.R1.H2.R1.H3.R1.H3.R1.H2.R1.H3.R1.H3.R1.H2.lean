import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s27238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297595318222876) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 8264925057125391384604) (lf 1319067) (lf 1319067)) (node (lf 15772246155) (lf 1004396186532397094) (lf 15772246155) (lf 15772246155)) (node (lf 1056863) (lf 828760191729549360) (lf 1056863) (lf 1056863))) (node (node (lf 10268778629) (lf 927843788759089210) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 8265123225404600696878) (lf 12416491657) (lf 12416491657)) (node (lf 9076798002144061472918) (lf 1004421476508172344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490073)) (node (node (lf 720655664502898824) (lf 7600743184681767469072) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 102262635364410) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315)) (lf 3260743)) (node (node (lf 84628054252196339615170568) (lf 1134986279257047056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550758555) (lf 860277698176778252) (lf 12550758555) (lf 12550758555)) (node (lf 16577880243) (lf 8707836061681529323540) (lf 16577880243) (lf 16577880243)) (lf 3506557))) (node (node (node (lf 1597587) (lf 107214061076526) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 864776897878818844) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 860285396771553322) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023663) (lf 5369266224) (lf 2023663) (lf 2023663))) (node (node (lf 11476787339) (lf 105564055994432) (lf 11476787339) (lf 11476787339)) (node (lf 3288686605) (lf 927847081589604404) (lf 3288686605) (lf 3288686605)) (node (lf 15101272217) (lf 1004418178912763974) (lf 15101272217) (lf 15101272217)) (lf 3309861)) (node (node (lf 14161207443) (lf 7084333429808762830864) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1135012667536048192) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742795) (lf 6567806579146423091212) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 7969822190145161576584) (lf 8264925054926368129048) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516143) (lf 122604942491660) (lf 516143) (lf 516143)) (node (lf 8121147479) (lf 945846087204601892) (lf 8121147479) (lf 8121147479)) (lf 878297594512916496))) (node (node (node (lf 10000375941) (lf 1135014320159031342) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 837765192095268910) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668770955282) (lf 12818350128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249050849) (lf 118753430536240) (lf 17249050849) (lf 17249050849))) (node (node (lf 702640716170477700) (lf 1008923975214694486) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 123152819290164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 1099000919121363032) (lf 53332555816989) (lf 53332555816989)) (lf 3195187)) (node (node (lf 10182836931263069331460) (lf 7896026197850478526480) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 981902374564741206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13429788193594314408036) (lf 1062926485121794060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490145)) (node (node (lf 12550627467) (lf 819738703118647320) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 122605479264276) (lf 614467) (lf 614467)) (node (lf 8389615731) (lf 1098968476817162276) (lf 8389615731) (lf 8389615731)) (lf 981891930814890000))) (node (node (node (lf 7305658333200028598407) (lf 10939727924) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 7600896323561772761134) (lf 1368103) (lf 1368103)) (node (lf 134154915823764) (lf 1004418177570586674) (lf 134154915823764) (lf 134154915823764)) (node (lf 3260681) (lf 8707755016679445807160) (lf 3260681) (lf 3260681))) (node (node (lf 7600842263877932630150) (lf 123156242038880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362477585) (lf 981884781841825846) (lf 4362477585) (lf 4362477585)) (node (lf 53332555800609) (lf 7969732104954111623176) (lf 53332555800609) (lf 53332555800609)) (lf 3350935)) (node (node (lf 12282175639) (lf 8043708236831480463376) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 860278797419986952) (lf 106115288719513) (lf 106115288719513)) (node (lf 111225898279995991998988336) (lf 8707628896098669903892) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309941)) (node (node (lf 10537361549) (lf 8265123213309972791320) (lf 10537361549) (lf 10537361549)) (node (lf 13893165191) (lf 860288694903832612) (lf 13893165191) (lf 13893165191)) (node (lf 68727732019293) (lf 891806189405732906) (lf 68727732019293) (lf 68727732019293)) (lf 837759151089598488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 864776894657495068) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 860288695038050342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974959) (lf 97862709297200) (lf 974959) (lf 974959))) (node (node (lf 1187977) (lf 102265521111098) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 1008901982096457774) (lf 101166211170440) (lf 101166211170440)) (node (lf 53332287348761) (lf 1099000916973879352) (lf 53332287348761) (lf 53332287348761)) (lf 3440925)) (node (node (lf 87970662170760) (lf 684626315713904656) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325255864371) (lf 927847083871420480) (lf 64325255864371) (lf 64325255864371)) (node (lf 133056612024482) (lf 666609716033650700) (lf 133056612024482) (lf 133056612024482)) (lf 3195211)) (node (node (lf 101715094462613) (lf 8043483061248158040088) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123835) (lf 122604942131212) (lf 16980123835) (lf 16980123835)) (node (lf 9224480056519836713138) (lf 765702099828031524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 864786796906020910) (lf 1409359877) (lf 1409359877)) (node (lf 4362346521) (lf 8265069172313467502620) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 105014769516586) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9445859000902036996286) (lf 134148203774000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7453250302387237781643) (lf 963883580894396494) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315218445) (lf 105560632983604) (lf 7315218445) (lf 7315218445)) (node (lf 67626206978123) (lf 1099000917913403462) (lf 67626206978123) (lf 67626206978123)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 783705507516235792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 9298122896727891165262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16846266603) (lf 8707628891700623392780) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 3959660571) (lf 819738698689445912) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 860278798225293332) (lf 1564847) (lf 1564847)) (node (lf 16577880279) (lf 1098968476816900132) (lf 16577880279) (lf 16577880279)) (lf 878301992559493136))) (node (node (node (lf 1105927) (lf 107215269134388) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 1008901980485484590) (lf 1335331) (lf 1335331)) (node (lf 16309248211) (lf 14965932080) (lf 16309248211) (lf 16309248211)) (node (lf 3162371) (lf 134148203970608) (lf 3162371) (lf 3162371))) (node (node (lf 5301723147) (lf 117658683899990) (lf 5301723147) (lf 5301723147)) (node (lf 131403384938639) (lf 138546787582004) (lf 131403384938639) (lf 131403384938639)) (node (lf 1567320846287716380) (lf 5460866824533992112136) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3424565)) (node (node (lf 86321931657349) (lf 9297978747454954586128) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 1008926170815397978) (lf 1515577) (lf 1515577)) (node (lf 7584211023) (lf 6272631656766815633428) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 15944730714125) (lf 7896071238244798824472) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1062954525352886292) (lf 1728707) (lf 1728707)) (node (lf 8255135803) (lf 765703199339659302) (lf 8255135803) (lf 8255135803)) (lf 107212048302096))) (node (node (node (lf 1188959098322862084) (lf 864791194952532022) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 7600923345159537033262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48934106587207) (lf 1062954527366152242) (lf 48934106587207) (lf 48934106587207)) (node (lf 3408145) (lf 1062950674377605176) (lf 3408145) (lf 3408145))) (node (node (lf 44533509398543) (lf 8053981219) (lf 44533509398543) (lf 44533509398543)) (node (lf 11216124835161333678096) (lf 100063612108854) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 106390194929471084095471648) (lf 8707628889501600137224) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3473729)) (node (node (lf 12282159239) (lf 8043744265628499492880) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1004400582565707784) (lf 1531963) (lf 1531963)) (node (lf 7986913395) (lf 81368424251412) (lf 7986913395) (lf 7986913395)) (lf 3408249)) (node (node (lf 720662262378037388) (lf 1008889886931681304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630345) (lf 1004411579561197604) (lf 1630345) (lf 1630345)) (node (lf 14020102025499227619420) (lf 1062942977795948586) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 927831143637172248)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 1826971) (lf 85769960456220) (lf 1826971) (lf 1826971)) (node (lf 15839346828) (lf 1004418176765280294) (lf 15839346828) (lf 15839346828)) (node (lf 2105595) (lf 891813885987192880) (lf 2105595) (lf 2105595))) (node (node (lf 5033271307) (lf 963875884313002048) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 1135002771931463726) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101272279) (lf 122609640030276) (lf 15101272279) (lf 15101272279)) (lf 3359007)) (node (node (lf 3422724115) (lf 7084252365015470014480) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 963875880890449984) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 119307817394325) (lf 9297861658262689251352) (lf 119307817394325) (lf 119307817394325)) (node (lf 16913006778) (lf 1004403881369075724) (lf 16913006778) (lf 16913006778)) (node (lf 68727597867061) (lf 8707628904894762926116) (lf 68727597867061) (lf 68727597867061)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 981880387217866798) (lf 2483134469) (lf 2483134469)) (node (lf 6510092321) (lf 963856090218020892) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 1004418177033715754) (lf 53331750412305) (lf 53331750412305)) (node (lf 8658067553) (lf 1098987168514752560) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944059559941) (lf 1008919579315667022) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315169293) (lf 113257214492724) (lf 7315169293) (lf 7315169293)) (node (lf 104576584825608357357895706) (lf 1099000918181838922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522861)) (node (node (lf 29139004465171) (lf 864770297587728400) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 9298140911126400680014) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040943787) (lf 76970377740300) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 6107389979) (lf 963853888912785432) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 122605479002132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528305946681) (lf 7305739405685070168100) (lf 66528305946681) (lf 66528305946681)) (lf 864780748316999696))) (node (node (node (lf 2617368583) (lf 119859854393396) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 6863008546213539004462) (lf 1351843) (lf 1351843)) (node (lf 133605092909203) (lf 134148203995184) (lf 133605092909203) (lf 133605092909203)) (node (lf 3260675) (lf 8707691962986127622194) (lf 3260675) (lf 3260675))) (node (node (lf 9731956871) (lf 119857707090010) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664227982) (lf 8265006136212335362102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 7969624018563054534664) (lf 778327) (lf 778327)) (lf 3506487)) (node (node (lf 702645114753925252) (lf 837748703581650960) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 123153356292192) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040943791) (lf 738671708118220820) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 51129237020685) (lf 7896134288639582126104) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 860278799299035172) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980598971) (lf 891803990382477350) (lf 16980598971) (lf 16980598971)) (lf 1135014318145765392))) (node (node (node (lf 84122371432583) (lf 1008906383028650038) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 864786793483468846) (lf 11745419399) (lf 11745419399)) (node (lf 47834326425623) (lf 105015709040696) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 1099008059235991620) (lf 3178773) (lf 3178773))) (node (node (lf 44533509398537) (lf 138549404860528) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 8265069188806141919290) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1153045214564909216) (lf 74772159791112) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178821)) (node (node (lf 1253401) (lf 8265123208911926280208) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 122604673859592) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255332435) (lf 81370034864148) (lf 8255332435) (lf 8255332435)) (lf 3539321)) (node (node (lf 778273) (lf 1134990677303492632) (lf 778273) (lf 778273)) (node (lf 58829979607051) (lf 1004418176631062564) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980599021) (lf 828755795293700138) (lf 16980599021) (lf 16980599021)) (lf 1008895936929988632)))) (node (node (node (node (lf 1204363) (lf 107212853608476) (lf 1204363) (lf 1204363)) (node (lf 1564815) (lf 837755300114546716) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 1098983323579875366) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105535) (lf 972878680487821360) (lf 2105535) (lf 2105535))) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 100063611633716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564384921) (lf 129757338239044) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 10403094675) (lf 702640714760290320) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 981890279936835648) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663)) (lf 3244369)) (node (node (lf 6789122479188201341064) (lf 7084333434206809341976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16913006748) (lf 945860934504169484) (lf 16913006748) (lf 16913006748)) (node (lf 13724936101522781798452) (lf 90164517273636) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878285499884830736))) (node (node (node (lf 4630814725) (lf 107214061568046) (lf 4630814725) (lf 4630814725)) (node (lf 15100813469) (lf 1008892086491807772) (lf 15100813469) (lf 15100813469)) (node (lf 1513262256791076880) (lf 122607492284464) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8658034753) (lf 118753162035248) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537246859) (lf 113262784872526) (lf 10537246859) (lf 10537246859)) (node (lf 26941189349415) (lf 117655797940276) (lf 26941189349415) (lf 26941189349415)) (node (lf 1126021967331868826) (lf 122609640112210) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3506479)) (node (node (lf 10182728842672787832836) (lf 79172353818640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 113257751642190) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224444023324234301610) (lf 1098955282677366796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 12550643867) (lf 83570937200664) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 1004403881905946644) (lf 17248559289) (lf 17248559289)) (node (lf 13872496543863466033208) (lf 9002839860469435924516) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 927848735286345744))) (node (node (node (lf 11208302727) (lf 10939662388) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 819750797209681966) (lf 1351717) (lf 1351717)) (node (lf 16443400341) (lf 105015306387506) (lf 16443400341) (lf 16443400341)) (node (lf 3350935) (lf 1098976173398556722) (lf 3350935) (lf 3350935))) (node (node (lf 13892706443) (lf 119859854639194) (lf 13892706443) (lf 13892706443)) (node (lf 7583703087) (lf 8265069186607118663734) (lf 7583703087) (lf 7583703087)) (node (lf 1827031) (lf 8707529810309797806088) (lf 1827031) (lf 1827031)) (lf 3440955)) (node (node (lf 3691175943) (lf 8265006115321614434320) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023605) (lf 860268901815189512) (lf 66524816023605) (lf 66524816023605)) (node (lf 70926083956785) (lf 747678905225494548) (lf 70926083956785) (lf 70926083956785)) (lf 3506545)) (node (node (lf 10478164980977407000588) (lf 927825094175735832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834057990151) (lf 105014366699556) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250171) (lf 7969822193439333613606) (lf 16846250171) (lf 16846250171)) (lf 89620398637080))) (node (node (node (lf 10268778631) (lf 100066497855542) (lf 10268778631) (lf 10268778631)) (node (lf 1368229) (lf 927837188803641390) (lf 1368229) (lf 1368229)) (node (lf 135804116164807) (lf 105015709139000) (lf 135804116164807) (lf 135804116164807)) (lf 3326229)) (node (node (lf 82209907429036952849072136) (lf 684626311687372816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 981886980865081402) (lf 133603213598867) (lf 133603213598867)) (node (lf 942181) (lf 1098953083654111240) (lf 942181) (lf 942181)) (lf 3293509)) (node (node (lf 48932092846101) (lf 1008885489422041104) (lf 48932092846101) (lf 48932092846101)) (node (lf 11585104751532957843482) (lf 1098983321566609416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16846332147) (lf 801722102901522452) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 188431) (lf 6862972507520915324956) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 1062972118612672548) (lf 15772278987) (lf 15772278987)) (node (lf 1153060609606975724) (lf 1062942977796112426) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 89620399194136))))) (node (node (node (node (node (lf 155653) (lf 89620667072540) (lf 155653) (lf 155653)) (node (lf 1319063) (lf 783712104586002460) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 122606686961702) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007735) (lf 97861098684464) (lf 1007735) (lf 1007735))) (node (node (lf 1122437) (lf 1008908582051905594) (lf 1122437) (lf 1122437)) (node (lf 1515685) (lf 981880383795314734) (lf 1515685) (lf 1515685)) (node (lf 9076798001593970114710) (lf 122607895281720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 720655664502898824) (lf 7895891089861657165840) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 7896134310629814681664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283)) (lf 3293511)) (node (node (lf 84628054252200188107210760) (lf 6420169582758764707864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 1004392886252634124) (lf 16845856939) (lf 16845856939)) (node (lf 16846315731) (lf 9003074038853966594068) (lf 16846315731) (lf 16846315731)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 819750800632234030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 864776898415689756) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 1004400584847409194) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023647) (lf 118753161936944) (lf 2023647) (lf 2023647))) (node (node (lf 13624270987) (lf 107215269593152) (lf 13624270987) (lf 13624270987)) (node (lf 7315267627) (lf 963875879145439284) (lf 7315267627) (lf 7315267627)) (node (lf 1794139) (lf 1004421477447696454) (lf 1794139) (lf 1794139)) (lf 3326245)) (node (node (lf 12013756563) (lf 7600842263873569800208) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8265105228598277226574) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315742763) (lf 6789167508031340363788) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 7969822190145161560200) (lf 783709905562746904) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581247) (lf 1099000914021089292) (lf 1581247) (lf 1581247)) (node (lf 8121147447) (lf 972867685371478052) (lf 8121147447) (lf 8121147447)) (lf 89619861766160))) (node (node (node (lf 11074117765) (lf 100066497314868) (lf 11074117765) (lf 11074117765)) (node (lf 15100813457) (lf 864786790262145070) (lf 15100813457) (lf 15100813457)) (node (lf 14698602707) (lf 14965833776) (lf 14698602707) (lf 14698602707)) (node (lf 17249050817) (lf 1062968266563715120) (lf 17249050817) (lf 17249050817))) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 123153356161076) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 129757338239068) (lf 68725718605853) (lf 68725718605853)) (lf 3309875)) (node (node (lf 86321931657363) (lf 8264961079325340647440) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 9298140915524447191126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980484331) (lf 1098955282677628940) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 14698111115) (lf 837753101091291160) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1004418175557320724) (lf 680003) (lf 680003)) (node (lf 8389615723) (lf 8707836070477622345764) (lf 8389615723) (lf 8389615723)) (lf 1008895936393117712))) (node (node (node (lf 1122313) (lf 8053612596) (lf 1122313) (lf 1122313)) (node (lf 30239724199943) (lf 8264979110216524578862) (lf 30239724199943) (lf 30239724199943)) (node (lf 16376283284) (lf 972882534818578482) (lf 16376283284) (lf 16376283284)) (node (lf 3293449) (lf 909828285167910968) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 123158389522528) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 981884782378696758) (lf 7583834161) (lf 7583834161)) (node (lf 70925010313297) (lf 8707601867903835865096) (lf 70925010313297) (lf 70925010313297)) (lf 3375425)) (node (node (lf 14429659287) (lf 8265069165716397735952) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 1004393985495842824) (lf 12416639129) (lf 12416639129)) (node (lf 13577380161132323012656) (lf 9002776801278559600660) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342709)) (node (node (lf 10805813397) (lf 981868289167409176) (lf 10805813397) (lf 10805813397)) (node (lf 14430036103) (lf 1004403882979688484) (lf 14430036103) (lf 14430036103)) (node (lf 70926889558125) (lf 93463857463338) (lf 70926889558125) (lf 70926889558125)) (lf 878304192119652376)))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 1106053) (lf 1106053)) (node (lf 1269911) (lf 981870486713958428) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 1004403883113906214) (lf 15906463885) (lf 15906463885)) (node (lf 974943) (lf 1062947375842476080) (lf 974943) (lf 974943))) (node (node (lf 1253513) (lf 107214866939962) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 9298167915131978907694) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 122608834625604) (lf 66526426882073) (lf 66526426882073)) (lf 3473693)) (node (node (lf 87970662154376) (lf 684626316250775568) (lf 87970662154376) (lf 87970662154376)) (node (lf 29140480991253) (lf 927847084408291392) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852630117) (lf 7969660049559096819724) (lf 7852630117) (lf 7852630117)) (lf 3359055)) (node (node (lf 119307280507029) (lf 8264843990133075312664) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980074653) (lf 860285394758287372) (lf 16980074653) (lf 16980074653)) (node (lf 2007157) (lf 6789167521225479897124) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 878307492130979886) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 927827292662120476) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 122606955561002) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105473) (lf 108857020432432) (lf 2105473) (lf 2105473))) (node (node (lf 1155085) (lf 963883583041880142) (lf 1155085) (lf 1155085)) (node (lf 3288637453) (lf 105561169854516) (lf 3288637453) (lf 3288637453)) (node (lf 51133398212635) (lf 1004418179181199434) (lf 51133398212635) (lf 51133398212635)) (lf 3326247)) (node (node (lf 1220629) (lf 783705508053106704) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 8265123242996786741326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 6107144219) (lf 837753097467363352) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 1004393986301149204) (lf 1581121) (lf 1581121)) (node (lf 16577880247) (lf 6789203550022498926628) (lf 16577880247) (lf 16577880247)) (lf 837759150552727568))) (node (node (node (lf 1006706695) (lf 113260637044788) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 95665028235310) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 6376095792) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1099008059235991600) (lf 3187075) (lf 3187075))) (node (node (lf 5301723143) (lf 117660831383638) (lf 5301723143) (lf 5301723143)) (node (lf 855780147877691534) (lf 837769593765707830) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 10537345173) (lf 7600896307069098344464) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558581) (lf 1008926171352268890) (lf 35737953558581) (lf 35737953558581)) (node (lf 7584210991) (lf 738671705970737172) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 51129237069845) (lf 8265006119719660945432) (lf 51129237069845) (lf 51129237069845)) (node (lf 178127595151426) (lf 1062972117538930708) (lf 178127595151426) (lf 178127595151426)) (node (lf 16980599027) (lf 8707628905994274553894) (lf 16980599027) (lf 16980599027)) (lf 89619862323216))) (node (node (node (lf 1188963496369373188) (lf 878307492667850806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 7896071250339426730030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 65426915254343) (lf 1062972119552196658) (lf 65426915254343) (lf 65426915254343)) (node (lf 3457297) (lf 1098979471933440056) (lf 3457297) (lf 3457297))) (node (node (lf 26939175837705) (lf 10939727984) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1135007169977909302) (lf 1466419) (lf 1466419)) (node (lf 106390194929471083827036192) (lf 801715503818473480) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506497)) (node (node (lf 14429642887) (lf 8265105194513416765456) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 860288693024784392) (lf 32439015923739) (lf 32439015923739)) (node (lf 8255348851) (lf 891794094777827348) (lf 8255348851) (lf 8255348851)) (lf 3424633)) (node (node (lf 270363) (lf 1008889887468552216) (lf 270363) (lf 270363)) (node (lf 1777801) (lf 1004413778584485924) (lf 1777801) (lf 1777801)) (node (lf 14020102025499227553884) (lf 1098971775351783466) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 963859940656201752)))) (node (node (node (node (lf 1597573) (lf 1008895937198424092) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 7084369465202851627036) (lf 1237135) (lf 1237135)) (node (lf 15839346828) (lf 122606687322150) (lf 15839346828) (lf 15839346828)) (node (lf 2105591) (lf 909828284765110320) (lf 2105591) (lf 2105591))) (node (node (lf 2885804043) (lf 963877535526600768) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 864791188308672564) (lf 129205167055019) (lf 129205167055019)) (node (lf 1777879) (lf 122610042732612) (lf 1777879) (lf 1777879)) (lf 3440927)) (node (node (lf 5570207763) (lf 7600761199080276983824) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 963875881427320896) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852564517) (lf 738667307924226060) (lf 7852564517) (lf 7852564517)) (lf 3490127)) (node (node (lf 101715094446217) (lf 783709901536215064) (lf 101715094446217) (lf 101715094446217)) (node (lf 138551351525532) (lf 105012756250636) (lf 138551351525532) (lf 138551351525532)) (node (lf 66528306044981) (lf 9002776810074652622884) (lf 66528306044981) (lf 66528306044981)) (lf 89619861889040))) (node (node (node (lf 4630618117) (lf 1008901984982138926) (lf 4630618117) (lf 4630618117)) (node (lf 10805813401) (lf 981870488190664732) (lf 10805813401) (lf 10805813401)) (node (lf 62127843434513) (lf 1004421475568648234) (lf 62127843434513) (lf 62127843434513)) (node (lf 8658067521) (lf 111056043720752) (lf 8658067521) (lf 8658067521))) (node (node (lf 1140957189) (lf 113260637323342) (lf 1140957189) (lf 1140957189)) (node (lf 1351139265060618252) (lf 113257751363636) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 120410684874907) (lf 14966030416) (lf 120410684874907) (lf 120410684874907)) (lf 3359023)) (node (node (lf 29139004497941) (lf 927820693310439440) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 1008919573745631310) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846250187) (lf 76971183046668) (lf 16846250187) (lf 16846250187)) (lf 3178845)) (node (node (lf 85232590957988797898440714) (lf 981868287690702872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705503264) (lf 860285395295158292) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13872528070710259515480) (lf 828752496758816804) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 864770297789153296))) (node (node (node (lf 4765048839) (lf 123156241842228) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 7600878309163263246382) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 134155384815664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391))) (node (node (lf 11745239183) (lf 119854821228579) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 864791191529979958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778319) (lf 8707493781512778776584) (lf 778319) (lf 778319)) (lf 3522871)) (node (node (lf 1237015) (lf 7600923328666862616592) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 1135030259722092640) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040714415) (lf 7969732111551181389844) (lf 16040714415) (lf 16040714415)) (lf 3408241)) (node (node (lf 10477894764999764770828) (lf 8043708241229526974488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 1004393987374891044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846315739) (lf 91264834207782) (lf 16846315739) (lf 16846315739)) (lf 878287699444989976))) (node (node (node (lf 9731907719) (lf 1008913531129298998) (lf 9731907719) (lf 9731907719)) (node (lf 12282290311) (lf 864786794020339758) (lf 12282290311) (lf 12282290311)) (node (lf 103367511432038939215151126) (lf 122607895085112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 129749620588624) (lf 3195157) (lf 3195157))) (node (node (lf 82208726765350394861289480) (lf 138551552344176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 102816619585683) (lf 927843785336537146) (lf 102816619585683) (lf 102816619585683)) (node (lf 140752589668512) (lf 972852292208689160) (lf 140752589668512) (lf 140752589668512)) (lf 3195205)) (node (node (lf 48929945346057) (lf 981863891120898064) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834533905444192282) (lf 1004411577682149384) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8255332403) (lf 1062930883168043028) (lf 8255332403) (lf 8255332403)) (lf 3187075)) (node (node (lf 221207) (lf 1134990677303558168) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 1004421475165995044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17249050869) (lf 7969822195638356869162) (lf 17249050869) (lf 17249050869)) (lf 1008913529116033048)))) (node (node (node (node (lf 1335435) (lf 107212853674012) (lf 1335435) (lf 1335435)) (node (lf 1826959) (lf 837755300651417628) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465414) (lf 1098969576328912934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 101161244229680) (lf 2056439) (lf 2056439))) (node (node (lf 10403029131) (lf 1008913531800387648) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 1008908577555300404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843417) (lf 134153237332036) (lf 1843417) (lf 1843417)) (lf 3178789)) (node (node (lf 12013707411) (lf 783705503489703952) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 1008911877164236864) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 7969714099905612644488) (lf 7600842268271616311320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532543) (lf 1004418175020449804) (lf 532543) (lf 532543)) (node (lf 16980549875) (lf 891802890870849572) (lf 16980549875) (lf 16980549875)) (lf 734172510832263184))) (node (node (node (lf 9463472261) (lf 95668451344430) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 85769960947740) (lf 10805780625) (lf 10805780625)) (node (lf 1728595) (lf 101159298072624) (lf 1728595) (lf 1728595)) (node (lf 8657969249) (lf 6174670896) (lf 8657969249) (lf 8657969249))) (node (node (lf 9731940485) (lf 1135020366734786638) (lf 9731940485) (lf 9731940485)) (node (lf 61026184060971) (lf 1008926169741606964) (lf 61026184060971) (lf 61026184060971)) (node (lf 1126021967331803290) (lf 1062972121699680338) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522863)) (node (node (lf 10182836931263069331474) (lf 79172890689552) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 1135020364117442638) (lf 100617327796375) (lf 100617327796375)) (node (lf 1941613) (lf 7969822179145682452492) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 14698127515) (lf 7084369463003828371480) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 105013293121556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13872528070710259286072) (lf 1062939679261229092) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 963859940119330832))) (node (node (node (lf 11208351879) (lf 7516741684) (lf 11208351879) (lf 11208351879)) (node (lf 6778429477) (lf 819750797746552878) (lf 6778429477) (lf 6778429477)) (node (lf 16443449493) (lf 122607492431922) (lf 16443449493) (lf 16443449493)) (node (lf 3178761) (lf 101160439021624) (lf 3178761) (lf 3178761))) (node (node (lf 11745222791) (lf 1135026963804553306) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622097) (lf 927841586313281590) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827023) (lf 6272631650169745866760) (lf 1827023) (lf 1827023)) (lf 3473723)) (node (node (lf 5838921751) (lf 864770300809052176) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 1004384089891045384) (lf 66524279119897) (lf 66524279119897)) (node (lf 13577380161132323242064) (lf 765693303735009300) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313)) (node (node (lf 10478164982626875768844) (lf 8043744270026546003992) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736546106338197510) (lf 122606552743972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846119099) (lf 801734195516145706) (lf 16846119099) (lf 16846119099)) (lf 107212584681496))) (node (node (node (lf 1122439) (lf 107214598504502) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 8265105211006091182126) (lf 12416508041) (lf 12416508041)) (node (lf 9076798002144061571270) (lf 122607895183416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375385)) (node (node (lf 82209907429036952849055752) (lf 6715299469142098378768) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 837769598262853778) (lf 981886981401952314) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942183) (lf 828737103596027912) (lf 942183) (lf 942183)) (lf 3342661)) (node (node (lf 48932092846089) (lf 9298167898639304491024) (lf 48932092846089) (lf 48932092846089)) (node (lf 12550824107) (lf 1098953083654496264) (lf 12550824107) (lf 12550824107)) (node (lf 16443662547) (lf 8707691946493453205524) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 778263) (lf 7084333436405832597532) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 1098983323445657636) (lf 13893197963) (lf 13893197963)) (node (lf 1056891) (lf 1062942977796210730) (lf 1056891) (lf 1056891)) (lf 107212585238552))))) (node (node (node (node (node (lf 286725) (lf 107212853116956) (lf 286725) (lf 286725)) (node (lf 1319055) (lf 783712105122873372) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 860285396503117862) (lf 120410416439435) (lf 120410416439435)) (node (lf 1007727) (lf 97861903990832) (lf 1007727) (lf 1007727))) (node (node (lf 10268844169) (lf 1008913531397734458) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 981880384332185646) (lf 1351817) (lf 1351817)) (node (lf 1777753) (lf 1062972119954849848) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 79724123619464) (lf 8043465042451602014224) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579237) (lf 8043708263219759530048) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990851) (lf 666609713886167052) (lf 1990851) (lf 1990851)) (lf 3342663)) (node (node (lf 84628054252200188107194376) (lf 702645108243398680) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 860278797688422412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846315699) (lf 747687701318516772) (lf 16846315699) (lf 16846315699)) (lf 3359103))) (node (node (node (lf 1089541) (lf 878301994572759086) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 7896134290838605381660) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 860288695306485802) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958111) (lf 6174572592) (lf 1958111) (lf 1958111))) (node (node (lf 11476885643) (lf 1135012670153392192) (lf 11476885643) (lf 11476885643)) (node (lf 2885984269) (lf 981890277923356724) (lf 2885984269) (lf 2885984269)) (node (lf 51133398278219) (lf 122608834805830) (lf 51133398278219) (lf 51133398278219)) (lf 3162407)) (node (node (lf 14161240211) (lf 8043564121643404345360) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 963883577471844430) (lf 65424633258023) (lf 65424633258023)) (node (lf 7181262891) (lf 765688907835981836) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 1269787) (lf 783709906099617816) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 860277698713649172) (lf 1564859) (lf 1564859)) (node (lf 7986798647) (lf 90166127886372) (lf 7986798647) (lf 7986798647)) (lf 107212047810576))) (node (node (node (lf 11074183301) (lf 102265520603188) (lf 11074183301) (lf 11074183301)) (node (lf 15101075617) (lf 927837185984856110) (lf 15101075617) (lf 15101075617)) (node (lf 16309215443) (lf 122608834625584) (lf 16309215443) (lf 16309215443)) (node (lf 17248821441) (lf 1098997064119550000) (lf 17248821441) (lf 17248821441))) (node (node (lf 3154255887) (lf 117658683834454) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 8053981236) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 134155384815708) (lf 68725987057693) (lf 68725987057693)) (lf 3326259)) (node (node (lf 10268876947) (lf 819734304535265296) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 1008923971792142422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913375466) (lf 8707836057283482812428) (lf 16913375466) (lf 16913375466)) (lf 3539297)) (node (node (lf 14698373275) (lf 837753101628162072) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 1004421474092253204) (lf 1630403) (lf 1630403)) (node (lf 8389615707) (lf 1098968476817260580) (lf 8389615707) (lf 8389615707)) (lf 1008913528579162128))) (node (node (node (lf 13745036271623) (lf 13087211572) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540203047) (lf 837765195719196718) (lf 56628540203047) (lf 56628540203047)) (node (lf 16376332436) (lf 1004421476105519154) (lf 16376332436) (lf 16376332436)) (node (lf 3326217) (lf 945857082321141816) (lf 3326217) (lf 3326217))) (node (node (lf 26939175854093) (lf 1135030262339436640) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703057) (lf 1008906379606097974) (lf 7583703057) (lf 7583703057)) (node (lf 106390194929471084095537232) (lf 765686706665242632) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3408193)) (node (node (lf 12282159251) (lf 927820696129224720) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 122604673695752) (lf 12953526425) (lf 12953526425)) (node (lf 13577380161132188794928) (lf 801722100888240148) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3252619)) (node (node (lf 10805813389) (lf 981868289704280088) (lf 10805813389) (lf 10805813389)) (node (lf 963883583311200390) (lf 105014366863396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727329366109) (lf 972870983906361386) (lf 68727329366109) (lf 68727329366109)) (lf 864780748853870616)))) (node (node (node (node (lf 1138821) (lf 927848736091652124) (lf 1138821) (lf 1138821)) (node (lf 1269903) (lf 1008892084880834588) (lf 1269903) (lf 1269903)) (node (lf 1933514) (lf 105014501081126) (lf 1933514) (lf 1933514)) (node (lf 909407) (lf 1098976173398310960) (lf 909407) (lf 909407))) (node (node (lf 1138699) (lf 927847087293972544) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 95665565597742) (lf 3959808043) (lf 3959808043)) (node (lf 66526963769369) (lf 122609103093828) (lf 66526963769369) (lf 66526963769369)) (lf 3490077)) (node (node (lf 1204243) (lf 9297843639466133225488) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 8043744292016778559552) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315693637) (lf 8707529812508821061644) (lf 7315693637) (lf 7315693637)) (lf 3408207)) (node (node (lf 88520954912905) (lf 702645112269930520) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980123805) (lf 1004400582834143244) (lf 16980123805) (lf 16980123805)) (node (lf 68727329415221) (lf 765702101975515172) (lf 68727329415221) (lf 68727329415221)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 927837191689322542) (lf 4630585349) (lf 4630585349)) (node (lf 4362346513) (lf 927827293198991388) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092016033906830) (lf 1004411579963850794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8658067577) (lf 945864778902454320) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944059559947) (lf 981897979403911246) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315267621) (lf 1135012667535654964) (lf 7315267621) (lf 7315267621)) (node (lf 67626206978075) (lf 1004421477716131914) (lf 67626206978075) (lf 67626206978075)) (lf 3440941)) (node (node (lf 15944596496403) (lf 9297942718657935556624) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 981897975981359182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906726059) (lf 801717702841729036) (lf 15906726059) (lf 15906726059)) (lf 3440987)) (node (node (lf 3959644179) (lf 864774695634239512) (lf 3959644179) (lf 3959644179)) (node (lf 11806208975238511067168) (lf 860280997248581652) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577650871) (lf 801730898994544676) (lf 16577650871) (lf 16577650871)) (lf 878304191582781456))) (node (node (node (lf 2617319431) (lf 113262784528436) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 95665565106222) (lf 319523) (lf 319523)) (node (lf 16309182611) (lf 14966030384) (lf 16309182611) (lf 16309182611)) (node (lf 3219847) (lf 828760193340211250) (lf 3219847) (lf 3219847))) (node (node (lf 5301985295) (lf 1008926174237950042) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 7600923349557583544374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794719) (lf 630578717843881992) (lf 794719) (lf 794719)) (lf 3408183)) (node (node (lf 10268876933) (lf 8264979093723850162192) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813337) (lf 119854821408858) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449731119) (lf 6567779561946705330196) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 51129237069837) (lf 864774698855563288) (lf 51129237069837) (lf 51129237069837)) (node (lf 178125514752004) (lf 1098983322371915796) (lf 178125514752004) (lf 178125514752004)) (node (lf 16980599019) (lf 801731996492890150) (lf 16980599019) (lf 16980599019)) (lf 107212048367632))) (node (node (node (lf 1188963496839159814) (lf 927841589735833654) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 88859811120685952352403462) (lf 8043645202929371578414) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48934106488855) (lf 1098983324385181746) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490065) (lf 8707836081472738623544) (lf 3490065) (lf 3490065))) (node (node (lf 44531361882121) (lf 8053981251) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 864793391090106426) (lf 32439284441139) (lf 32439284441139)) (node (lf 140752589668568) (lf 828737101985349640) (lf 140752589668568) (lf 140752589668568)) (lf 3522881)) (node (node (lf 14429905047) (lf 963849492611383312) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 1004403881100640264) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852679251) (lf 81369229557780) (lf 7852679251) (lf 7852679251)) (lf 3449251)) (node (node (lf 270359) (lf 9298167903037351002136) (lf 270359) (lf 270359)) (node (lf 14497136776) (lf 122606553006116) (lf 14497136776) (lf 14497136776)) (node (lf 14020102025498824900700) (lf 6789203553321033809962) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 1564823) (lf 819740901605031964) (lf 1564823) (lf 1564823)) (node (lf 1933452) (lf 1062954526560845862) (lf 1933452) (lf 1933452)) (node (lf 2105583) (lf 101160438923312) (lf 2105583) (lf 2105583))) (node (node (lf 5033385995) (lf 981890282822516800) (lf 5033385995) (lf 5033385995)) (node (lf 837765199679471754) (lf 1008906378532012084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564384921) (lf 14966030404) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 5570453523) (lf 8264843985735028801552) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 8265123235300205346880) (lf 64325255864341) (lf 64325255864341)) (node (lf 6778560549) (lf 6789140486433576091660) (lf 6778560549) (lf 6778560549)) (lf 3539279)) (node (node (lf 119307280490633) (lf 6715398552731947221016) (lf 119307280490633) (lf 119307280490633)) (node (lf 138551351525532) (lf 122604942295052) (lf 138551351525532) (lf 138551351525532)) (node (lf 13724936103172250681444) (lf 801730896981262372) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939662403))) (node (node (node (lf 2483200005) (lf 1008913530592428078) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 981870488727535644) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192721) (lf 122606955757610) (lf 62128917192721) (lf 62128917192721)) (node (lf 8658034801) (lf 1098989367538040880) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946296333) (lf 113262784806990) (lf 1946296333) (lf 1946296333)) (node (lf 1351139264657915916) (lf 981902372551442484) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1126021967331868874) (lf 134155384815696) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408175)) (node (node (lf 29138736029701) (lf 963849490866274320) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107859607) (lf 1008919574282502222) (lf 101717107859607) (lf 101717107859607)) (node (lf 16846250155) (lf 972854491231944716) (lf 16846250155) (lf 16846250155)) (lf 3277149)) (node (node (lf 10537361555) (lf 1008889885857579032) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268019740704) (lf 1004400583371014164) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13872528070710259515448) (lf 7969822192339821985828) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878307490117713936))) (node (node (node (lf 9597689991) (lf 123158389325876) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 8043600166933097791534) (lf 1400995) (lf 1400995)) (node (lf 16443449555) (lf 860288695843356722) (lf 16443449555) (lf 16443449555)) (node (lf 3293443) (lf 97862709542962) (lf 3293443) (lf 3293443))) (node (node (lf 13892722831) (lf 119857707155546) (lf 13892722831) (lf 13892722831)) (node (lf 4362477615) (lf 864791192066850870) (lf 4362477615) (lf 4362477615)) (node (lf 1843423) (lf 6051198663690790535176) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 3691192343) (lf 7896071233846752313360) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 138546787582064) (lf 66524279136281) (lf 66524279136281)) (node (lf 131407344681134) (lf 8707601874500905631764) (lf 131407344681134) (lf 131407344681134)) (lf 3457393)) (node (node (lf 10478164982626875818004) (lf 8265069170114444247064) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 860280998322323492) (lf 1630279) (lf 1630279)) (node (lf 16846315707) (lf 1062940778772693030) (lf 16846315707) (lf 16846315707)) (lf 783715955561054232))) (node (node (node (lf 9731907719) (lf 100066497790006) (lf 9731907719) (lf 9731907719)) (node (lf 819750800901554310) (lf 9298023799943902789678) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215052822) (lf 1004411580903374904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 134148203970640) (lf 3277077) (lf 3277077))) (node (node (lf 82209907356971112272592904) (lf 5756068777307456864272) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 927843785873408058) (lf 133603213631667) (lf 133603213631667)) (node (lf 1153045214564909216) (lf 74772965097480) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227973)) (node (node (lf 31337759285257) (lf 981863891657768976) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909034) (lf 1004418174752014344) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7718199347) (lf 1098959680723877908) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 221199) (lf 783712100559470620) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 122606553104420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17249050861) (lf 8707691958588081111082) (lf 17249050861) (lf 17249050861)) (lf 89620399128600)))) (node (node (node (node (lf 1597579) (lf 1134996726765027356) (lf 1597579) (lf 1597579)) (node (lf 8191210140627507527822) (lf 7600923335263932383260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 1099000915765919782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056431) (lf 1062950674377408560) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 105564055928896) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 102262098051124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101272217) (lf 134148203995204) (lf 15101272217) (lf 15101272217)) (lf 3195173)) (node (node (lf 14161191059) (lf 6715398548333900709904) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 1008911877701107776) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 7449976939) (lf 9002749775282748817420) (lf 7449976939) (lf 7449976939)) (lf 3277139)) (node (node (lf 7969822190145161576596) (lf 7895990173451506008088) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516155) (lf 972882532268441612) (lf 516155) (lf 516155)) (node (lf 16913441010) (lf 909817289648767012) (lf 16913441010) (lf 16913441010)) (lf 878287698908119056))) (node (node (node (lf 10000343173) (lf 107214061633582) (lf 10000343173) (lf 10000343173)) (node (lf 12953329817) (lf 1134992876326748188) (lf 12953329817) (lf 12953329817)) (node (lf 63228026216531) (lf 105015708942384) (lf 63228026216531) (lf 63228026216531)) (node (lf 8657969217) (lf 129749620490288) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537279629) (lf 981902377450422358) (lf 10537279629) (lf 10537279629)) (node (lf 26941189316623) (lf 119854284357684) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956382669815962) (lf 1099000918718709842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 10182836929063844724740) (lf 7084369458605781860368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 8265123247394833252438) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389501035) (lf 8707691942095406694412) (lf 8389501035) (lf 8389501035)) (lf 3440993)) (node (node (lf 12550627475) (lf 8264961083723387158552) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 122605479165972) (lf 565315) (lf 565315)) (node (lf 13872528070710125068344) (lf 1098968476817063972) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 963877532305375248))) (node (node (node (lf 11208417415) (lf 13087146036) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 9297978763947629002798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16376332498) (lf 1004411580500721714) (lf 16376332498) (lf 16376332498)) (node (lf 3211529) (lf 1062950674377506872) (lf 3211529) (lf 3211529))) (node (node (lf 13892706439) (lf 123156241973344) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446959) (lf 8043744286519220420662) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843297) (lf 738665108900970504) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 10268893331) (lf 864770301345923088) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 860277697908342792) (lf 66524816023577) (lf 66524816023577)) (node (lf 13577380161132323242032) (lf 6567806583544469602324) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178869)) (node (node (lf 86322065875085) (lf 963853890657894424) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 860285396368900132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2072701) (lf 828755793683021866) (lf 2072701) (lf 2072701)) (lf 819744752580083736))) (node (node (node (lf 9731907717) (lf 864793393975787578) (lf 9731907717) (lf 9731907717)) (node (lf 1515687) (lf 963865985285799982) (lf 1515687) (lf 1515687)) (node (lf 8191327264458147414166) (lf 1004418177973239864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408153)) (node (node (lf 79724190736521) (lf 6862873421732043227152) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 1008908578629353530) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 84626873552489231146975240) (lf 79172891181072) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550824091) (lf 1099000913752653832) (lf 12550824091) (lf 12550824091)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515)) (lf 3441021)) (node (node (lf 516111) (lf 7600842270470639566876) (lf 516111) (lf 516111)) (node (lf 15772377291) (lf 1098968476817285156) (lf 15772377291) (lf 15772377291)) (node (lf 1056887) (lf 8707836073776157229098) (lf 1056887) (lf 1056887)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 155655) (lf 864780749122306076) (lf 155655) (lf 155655)) (node (lf 1564833) (lf 9297942725255005323292) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 1004400584578973734) (lf 129207314768011) (lf 129207314768011)) (node (lf 1007711) (lf 972875381952888880) (lf 1007711) (lf 1007711))) (node (node (lf 10268844169) (lf 102265521045562) (lf 10268844169) (lf 10268844169)) (node (lf 1515657) (lf 1008901981559586862) (lf 1515657) (lf 1515657)) (node (lf 66526963769431) (lf 1098983324787834936) (lf 66526963769431) (lf 66526963769431)) (lf 3391773)) (node (node (lf 87970662170764) (lf 8264825971336519286800) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339638579221) (lf 8265069192104676802624) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990819) (lf 6789068428839538032652) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953542813) (lf 105012756086796) (lf 12953542813) (lf 12953542813)) (node (lf 16309182643) (lf 8707610890496253411364) (lf 16309182643) (lf 16309182643)) (lf 3383707))) (node (node (node (lf 872488965) (lf 837765199141748782) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 8043708243428550230044) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 1004403883382341674) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1958079) (lf 129749620391984) (lf 1958079) (lf 1958079))) (node (node (lf 13624500363) (lf 1135014321366990912) (lf 13624500363) (lf 13624500363)) (node (lf 7315218469) (lf 1008911876090232884) (lf 7315218469) (lf 7315218469)) (node (lf 51133398278171) (lf 1062972120894373958) (lf 51133398278171) (lf 51133398278171)) (lf 3211559)) (node (node (lf 14161436819) (lf 8264925050528321617936) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 963883578008715342) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040960235) (lf 7969759128750899150860) (lf 16040960235) (lf 16040960235)) (lf 3277145)) (node (node (lf 1946378259) (lf 9297942723055982067736) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 1004392886789505044) (lf 1564855) (lf 1564855)) (node (lf 7986667575) (lf 1062939679261065252) (lf 7986667575) (lf 7986667575)) (lf 819744752043212816))) (node (node (node (lf 738671712145571973) (lf 105564055535668) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8265006124671490523280) (lf 981880382318608430) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14430134419) (lf 6375997488) (lf 14430134419) (lf 14430134419)) (node (lf 141304157438144) (lf 129749620588592) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 5301739535) (lf 117660831318102) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 138546787516468) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846489067610) (lf 1099008066416705644) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3391797)) (node (node (lf 10537312403) (lf 819734305072136208) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 117655798153302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1957999) (lf 9003074034455920082956) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1286173) (lf 7600923333064909127704) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 122605479362580) (lf 1663171) (lf 1663171)) (node (lf 8389615675) (lf 9003074047650059616292) (lf 8389615675) (lf 8389615675)) (lf 89619862257680))) (node (node (node (lf 9739988966106397196292) (lf 138549404860468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137479) (lf 837765196256067630) (lf 56628540137479) (lf 56628540137479)) (node (lf 1761367) (lf 122607492628530) (lf 1761367) (lf 1761367)) (node (lf 3375377) (lf 101161244426296) (lf 3375377) (lf 3375377))) (node (node (lf 26939175854089) (lf 1135030264486920288) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 1008906380142968886) (lf 62126769446929) (lf 62126769446929)) (node (lf 106390194929471084095537184) (lf 6789167505832317108232) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3440961)) (node (node (lf 14429642899) (lf 9298086833846011674640) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897432) (lf 860285394489851912) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990771) (lf 828743699055116308) (lf 1990771) (lf 1990771)) (lf 3375481)) (node (node (lf 10537312397) (lf 9298140881439586730008) (lf 10537312397) (lf 10537312397)) (node (lf 1777863) (lf 122606552907812) (lf 1777863) (lf 1777863)) (node (lf 14020102025499227619436) (lf 93464662769706) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 963859940924637212) (lf 1204357) (lf 1204357)) (node (lf 1564827) (lf 85769423585308) (lf 1564827) (lf 1564827)) (node (lf 1654924) (lf 122606687125542) (lf 1654924) (lf 1654924)) (node (lf 115457138689183988937637950) (lf 101159633616944) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1006739467) (lf 927848738507571264) (lf 1006739467) (lf 1006739467)) (node (lf 3154468875) (lf 1135002771931398190) (lf 3154468875) (lf 3154468875)) (node (lf 1549304248486510616) (lf 14965932100) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3522845)) (node (node (lf 1812111379) (lf 6420169578360718196752) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 8265105220901695832128) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315693605) (lf 9002677717688710758412) (lf 7315693605) (lf 7315693605)) (lf 3440975)) (node (node (lf 101715631349909) (lf 702645112806801432) (lf 101715631349909) (lf 101715631349909)) (node (lf 12886425756) (lf 860288693293219852) (lf 12886425756) (lf 12886425756)) (node (lf 68727597867109) (lf 7969759141945038684196) (lf 68727597867109) (lf 68727597867109)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 963877534318641198) (lf 1409392645) (lf 1409392645)) (node (lf 6509830161) (lf 963856089681149980) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 122606955659306) (lf 62128917192783) (lf 62128917192783)) (node (lf 8658067569) (lf 1062958370958917680) (lf 8658067569) (lf 8658067569))) (node (node (lf 1140957195) (lf 1008919577168183374) (lf 1140957195) (lf 1140957195)) (node (lf 7315267597) (lf 1008919572671742004) (lf 7315267597) (lf 7315267597)) (node (lf 104576584825608357357961242) (lf 122609103241290) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457325)) (node (node (lf 29138736029715) (lf 819734300642934800) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 981897976518230094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040943819) (lf 828739301008605196) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 3959644171) (lf 927825091356950552) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705568816) (lf 1004396185324437524) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 135805928128694) (lf 828752495953510436) (lf 135805928128694) (lf 135805928128694)) (lf 864770297587589136))) (node (node (node (lf 4764803079) (lf 119857706909748) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 1135002771930906670) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 129755190755376) (lf 133605361377491) (lf 133605361377491)) (node (lf 3227907) (lf 828760194145517618) (lf 3227907) (lf 3227907))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 7896071254737473241142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778331) (lf 6789032397843495747592) (lf 778331) (lf 778331)) (lf 3424567)) (node (node (lf 10537312389) (lf 837748703044780048) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136309) (lf 1135026961187209306) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040943823) (lf 6789140490831622602772) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 51129505521685) (lf 864774699392434200) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459221259480481796) (lf 1099000914557960212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980599003) (lf 91264028901414) (lf 16980599003) (lf 16980599003)) (lf 1134996725959720976))) (node (node (node (lf 1188963496839159812) (lf 963870386754863158) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12282355879) (lf 8265006131814288850990) (lf 12282355879) (lf 12282355879)) (node (lf 65426781003847) (lf 1099000916571226162) (lf 65426781003847) (lf 65426781003847)) (node (lf 3522833) (lf 9003074058645175894072) (lf 3522833) (lf 3522833))) (node (node (lf 44533509398541) (lf 13087211632) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 8043708259921224646714) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709958062240) (lf 74771354484744) (lf 123709958062240) (lf 123709958062240)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 963849493148254224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924949019) (lf 105012487815176) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852679219) (lf 972858889278455828) (lf 7852679219) (lf 7852679219)) (lf 3506553)) (node (node (lf 270351) (lf 83570937692184) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 945860936114782244) (lf 1663051) (lf 1663051)) (node (lf 16980599029) (lf 801734197529428010) (lf 16980599029) (lf 16980599029)) (lf 981891931351760920)))) (node (node (node (node (lf 1204359) (lf 89620667564060) (lf 1204359) (lf 1204359)) (node (lf 1826967) (lf 819740902141902876) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1062972118746890278) (lf 1695823) (lf 1695823)) (node (lf 2105567) (lf 945857082320945200) (lf 2105567) (lf 2105567))) (node (node (lf 5033517067) (lf 981891934036115520) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 100063074762804) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101272279) (lf 129755190755396) (lf 15101272279) (lf 15101272279)) (lf 3490079)) (node (node (lf 10134659219) (lf 702640714223419408) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 981890279399964736) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986798631) (lf 738667310071709708) (lf 7986798631) (lf 7986798631)) (lf 3211601)) (node (node (lf 119309428007061) (lf 6862972505321892069400) (lf 119309428007061) (lf 119309428007061)) (node (lf 16912957596) (lf 1004411577950584844) (lf 16912957596) (lf 16912957596)) (node (lf 13724918087124272316468) (lf 828752495148138532) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 734170311808974864))) (node (node (node (lf 4630683653) (lf 95668451278894) (lf 4630683653) (lf 4630683653)) (node (lf 12953329821) (lf 1008892085954936860) (lf 12953329821) (lf 12953329821)) (node (lf 1513271053890756686) (lf 1099000916034355242) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8658034785) (lf 115454224498736) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731940491) (lf 113260637388878) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 1008923970718318644) (lf 1433647) (lf 1433647)) (node (lf 999919527894007962) (lf 1004421478253002834) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457327)) (node (node (lf 83417800140907063963435012) (lf 1008885487811067920) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 9298167932724164952142) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772246187) (lf 1062926485121531916) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 10537361547) (lf 83570400329752) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 860288693830090772) (lf 12953526433) (lf 12953526433)) (node (lf 113643749955258445950812216) (lf 8707691955289546227748) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927831143100301328))) (node (node (node (lf 10134560903) (lf 7516618787) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 8264961095818015064110) (lf 1466531) (lf 1466531)) (node (lf 14564352149) (lf 1004403883919212594) (lf 14564352149) (lf 14564352149)) (node (lf 3326211) (lf 1062947375842721842) (lf 3326211) (lf 3326211))) (node (node (lf 11745222795) (lf 119854821228611) (lf 11745222795) (lf 11745222795)) (node (lf 3288719377) (lf 9298023804341949300790) (lf 3288719377) (lf 3288719377)) (node (lf 1827035) (lf 666607514862911496) (lf 1827035) (lf 1827035)) (lf 3391803)) (node (node (lf 5838675991) (lf 8043645186436697161744) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 122607895044152) (lf 35737953542169) (lf 35737953542169)) (node (lf 62129722499121) (lf 9002749779680795328532) (lf 62129722499121) (lf 62129722499121)) (lf 3482023)) (node (node (lf 10478164982626875817996) (lf 927825093638864920) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687948871) (lf 1004396186398179364) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250203) (lf 1098969576328527910) (lf 16846250203) (lf 16846250203)) (lf 878297595049787416))) (node (node (node (lf 10268778631) (lf 107214598438966) (lf 10268778631) (lf 10268778631)) (node (lf 12416508069) (lf 927837188266770478) (lf 12416508069) (lf 12416508069)) (node (lf 135804250415315) (lf 1004413779926663224) (lf 135804250415315) (lf 135804250415315)) (lf 3293461)) (node (node (lf 82209907429036952849072140) (lf 6420151563962208682000) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 963872582892437562) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 1062924286098276360) (lf 843877) (lf 843877)) (lf 3260741)) (node (node (lf 48929945329673) (lf 1008885488885170192) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 122604674056200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577896691) (lf 6789203541226405904404) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 778267) (lf 6715398554930970476572) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 1062954526426628132) (lf 14698537163) (lf 14698537163)) (node (lf 16980549869) (lf 9002839863767970807850) (lf 16980549869) (lf 16980549869)) (lf 107212585173016)))) (node (node (node (node (lf 1335443) (lf 95668450787374) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 8265006121918684200988) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 105014769352746) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056415) (lf 1098979471933243440) (lf 2056415) (lf 2056415))) (node (node (lf 13624254603) (lf 107215269527616) (lf 13624254603) (lf 13624254603)) (node (lf 3288686629) (lf 102262634922036) (lf 3288686629) (lf 3288686629)) (node (lf 1777817) (lf 134155384815684) (lf 1777817) (lf 1777817)) (lf 3260709)) (node (node (lf 12013723795) (lf 6862972500923845558288) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 105561170247744) (lf 1499191) (lf 1499191)) (node (lf 8255283307) (lf 765688905688498188) (lf 8255283307) (lf 8255283307)) (lf 3293523)) (node (node (lf 7969822186296669536392) (lf 8043564126041450856472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516151) (lf 1004421473555382284) (lf 516151) (lf 516151)) (node (lf 2023543) (lf 90165322580004) (lf 2023543) (lf 2023543)) (lf 783715955024183312))) (node (node (node (lf 11074084997) (lf 1135002774548742190) (lf 11074084997) (lf 11074084997)) (node (lf 15100813465) (lf 819750793317351470) (lf 15100813465) (lf 15100813465)) (node (lf 12470512451469747699730) (lf 122607894986800) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8657838145) (lf 134148203872304) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537246853) (lf 981902379597906006) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 119854821228596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 1062972122102333528) (lf 68725987057755) (lf 68725987057755)) (lf 3162419)) (node (node (lf 10182836931262867980292) (lf 7600878292670588829712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 981902374027870294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389533805) (lf 9002839847275296391180) (lf 8389533805) (lf 8389533805)) (lf 3473761)) (node (node (lf 14698111123) (lf 819738702581776408) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 1004411578487455764) (lf 581699) (lf 581699)) (node (lf 2056315) (lf 1062939679261327396) (lf 2056315) (lf 2056315)) (lf 981874338628845584))) (node (node (node (lf 13356032135) (lf 8053489699) (lf 13356032135) (lf 13356032135)) (node (lf 11074289796) (lf 7084387489496965791790) (lf 11074289796) (lf 11074289796)) (node (lf 14497235092) (lf 1004413779524010034) (lf 14497235092) (lf 14497235092)) (node (lf 3227913) (lf 891813886658396216) (lf 3227913) (lf 3227913))) (node (node (lf 13892968591) (lf 123158389456992) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688721) (lf 963870383332311094) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555800657) (lf 6789140484234552836104) (lf 53332555800657) (lf 53332555800657)) (lf 3522875)) (node (node (lf 10268893319) (lf 7896134284241535614992) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 1004392885984198664) (lf 12953526455) (lf 12953526455)) (node (lf 13577312605488510795824) (lf 6789167512429386874900) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3277173)) (node (node (lf 10537361557) (lf 963853891194765336) (lf 10537361557) (lf 10537361557)) (node (lf 14430101703) (lf 1004400584444756004) (lf 14430101703) (lf 14430101703)) (node (lf 68727732084845) (lf 93463052156970) (lf 68727732084845) (lf 68727732084845)) (lf 878301993096364056))) (node (node (node (lf 10268778629) (lf 878307492936286266) (lf 10268778629) (lf 10268778629)) (node (lf 1368201) (lf 963865985822670894) (lf 1368201) (lf 1368201)) (node (lf 9076798002144061571222) (lf 972882535221231672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 88520417976457) (lf 7084234350616960499728) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 1008908579166224442) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990891) (lf 1098953083654373384) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 84628054252200188107210772) (lf 1134986279256981520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856947) (lf 860268902083624972) (lf 16845856947) (lf 16845856947)) (node (lf 16577880275) (lf 1098959680724140052) (lf 16577880275) (lf 16577880275)) (lf 3473789)) (node (node (lf 86441664369572614215221262) (lf 8043564128240474112028) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 1099000915631702052) (lf 14698504331) (lf 14698504331)) (node (lf 1056879) (lf 9003074050948594499626) (lf 1056879) (lf 1056879)) (lf 783715955829489692))))))
set_option maxRecDepth 524288 in
private def p27238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a40ea87790b8e17a439c87870daa0c3c1bb4373873a0dca1bbc39d06ed0de61ce8378895f133c257447389a211ca23ac4d108e9106e269841a883f134c20f43f587820fd2220c3c30881139e26684e689cb13342724f4184623d02669c4d719a50eee12283ba9e3b136478e4f3384aa3cca77fc22f1dfd3b2e31f8eca9e0709047814ef58b0e3bd2758c3bd1d613abe12b8eae9d8b0e747624ebb877e3aea768c4d71da10b361d482cc85a70ea4169442d89b610b214ac25505290a6612a8298852f095414b44b589ae12d2204c3c708113a2e12b8e8a884f136c213442589b61092215c4db08550d061d38340868b0e9c1a24347874e0d1a1c2c3a5070909d612982748537095414d42fb84ae0bea17fc25705fd114e1e4845289071364241448189b2120223fc4d908fd0cfe1d3833e86870e9c1a1430384ae0c0a17ec25705f90c0612b8300853b095414e43e5878a0f9223dc4d908f511f626c847c897b135c25e44b989ae12e225bc4d7096d12ee26b84ba89df135427744ed89aa13b2279c4d509e53d161e28f449e5b09547964ead89b23ab2760c2571d8106361d3818c89e313542784f699d5a0634223844506013d9e05e8f029ecb1334273873b0ef61a1c1ce81a91d56075c06180ab02013d8e6d18d4b02ee33727b0c17f1ebf1cf433fc76d0cfd3d760a5819a9eb700dc1e94f59827e3d5e78783d29eab1b44392c7430e491b3e3b686ce9ea7127c0cf4f5181a63d3e11d81089e9b165c1e98f4b8df21d827a4c11107a13d1e33b87609e8b017c1f24f4381b6035c0114f41899a18fc273468f8dde1a3a79bc2311e6d3cfe11d819889d713342754f3d874e058419f4f3b8e7a1dae3b6876a9e73184c30d85f887a30ef401b813d1e1e0f4279bc4cd0c7e139c79acecf07653cce1e385370a113cc6100820b033113c6250823f09e10bbe12782ee9e5f08cc0cc46638e6e198a383c23b03411ace38386b29e5b14dc053829a9e5718b42c885e885a30ea41684f29859a3c9e2a885089a7725e405a8a389a17342c0bd81771a0d342e69d81751a150eee32283ba9e4b3c9467680ed1a5d3c9607780f1199d3c8e6b38ced02ee3862673cce71abe05dc6f94f2186963c847918a9306ba2a62791c35106aa2aaa790c34b137226a41a989ac9e3f01140a84f1d82c611fa78dc3a50af215f41c243cf80660f3a78cc2010416066a12fc25104bd3c5e2bd845e8df31cdc37c4f158402082c0d046778e6e19da12fc04304bd3c4e2fb859c9e230ef40e88eb11d7a3c3e37d86798dc219e2786c2390c3e18442794f0b8c8a13ca784c73f0eae1d542b14f078a960e8416f80c5057d3c163bc877b0ea53c0e06981069e03152c29f85609dff133431d843509d13bf61de83cf8a1a0f3a77dc10b0ce13be61e284db09b20f9277bc2431db513d632284f48d7f05dc09e410b8ee61afa082c10b040a041227ac4d5048a13d2738c23b1b7b035408141a38346144c2878e70834736ec2858dbc833f067c10181a29deb049c229432d873e0cb2779c65d0de53b2e1cd8eca9de300b41e74eef80463a4c17b83429ddb1b8c775c7870d653ba6103821902053b9e39d8ee58ef61a1a771c16303413b862468ea09dbf158c2e6c7070e15172e2e685cb0a113b761208edb81a6042276cc52f0aa93b5e1d183ba9dab07d407b4ed3835612c2214c4db01be10a2768c5d3089212e2767c6eb0e831d0c3a04ecd84820422765c23107693b26020811700453b1e0b0823d06c20682762c5c903620dda761c4d7074a176c3144ec18b0e049c17f4ebf81a609040804ebd861e044409f4ebb8a32014c1ee4eb980d21a7634e865d8eea197275bc64b0de10f2e1de83ca9d6b17942cc43d3877a0f4a759c38104391d363b2874c8ca7194c3af8598831b16b40b68342830f06340c3821c9d63144401b83d29d5f16142ed83009d5b16b40b6847e9d5708940ff84e70d221e1c39c4ea9827e1a7c33ac74f0ce93a9e2dd8ea58d021d0c3b74ea3840a080c168862106893a861cf81550b460cbc2dd86cb0f0e1d9a669c5cf0971332e66582ad0556334a665cccb055e338a74fc09d01813a7626a84f49d33045c10e818902a1046628485550af218a2002c00500063a6208bc119022e0872214c55308510b3e1d482ce9d37136c2a9842c9d07095c7414e998ade0bba355c4db0851196632c86aa8e3b1aa4381c7370e051c2630785630f0a1c1e3c387508dfb1dcc383464b8c961bf2326c64d0e111bfe329871c8c9b193437f46a78eea1a9a165c3a905951a963b986a49d2f094412f4e958e7e19ae3ab866a82d7059c0b580229d2705a40b280229d23057c0ae80229d1f173c0dd84b883fb07f40fa85c706f217ac746c6d50f0e1dda1d9c39b07653a2e08d82fe9d1301cc03e802281e702d4079434b86963a241ad834f13753a261a58ad5069a273a1a5c35906960d5c4e04de99a52347c1588de89a530ab4155829f1a513a1e6898da70552362268ccdc31b460abc68c4e859b8e36a41578d1c9d07046c2be82fe9d03094c17a82749cfb39f444f87b505be20aa73ece7d10720b6c3e44e7f86ae0d643fd4e7d85ba0b9c3d046198c32185c73dc05b00ba087273cc6170c22071425c43cd877a0f32013ce791cf6009c0158d029cf739e466a8031199139e6014802f006a332a73bc2310761) (q (ReplayFast.packedGroup 6 0x3e02508cac5142240647fa842f1566022406a810904822aac1718fc494232b1450882e315563ef480c82411dae3fd41c482d9149a034c0848f0304f602dc55cc2cb05a2154414d4a118c7628441128ff515722aac1c78fab1f22174437484c10eaa2afc7f28ab30a92158a55cca111fea3ef411290190712400c1208a9f13723b5c1a4835f1532055471d84c1157e406c2448ab90112110c084820d19a5406e31d84eb0e7a1ce433f8eeb03063e8c03181089f7b3fd43218aab05c63ef280ccff52032401456145ff8c8217fa80cc93b158a28441728435016a3884699825f1b3e405e28a90158072404e1e5825d0d461bea07dc0fb1d2a13aa808c2e5018a0a3407b8f07201f3bac3334fbd9fea18ec30a85f50be6190c7de500d810a08ec7fe900b84260662804c3b11efe060a803c0cd083d40163208faca00313147ca4ff5959228447fa8ac3073240045625003847a0d9476b5001898a3e5449d8241200210bc5598fdd81123f72800c4c51f2a24ec29f8631044a0fcc39d873f0ebe1d542f586050ac20b645268fff81123b720d3c1a703a93e56112843505ca02d477f8f950e7e07d433580f69ffb02147fdc23b02013fe621a82e71f213fde0b083429feb3f841cc4f8d8a923e327f9cd171a4a0a7c6994ff185b603147d0c3b31f4203da17cc5d505f13fbe068810885f306f417c83849fd7152c16e8fea9fdb3b041c24feb9f561d6c2b04fe98d1219fc0bf4fe78e521a127f2c3f71fc7071425d4fe1893613d23c1c5eb0d1f1a3c3c14fdf811204127eec0d502113f6e0d885c906f13f662cd85f89faf05841a24fd5810e3d3a7e9c299070937261538dc89fa30fa40844fcf9eda0fca76aced503ad3f060dd84ba9f7b28445558fab0dd61a343898741044a3ef47c884eb0982121455f84650256105420680ab07de0fdc0e98ab303ea152420e4fbd94222aac7d586eb0d1a10d4217893b15663f0406a86ab07ee3ef27e6c20d02053f2e24d84ee9f9306ac26185c509613f1e37087809f8b28445558fab0dd61a342178ab31f82130455f85cf07ee12ec0e2838e9f83284455582231e6e0e3c2e88fc1034a06ac55f8fc387ee12ea7e0c48503ae0754055812b1f8139c60438e709f8310547dfc5f708c93e561128f949f7b130455f4fbb8466052c0f44f87959218bc1c8853f0bb6158425d85491f0d3ee605e82351f4d02a61fd80a89f6f0fdc2144f7d8b8e1e242a5828d0ea23bac36a8f7d057d07f62e385eb03fa1ddc77582be9f6b08e42794fb38eb2158a7d8c3f71f5f07142ed84ba9f5b126c27645ff848a13ca2b2c37905160b3a2afc5650bfe157a7d5c2231f5318f41d94fa781aa041a7d2c53b08253e8e06180d3149a152c14682be9f4319b43754f9f89b2110c7474f9d81a60b3a7cdc63f07653e660558f9787de104a7caceff1f273b9c0eb4f918c7e0ecc7c7cecf07e53e36063841c9f173de42b14f898352075a7c3c3f715653e162e784ba8eb71bb43ad4f839dca19f27c0c24309e53de67bc84ea9eff1a043754f7d83ea0de27bdc3f31ef31d043ac4f778aa60b3a7bac54d05813ca679485629ee719ac3454f718dfe1bda782cf050bd53dbe10981a09edb17ac7b5c75f0e750eee1d183ba9ed338746ee82a91a5d015e34c873880ab015402b821c8cab195434a4f67847a3b5a7b2c1ff0e913d3607b85611e5319bc3ad4f118a223d32785c49f1eb93c0605c80229de30f7c2404eef9b3214446d44ee1999a33dc1548ce49da73a7c06080d705953af63aa85609d6b1b7c3a24eab85160de2751c1270b0e0c02750c5e90a1617aa73bc2251ec91e461d38f688f1f0e9c777478d899a3aaa3c5c3a91e511afe01486be8f1318bc780478786aa3a823bdc50b1d691de61aa8ee081e708840794775846e3d9a3b9c4d51e151db612985ca8ecb0ef47784757806e3c423a1c4cf1da51cde1038ea289d300dc75e43b587360ed215fc3a1057d0fce26684e887bb0efc1ee432f873e0cba135c24d04d509a6126826884db093413642c187420b021e0c3c107e50cae1cf832a86530e7c1944375873a0dd212ec24b04b90bc612782f08e5f0e6c73b43b187360ec21d7c39b075d0eb61cd83ac8ddf00dc1e6443f878610fa1edc3bf07b512c626784b0883b134c20e46918dde1a42376c6ef0dd91b7e37786de8da71bbc36946bb8dde1aea358c6ef0d6119be377866e83ff1d0c0ff468d8e861a32389c7430e251b863a1872e8cdb1d0c33646818e861a02004c6e100111a8e37086a28ccb1b8433246c58dc21b1232ac7370ca91c7e39b871e8eab1d5c3aa47118eae1c4235bc7570d6d1abe3ab86ae8d931db436447238eda1c8a3afc77b0ef11cae3bd872a8daf1dec36b46c78ef61b1a34cc7870d31195e3c386568e531e1c39447218f0e1c82385c7870e151b563c386d48d971e1c365474f8e9e1d7a39ac74f0e691c9e3a7872683671d940d947198eca1c6238bc7750e2d13f63b984fc8c931dcc324471b8ee61c6a307c78d0c1d1e163c8860e8e971e2430747498f1e183a3a3c78b0c1d1a663c2860e89fb1d1c27e46978e9613f234ac74909f907fe34b81fe8d271a540ff46918d3207fa341c69303fd195e34881fe83671a0c0d940098cae002232ac6550011194632880088c9f193c00446498c920022343c225099a13a439d877b0d0e) (ReplayFast.packedGroup 6 0xb9429f80f5097e28d42ed81c51f6e173207ac53f05ca10d43188eff1eda1cfc3028ebc81e7056411280f312fa03d4495865115921e2639f87550d170b643c4465192561314217896505b214fc328892b0a9618c4343c5eb0efe1d542ae46518b8a3ec44ba40f592fa131411286310bba14fc07a8965085e2b2439d875f0bd616fc2e28975038a12ec73983fd0a8903d67db842912ea0fbc2e287431f8e17aa079d001098a08940ac80b3163e03cc564873b0e7e3b9433580b51daa076c0eb903b025604cc0d580f513de2d340318365200639e40cf8e6708aa0c5473a40f388622ce407985c50ca10aee0208e9e81e710c459c84c5044a03cc15d8a8d0d0e03141d0843116720d7c7d88b4d15d210c459c84c5044a133434586850e5302d40eb468b8e52195c257815302aa056c21d89ef168e127c1ef847c857702d415d40f3898a089431880b505762a341d080c505ae03cc343c1ab0ca33ec45a644b180820302079c0b5044a13340eb86850d163b9432b866b0e76054c07984e700c605cc24281a113dd0aee7db8429169a0fbc0d587431fce075a0acc631016605644ae8b1f15da288c21a84c50d0d056631885dd02b228ec48c8a1b0b8e0aec25f8a350962281450d82df086a3df2258c22f086a286c0598fb7145a031c2a4865106920d7c50b82ed096207cc0d290411da213ac24283b92006263c2448a3108861c9e2ce845c89630e7426683770dba1b5c3a0874b09d6167c24284b08ca33edc5168549018e286c1ce822f086a13340598ed70c2618442478a1705da40f439c84eb090a12c40d284b90976110c1f78a31083a169c50844b1873a0ddc36e871303fe107c0a9815b07aa1204518448f9dae185430990388577171c29f8f6c82b318c426680b3044a13140ac897d12a20e740d485c70d0e10bc4b282bb1256152c2478651128e0bb41bb86dd0dae1d04346874b09ce07542cf84b08ca308942668361121604cc0ea86851dca1a6439d859f09ce1214244896f02da3bc2247c1a9073a08942668ed70c261854247894705da0ddc36e86d70e821a343a584e703aa12c62d38485026625bc48581631de1123e0d48225099a123c39c868509ce0754242812b026640a4485448f83521ca482380c30d560fbc1fb874312e90aee21481a707de0fdc145897506f2410c2584159898a089431884cd0166400447688e916020e740d485c70d0e10c459c82bb208a2a34062904b06be2ba417683770dba1d0434681ff09ce04c40eb815902aa056c05680b1091e1c9c328504b9602171c0d484c5044a18c426680b31dae184c82487390d0a1ddc27381d50bd21214095858b062a0c3c2308ea31c01412636a904706ee0bb45745047873a1b5432b837702a60bac1a15045835210a40d383ef07ee0a2c5a683790e86410e37086dc857706a41ce80ef01d2075c34286d50cae0ddc1bc815305d60bb41458ae9034e2a3415d869906be167c1a150418e7a1ce436786d5207a0ca41ba861d04c20a2c166503f841a12ea81ec6d50e160ddc20e81a507de12ea81bc26f059a0b2c3109036a07707d407281d6a07309bc168903784260d122e6ca2d0976031c2a483ef0b993dde17e82fb02463b420d3c0df1eed04c609881a69dab02d476a50358a96158a7e8cfd1085536f605e8dbca067029c14c5031807a0154011502f841a04227e1c5cf1f8540b61fb849b09de13b41008611097540ae1f08022a05305840ce4f9184623e427f1c299052a14dc7f150279e5a1032395c72b0e7540961d981d70d1a1baa811c0c701ed4086390873909d5407e0da81b700450cee19d82fe8d2719ac34945cd8ac2173420e4fa38c1215827afc4eb1ebe061235dc54b018a1c54385866f0d761d447d1501d8a96031439c873f1dd619ac3aa8fa39e0e3e8c07b501b8b5218a2808c54d083916062c086289f4f153415f4fa581563e927d1c2a90ac101160228e969f0f1bac7bcc74109d53aae062854b1e99349631983b285b7031416d80f69593131431883f2958b06a42e38378958714b414b4abf85563492559c3b30bd62aae3af86e4953f05240a1802295333d0c10e4a4d81ba036425b844b004528463898748937319047da493b8c8a400a430c2390ee502ce0598a110acb08e47e5455f818607d42b240b3958a2b0c4308a1101660e34555823105c63ea43718eeb07162a7c2af8235017a3e8c04481028abf24ec5628ac314222184059838d155608c41718fa90dc61b54375866d07162a7c2af80ab202203dc52680c303ea031c55988650aa62afc16785c91d55157e5628ac310c22844059838d155608c41718fa90dd21d5420a853b0abd21962e7886383763f0a430ca11086a10bc49d8fb91565217e05e8fa6816702cc50883dd817a3f7a0d6cf790ac102ce5648ac51586284449d822f01662aac7fc82e7097e3ea455f86e903761d547c340b394222194430886310be0e1c11b8a9f0a7e0b942e38f7d149a3db425f8abf03763f947fa90031dae26e41af8a99015e3edc55940af82aa0e74172822f0c7613342a480c71e9a158405980af0eb21d44336871303fe1a6407c841f035a169c2d2806500121c141ee501989d63d7c0c14ff58c22185425d84b91e5a112c7a182ce9fcb02fc0a781e89edb18ec7b68efe9f8b0fbc20e4fbd816a4042508cff5203228445618f038c82))) (q (q (ReplayFast.packedGroup 6 0x5b4240453d886a181219ac4e703fb3dac2f440af90c202ba0d7c4d1073a169c176832d02bb1b4c3c2412f88a6118a057c0af12f225f41c3812f0f9a1f2c1d189510a7a14fc0d784bf12ea06ec7f2815d12563df4217896507ee218c20784b70c3a02e4225902b084905760dd8fe509ae1f343e5815d0d623d0c19a821d02b21aea0d7c53f12a218c40d7892b0a960a340fe41af8c6225442e3853f0bd61dfc3aa87770daa05740d7856103d615241bc89650516069a29ec9510b8e04bc3e687cb074602cc29f82d912560d941af890b128e08ac176815d035e12fc4ba8f7703763f9435d8147089607a425b840b1cad06be3188fce82bb10bc3b98964825f1f343e580b31dae0e1c308861712a214fc097815d097e25d44318965085e06ec7be8fe51fea24aa0aec9510b8e18c43e580b31c8e17ac70d815d0f0235c43a0814b121608ac1a684e7128e1214244879112dd04be1c389510b8e14fc76b86310f9a1f2c16c892b091e251c176812f0daa1ddc2f584bf143625d2097c9510f9a1f2c762837712ea069429e40af825e06bc2af80af070e1b6a469cf4305a11b6e2af862f15fe171c29f82e515fe0d241d180b306ca0d7c4f58ae705da055436d8b4b1eee382c46a81bb11a5235657f8a89051a2b0c6ed48d39fca0b9447188e10c0a1ac435d46db85ca2bfc0d88ec50b4a1b6436d8a890d9e1d543028fa3065902be25f8387015e0d940dd8ed1086a0b9429f86b106023f9405988d30a7e0b9421a822f0c5e0e8c2ee835f11aa1aec46b89c514ce4074275848509122bdc304c6090886186c25c48d785ca10d47be8a5b05da381246ac50310f222242a282ed1c15234e1e483c7096d1ac60dd8147089607a446a84b6815f14fc17284350d622bec7be8a8506ca2bec46988d7086a27941af8ae3015e1dcc59743359e86135c10e8e93066a34ec30e82d08d77135c7a1821d0d7618742a88d3b00460a6c02e82ca8d770b3c1688f2d04e212dc221816e8abf06bc76b83870abe23844718aff05ca171c4768f7d15121aec4f5814b02b2293624f819c9473037c16846bb870e123c35d48ed95fe10cc3028b351512285c2d281b116951aee57f80b311da2b9a302c4330ee62cd22d2c28d1e0e163630283788abf3b5c30a8611070e18bc1178435097e0b9429f86bb0b8e3df42d2858d0abe06ec25d8fbb11ab102c71e455f829608bc54288d911aa05640ce8199090a018c27587390e7e1b54335855f01f1169617285a48d770b94308888911162bec0dd886309763f9457a83ef1fea031c2a4841d0d76299a2d2c3871dae02cc7be85a511da2b8c52d887b10f2286e0dd853c91db0d341768e0105f60bf4760814711d315f423145a59dae18443098387091e20ec41e8a8503763b4469d84b91fca3a4c2258a1a8b1b1fe43fd89c513ca3df40dd89a50a7b3f947fa42b385be40d20d7c0f5035e18bc1c38aff05ca14fc2e385eb0eee1b541af8aff01662b9c1768ec51c123ddc5a541af8c5e02cc1c38aff05ca14fc2e38e1b1c8e17ac3bb8eeb02ba35c40a589eb069a2b9c2478a89051a3c1a0aec315060e3924704857d1e2504be09789ef093e23ac477815902960d940ce41598416057c0ae8fbb1fca3c02097cb510c6202cc0ac848514723b5c1c38349160204bc25f8b4d03760acc7f2861d035e14f41af8ae88a7b08bc24284eb0e7a1b3c0aa82ed065a169c2498b46835f23bc475843116720fdc52686aa825f171c1a4822f0c6223a447680b309ce1cf439c873b06be19fc36786d50ebe2ba42f58ea10bd20554176832d0a7a16340bf818306ee1694014812f00ca06bc32a4a39845e18c426686130c220acc5a684bf0b8a139c39e87390e7619fc3af85e914720e1c5804a398daa06c4762830905da0c3c574817f03f20d7c824415996a208bc31888ef11d602cc0ac84bf169a06ec7f282b30c3618442ed85d71dae2c041a48609168e055c2448e41147213ac39e86cf06be2ba41768e4f8b4e0cb251cc431147139065808a8d052e0b5c1468de48c13110c25b847f07fe05aa159c1bb045e218c25d84b916720fbc21d84430862031c5a38157091213ac39e87390e461c2c2398609083905665a882b31dae0e1c1af8b0101662ba417681591c12395416b8431151a28e659c877388523cb40d342b396a2185c1dc88eb070e0acc3c88b470912390416b848f15190ace58080b315d20d341768e4f02b33b0417e857d08b903ce079815914461dcc51c415981e605644bc877312b905660798159056639d67e58b1c9a770ffc576c1c3097528d600b8150942f0fdc50b4a319f06074a516c62f044214fc05a8f4c94370c041a14783837e0872337c68d03a90ace15984c304421dcc5a587831f620b942ed81c5166a12ec21980c70a920fbc20e87151a7619bc07b4a178c221854508c4bb0e87083435542b385660b9471d46b18b8e171457d448f86be123a159c2b30f051a1e34781d6856710cc3b98b35056617147d88b4a85671dcc1728433166a18bc1598a890a9614fc34342b3834e10a47db8d3b05160fbc5a5853f0e860acc35887308f0717741cb46518d1a1b72302c6d70d6917360d485c70f06075a0acc0f3163e1dcc5a840f38c6205640798a3b123210d411785cd140a031416f86bb01ea12fc51a85db038a3ec425d8a2d07de40422e6c4350c62) (ReplayFast.packedGroup 6 0x2d9e5b38a4d04f22f945bcd06f18812d9e52683a704fa09fc13c909d208a14546318b6b16f23a0c5b383052025318e8228515074e29341d4827904fe427413a804904fa0f4c37d86650d4601ac12e9081190e423c22d817b060a318a643cc87060a31b2822c3a7149a0ea413c827f213a09d40248b5d17f6426c849904500d1426e1d38a4d075209d400b800b04fa09fc0f3909aa13b00e40168b5ca1370854103815108b60682837c29f20de30a284cc30521022eca84bc30721022f725f7c11102262f741818beea12b0c4c12e509397b203ac5c05091805a0f4c7798068a11f09f461e827917c2309614f906f184931e61d383a904fa09fc5b5827917c200e428a8c3d04ea01245db8c790d420974185908118a931e6331806901e231e2837c3a5074e0ea48378294a11b1b3c341508b82ae3e0c844cea502fd421e027806a8d3b00d40ba869ca10b13fc2ce5083809e05d40355081874a0e9c1d482fb002e09d283fc525078141f6015802917493de67bc86d0a0f71bfc38050798ca61a7a83bc513061a09724b5c48b091a25aa4b7c96f121612244bc507589a603340ff507391f60d4c47f507180be09d2837c01504e941b60bd806aa0d3025c29283f4a0c71b44340817e86070e941d381270b0e0c0a60ccb1f06aa2b4a602c3a5075230225e8c3a507522b0a5b0c1e7071d29365b08a4d180a2f42606c57d05f9301612f83a5040e083c1d1906897531d3c5c2c56f0b312d86526804517a129368318c05149a0c3460c830b17520e941d1838f0722079c2fb8b84949b3034526828716c200ac28a9012a0d307a41c74c09813a0a52526cc09042a081c5268c0904b241a40ca8288a0d716c40595069842a081c833c08b034141962ba8115087d302660483a707463c82831c3a5074e0e8c17e82fb0c0a15f40868ba918320c5c01a851304ba1a8433b813d02e20d9c7908c08982b1d3c34f4b85982a0ac45c250618bba071c1c9505f8cea1a7c12e505d8ade165a82dc5f70721416634f90578e9e165a7fac48b1fe941561ce85c70d31414e36586e2a0a318f411682e71f41161612a8253059916062c28580a09f166c793504d840a1aaa808c0cd2021412e0b1819a83fb12fc2e28631044a07f456448d5845e031c46a84eaa09300ac28983130d3b01ac34e825ca08f0134016806b208b3bcc1e64ea78b42055c31b822b1d4e05fa821c1c50bb612e219ac6310669410606780d1004540f611f903b8c8213ca81ac631097e0fca815c2391d3940a61218e9ca047185430c82d0a03b08bc2189022a033169c0ad832ea00313140eb4ff582ae16842394fe98d9e1b627f3c6d70e953b2604e82551d913f962d183550b693e4e11281ab09823e4c2734651844a1942092c35502493f6e1aa81550b460cba6a2cd451a5e0ab468a4d4585620abc6cb4d3d9a7a0aac6db4aef8b8e17145774d199a32351415882ad1a69351672182ab1a8917b629f85ec9f9f05b42414991897e26427dbc22b03053e0e2d085b6824b05547854121824a048410e4f4d888611ea785c6370456123480c4ed5845218cc1ab83b09ceb06ec5a5c3fd09752bfe4f984bf13c9056611981591e150cee740833a95ef3f940da80228b1b18ec29f85c5097e17aa29eced50a7a10d47db89b91f4616341c5886512ea02cc57b838d12b92bde4a8863b05c608c41d98e950dc624ac36a855308521aec796894704de0b4a29ec38b13723edc76a89790a7a26e47db8fa310ca2d2c57f81b11daa2bdc4bc458d9daa26e47db8fa310ca037c73a82d90a9616341c58f828b1b030c4ba8f4d051a17240d8858d057d3b564dc8fb71f4625f44328b4d1daa26e45a8822f151a0b5c1c58b011d2a0e3458f4fb79f723eda7e3c0bd02093ede4dc83dd1f473e8c5a8897d08622ce27d1cfa3086a10cc59a4fa392f210bc4b24f9b8aa6037c2154f83886a2bfc5a581b115ed3db61528bd8836f0a9466e40a9836e03640544f4d87162542727c15b1c9d3c061468fda9ddb003474b4ed587161dca75ec1e3022d39e61bc8e7907653a5614685c903623e6c1bc8e798dae1b9272ac09d1ca939d654484351255395e04481089cab14b414c4e419dda0afa58cc299014202740834afb84623e6a57bcaff151216962e485a48ca306a42e484c106f219440eb4af58b9e0fdc25a840d0892150c2844ae3818e08842188ac915333a5407b4a3982b6169c0ff86d10659286e0a2814d00451a4e34980f68d0b00ec06040e7888611fa072c1a9073a088407381d301ca03ac341867f02f9039e34486850cfe195c073817c91db013413548d78aa628e236dc2cb04260d1a358c535053518260ea81f302f903ee2e285ea81eb3fa40ed40f3861a33e2057c0f3015e2c7c450895d11461b6c1d281b901f618241b381591f7602ac73a88d70a7e0b947f2862f1142228c11780f51d5612fc5398b1909ae1ac454c460981f60d8c30448d7886a39d2304c6db12ba06e47f2860881f7257436d82e503723f9431780fb0c1318244e740fb9142228c0a581591f7606740cc80ab090a12740318b1d045e10d407d46099cea089c317843501ea12fc58c8fb10bb612ec3048b0b07de13ac063854911ab10743c8c7110e7d06d60da814703d11b6e2ee83908c13228445184850912182458946bb85da3b120d7c15b035d181608d82fa8abf)) (q (ReplayFast.packedGroup 6 0xf4a83ac3a120e9408e06d902285b708b416d4ff9845e3fe23bcc6370ef13aa60b48ea8979305845e44d2584463492564c22515910f3e1de83ce8e5f18fc3974e8f89ae3a3a876c201041a041a875c391073206e60dc8384a1d314441e950e787f60364213455f8b5a157a872c5a30659438e04e8099059d43861f98791083d437e22190dd837612e286dc23909dd3d761198f5ca1af174c86b50d98416080c0f450d78376435622784b8a1a714bc20450d18a4e1422754c2730689396611a80d1043935fe0888ea89af335e418583171cb135e66bf830d1af1433e26d80d504391fb626084e68fd71fac3f68508a19b088c116822911e942c624390b09193232424488e0a19708c411489eaa19343242608a21085e2872864cb05085e2c5a18dc2ed0635431e2a78508a18b0b7c062843515323bfa812c2250c7e4092861c53f0c5e1582860c2e31f5542fe06384330a92107a85ec09d053542ee30a861d0bf13b160d48637044a1304273873d0e721cec3b586d51dca16f4762830f03a91e0e26b87829b7b08d46de4c218a9230820ebc1ab03ad42e64af842f12d942de11281d4a16b08bc218903483af08940eb50b386a60d444f550b18c6e3e0a658c7450dda3b2a61bccb1190e30da857c56f05dd408631b822b20423fd2856c317061e2f7a855c46920c90f46088830b07a142a62bd8452a14f15f42ce4ea9806a3aa412e50a586220972851cf130bee428627f8544a13f13f428d9080a13b18dc7c9509b8032003c06050838052420a7e6c4d909b63f327d3c4d909b63e9a84cc2a51859424e26c84db212519ce60a825c8cbb19743395097806a04f2849cc5d1e8a301a5b1c4d909b62dcc7a28b62a11f027414c4bef83ce05424d8c9b117de26d24d8c487091a26c2840c4d709b6027c204507d894a31da837c35720c305fc7bfcf7f0761416e82d8a3ca0bf05ec823505b89822d4a824c11b02a140ae08a82f0a02710641ed4fcf8a5a0a6a7e6cbd31e8a2fa27d3cc0f1e8a322a7b8c4ab09523d925fbc4d909ae2fda7a3c2ab1899304e6098f4519493bee29685449deb12945db403f807e3a5a2d9c5b30ed61d1a1edc0530a320f6a398c48d164d1cb62cc835b0b2915ce79d85ba80a315bc33c8511077a0c3c27481110b32165c10f81ab0ae60bc417784c3095e055439687310d9e1b7c3488fdb00a22b12329c6530ded3a5628883d09c8319d409e4c9b893e117264bc5dd0b39321e26b84db18f3029c29b840898e3046c2be83008ceb19d437b83cc8197005406040c98192032c3244aab9556179a636c04518d3097c0f44c5989b2135c5f249ed86f60e3a4f3cf470b3126264c489e193da278426289e693db130426189ec98ab144418a83d0988303347d34c3d9e1e04e2614c0cd0a9a3902612c49f0335308631d84351e123bfa602c5c91fce1aea5fdc63d075d2fde08e845297df122c55b4be587923bd25f0c31704b92f762a28bd58a56103a559c6412055264631985c5156515ce2b985c705e126264c4899113152f261b18344977704442b7830f027a3bec1784bb384023f325d6c96b12dd2e76029826897330dec796471f8e3e1b0a5c9c5cf09692e3e33c813c971716b47e748e99ee20f4a34dc19b050e0672181cb9311d20c0c5dd869b1766405a34dc51500720e941d1869b180a405c82d8bac96ff145401c825c8d3719845c58b7f171e0444185832104ba1a6c350810b0cee0bbc09e857502f22e6422a8b9c977723a45c9851500720c0c5e48b8b16fe0444185905f17752f264748b930a2a00e41818bc917ba2ecc8094bcd87621b142db4bb3979a2ecc18b8c6c9793301480b8bad975a2f241858c68975b2f541538bac97ab0c2c1538c2097770e9c1d1813d02e20d9a5c9c8e9060631645c98bbb180a30a45ea82a7192d2f56088830b17ba326c2b78bd497bb0e941d1905a97ab00d4289825d074a0e8c350869f0cee1d3c09f90610b312f36186830b17992ede08a857508811d2683a8748974b05dc0354b818a2a2de601c83d296df18e42db83b50d8b1bb43b8469785e21b1434b4b6b8c720ed2474c30317ba2f945c083a5074623a45b08ba496cf11642fc48e9970204445b3876116d62fec2b7830f11d12dae1d283a3180a0e445ea85f717ee0a8c5ec4b67806e0e941d186770df22d9c5fd83910bee3bf45fb4b67874a0e8c27481c7071d23a62888037074a0e8c2cc85dd11d20e52028c24d012601440044b5d87a63bcc03544fb89f60bba474c1c71eb10c0e18183a5074e181447482fc96b31be47584a4d85aa3a5234ec2d705c229c21e0c64d0781198652683a7075209e413f827d04ea01245b3869d16ba2f845d2907d02ea2fbc84b806b0cc219d409e469d96ce293413e8b590d3a1454620906f14992d668408b59176e0c2c62a4b598622426234eca4d04f209fc5b38b590d3a09725acc03520fa2d6234ecb67149a09fc35086f90d3a2d6401a83d316dd1a7635086f90eca29345b3869d04fa31e4638469d874e0ea413a80490d3a2eea5b3ca4d04fa09fc13c8b67190e144c5bc8b6f16d64274189901296f3321c0158b670a262934612831304ba1a8437c876516f130966438a4d04fa309461e504582f64122643cb67149a0e9c1d48275002a012413f827917ca2d74288909d07a61bec332806901c6424c631c1e70961) (ReplayFast.packedGroup 6 0x123c1378736a3a30f548df51cf86a64402239c5a702b6187431087230d9e11ca8e4d1bf088a0fa48e4847ea39b46cc39e876b091a472e2d085baa393080c08451c784aa094c87c5119892644628e2c22b23661cf4391867f091a16840ab84751e1605fc1ec802900d1470e0b5848088e711cc727843b05d616228e0c4451e3917f627585bd8e7a1dac88045b98b7a17f42dc51bf8926111423d5119888a3ab26fdcdfb22313ff6847829901423ff28dec49501cd180e39e873b0ed61d7c2db86031e55194614686509bfb028414c4dfb855a37ea6c7cdfd1b1d46ee2e281ab0bd21a3c0ea500982ae40226fdcdfb053e36fa6c5c5911b1537f614f82ad1bf91a5e13286969a53124c2304ce9853e33a2688cd291a21422684485b6a373168c82a51b786920d7c2db85a311f546d652b82ed14c545a609991689b830d6c31b848d1b8146ce246863709d5038600b80e0a36305b41a34f558b463d528d7c4fd0cb546b60ad84729ed716447b54d0f9aae0aac687415d8b460e7c2a38387071a2bf45a982ed0b8e18b40ae90e49eff0e3411b80949ebf123431b912f1b8228523bbc547070e0e344a6897b0b8e41542c88776830b168c31a81ab180a25341c4897b098606140ea4f558b8e41543bb4dad8a8e36b26e0c22b09d61cec77281331ec23d7c0f980eb03a530161cf8c049b5b12347bf4d9385b20b9448d4d1d9b260a8468e4d79952a055454a8ab70b463f6c7aa84729aa335e46e08d51061e36b2891d1ab05ae29648918a64a35725144a7912382aa448a6c5c5e70c0616da691c97305ae2a0a68acd8b1a2a0a7c6914d8b85560a846c551a992ee0b5c54351a7922e0b5c501492b85b20b9449551a585b20b9448e492785ca0b6449347038e061a1a8d1c1550c6a3edc8d0c681233f1dbc880519d92120b844e6519b840212e28ccc4930901465e1ae835115d13f9e7f38374a32b13147a05193885e3dfe1158f7ea32304ac231518f82aa43927c4c2251f1146364a282e115a53e3e31f8f8f0e5d462e4f49189931a3e4c4f15183963e273458d86372305461e0aa9185826628c28c1c22b1ef1460631d84eaa2ff18ec2724a31843e28c40bf517d9ac60a7c6ab4f799fb612347bc4999a2fa0b641718998a2fb273416a89a2a2f702bc10e517981763a4a8bbc5a306aa16ea7bfc63b0ab613aa0c0c22902663dfc0c05175824608728b9c42f02492e76246863703063a942db46878a322e7207dc1ab0d0e03ea8b8c43b208545be30a824109e545b689f84ba8d133c0c1cc41db8c2a3e020ecc1d903d6076a0c2c5910c5e1a24346876b0f023cac30185b4830306140f681808c1308842628ac922d21cf439d80eb0cfe3b94304516b83e607523bbc7770bcd3dae2628ac91ed617b28b4c4c515923b9c0ed51678ece16d28b2cb5113de458e2448b46a2c32ac449c84311581457e49782e5124145768a5915b85c60b944ae51598546362a8abca8d05ae25f2497d157125e23e41a788fa925f0d541ad892ea2af251c059834d121534fe69f82af1cdd455648788f70266246a490c92101662a5c1aa89b6924324841ad834f137d2486574834d13dd1a7634e82e305ca0b644905151a2a24554899515185c60b648a85155a2a60b541ac8a8ca2a727341ad8b1ea2a343dc4cc835b1485453e58d8d1b9442427458b4d119a22346a804c2292011453654782d712fd447604d911ca29725f41708b1ea29336fc1578d16a28f17742cc5145838a0e126e1cef300dd363e6e182a31b1d364624f83669a3736441508d1aa223035c8884cdb8546336a688c2af05463442829c6390452414a8a1c2e122832c242188b1aa23336fc1518d8c8c9f0ec436285ba8367055c0aa8ade821f0b8458d8b09163e08bc06384310c6e107c3c884ea815f083488c82ca812b02bc5aa40658b2218b406384d3044e16dc3b787670d021c4c0ff90550d3205fc0c1841d021e02542e28133026a01940d9864ea27f07140dd8396a27b242416b89a2a27724e416b8a4aa2732aa489bc2e1127144d658d82d5150d44ce55482d5149544be115912e8d3b1a744ad82d5125144be24685a302aa18dc897513188861172897c4eb0e7a449e33f86cf0ed6449a896c92f11f224dc895c0b32253168c31d848d045615ca893d0e502fe0c3c2db5125891a4272891c2ed21c9448631b822b091a13aa065c00b0195447e1bd90bca23b0784060510580824412381c6a90e063aea7c3c2311f0d414e7ed90530761446e0789090a2330e040528ab8a22f0e0414d5115890a13d2889c0d51e9d444604e82caa21f10ec810510d82663d867b084eaa21705fc0f981d2822f045c0a84101842604027a0cf411d9e1cba7c3c63f1f0e1cba884c2411dad441e027909080af172402b510583ce054400c80c081eb04cc10f80f4a20702f41cc45738ae613aa5e4c26f179144062d185baa1ff168c0ae50fd9e7613aa87dc235017a040287cc0d30595156e39f87550ab52d661b482f116b21b0a87bc2e305b229ca87ac2c50aa943ce2b7811105e143c608890aea117122c8454a3989a228e27afc22b1ebd3aae16f8eaa9f4308b47d0478f8a0a1e3a46ac43111a90cee02e833a8bdb18bc2f65001844a40027f5c63d1fd53fc61168ff08fdb08943f650c5845e43120ebc4c103ad40862439020a14b00d485250ef8066)))) (q (q (q (ReplayFast.packedGroup 6 0x117c2c5812b24190dbe0aa85a3224d03a631b81ed07e20d240b684cd0aa6151c310822f01d226fc4eb839f0b4610c4063836f090a121c4ee91bf088a0f5423f841f21c2054c10587150e221a443078ed1095a278a1b7c0c7086218dc2a3862124261cf439c84730e1627748e8841e81d308bc31b834909ba13342a98547091a13948b0843101e203a456d839f0b4605545ce8fb70b2219ec59d86cb0d32195c1c4832d06de2bca272c48d045e18dc1a485530a8e18848d9873d0ed64404270c22f23661ce4385873d0ed62b6c54b80c71ebe107c1c683d515d6164485891bf15bd07b61f8834902da13742a9861d0a8e1884172863b03da456c7d1890b12ca251c896822b03fa12144b78445237e11fc1ea820b09c20fcc7688975206a13044c0838d1231138639c873b0daa1c2c3af841b07de12f44ba86bb0b1a25441c4898083fb08ac31d910d09d6246439d838d0ebe26042c691e112e907b631d82e505c60fc41a4816d0aa60adc2a381ed11fe24f43d789530f6608ac246815522e610bc8d98f791ec2013439e873900521b3c239870b00d24394381841f0cb6044406441ed8c760b941f8834902da154c2a38621088223e447d8901085e07b42428487120611148df847f07aa054c10581fd09ca07bc11284e1083e23d4386838d0ebe24342c885ec89cb0fcc7688905206a1304486838d11e907f630e85470c421cf439c86cf0e16439420d82eb05da0fbc2c488fd097a162c2cd8387120a24340fe88f483db23ec2d1839f0aa624041a484cd0c3a151c0f6890308e61c3c39e874709d613940f78225083a23d41f784a9071a45b448241ed91f6168c2a9890111f20d2415b861d0a8e188423381ed236e162c2c8890d088a124c1c4858908fe059c17d41ed8ede1d0427581ef03da478a220c63b05ca154c24684410b7a10bc85c893f1266055c88086c30ece244c365838721ca0bb44a545bd891a08ac31d82e509ba44b48d9912f0e7a25043b591ca8883123431d82e5099a154c2a38441085e24fc499839f0b464404361876712261a641c6838721ae2bbc4b3444189ba44b46d6912f0a7614fc7ec894887e3123c8ae816d091e09bc1a485530a8e0f5c8ce83d98c6e08ac24683d912b61cbc373867f0e461dac88c896d02ae3fd47c191ef02fd0f66246822b0c6e13742a985470c420b84087914307aa46cc39e876b23b62c440ab90211f0647bc7b043d78c6e159c17182e511fe1ebc4a989310f6608ac246842f23661cf439c87230ed61c2c88c89550b42055c81091c508ea3e0c7858f610226196c1eb83d90b2600a438d80c909fa192422083f1083905b630a87c9238e0224793816d239a22d488485bd10d60b8c1a9887690d71f9c1aa886a8b7b18543e491cd116a442431b808902da471c79385530b7947363e491c71e4e022476e91cc916b0d243e4808902da471c79385530c6e3ffc2dec5bd113e21dc3fb848d23b116f631b82e3111e1f9c435842f045612342de91b282db1f248e38f27002609bc247816d239a22d474b8288916b123c2a983491169473645182e311dd22d631b88b5113e1fdc463848d0b4216ec362872e916b18dc171888f0fce224c217822b23991f262a98615243e488c79388b50f924804172887706aa1fda900c7a906aa1e623e4c5530f9122d647782e50f991f2691088770f921fdc45a920110b9488617287a90f721e6491087a4a447095412982cb040a48949138ed70692488a913d2270f8e0b8444e522785c60b943d8522591d60b943e55223a44622cc3e3885910ea48043fa522385ca1e8c3db87a70f2e4886217912ea43f188424786db1e4e487690e889f05c21f2290ec2e305ca1ed236dc25504a6095c36d416d8c4205b490e8b8b078a3c9c1298257068d48762a88621079246847938253068d486e0848105042602ec23f8447208148661f283eca42f02140b083630e0d485612982510511484e117843109d548461ac8f40a41f06ac32b4f2b89fe1552347c1d50d1e3caa906c1550b464222905c357016548263188133098a45aa876c213021106d605e8105020e43b40da81e9007a4102903c61d0c420bd48fed1fd068d480e30e91f1888647c425a4f3b845646cc79d9202a40b11cc3815203891a18dc8805201886244ba8ffc62d23fd403612f8045201947fe1128602a3fb082c1c24fd98c3a18547ec51fb88920fdc25a4737843e04cc84446c3891a08ac0aa86350e6d0bc6246822b099a168c0aa839f0c6a180c26284e70e7a1ce433f86cf20aa1a640bf90e51fb61704096802905e2013403486630d8547e62e384bf066947de22e8465020a111c8fac04102a147ce2938544a3e30fdc76c51ef887646462c59190a3db094c12b8340a3d714c4847516b843e139c39e873b0cfe3b948b5817e8c0713142c8860309cd47a61af9108a3cf0f7c8df51e586aa44bc6c951e38ede1d9c38986cb083e1c0c19751db82da476c5c551e18892437277bc0891ded477e12a825304ae02bc1c2506184524182239c76b08e6162c7c151dd8c2a3eb28edc587068d44360aa822b069a4432830c13320c143e6137834721f20bd485e51d986ba08a48e787710dda0ec28ebc44508fd4756284816307920f1424151c18932470223dc3c9078a11ea8e9cead07ce2e2a8d0c2570792161c2844737826646840bf448f86be) (ReplayFast.packedGroup 6 0xb8477b8908830b039404a80e905c60b944e58ef711fd03960c285511e0615440c280e5012a03a45a88b1b0c7208a41ae83b10dd61a348e388df209e0224069861d21760424082840b040208d405584bb146e2d240d581d302662b022a8c0e5012a03a48ee81ec87af1c9437541ed96360b844bb4185a3ba039404a80e916a2237c46e8b53163618b4793839b05c20d74114897707621b8c06985531666134c31685510a8e1884044810903da080457285a30d3217147688b4881cb03940c28f03030a471c171809501d2226c7938b1d01ca471c44d904f01a61544310808903da04140848ad1015602f41008a1f07ae1214245845d088a2c3a1ebced1162a06ac0aa8355230a2a9a0c2c2e505c6025407486151f5a2562072c0e5030a091611a80d31cad061604a82e305ca039407483d712b103961cc80959ffe039404a80e91fc227a2072c09501d20b947f08906812b0eac0748615030a17f45a8824501ca0e347c0809481cb03a40c285fd16a20eec12285531672134c51d80e501d2076c5a840e586920eac4be848f15d202cc04a815502660e240728b008bfb3ffc172818501d23f844bc45bd83520bb488a84e58266055410f817f230e19f415586c706310616074818509ca0f5c2a98b3309a605742478ae482bb185456082371dae0d240aa815c89cb3ffc272818501d23f8456044e5830a03a424784e50bfe16f22f6c2ad055634322dec35b0aa628dc599897715ca04cc269815501ca0e2457e44e5830a03a47f0848f06b6154c15b8547146e2ccc5a9897715ca087c099862d0b22031c2d1815521163f943b791e30d0203c40be44759aae0ab46c143f18892410a0c2cfff05ca03a430e818507e21f0c1eb824523be40ec1cb4185891e0b9407485530c2a06147da838d0c6a258c4a1893712f6134c2d1853f0eed0616247915f01d2154c7f0863505ca151c3108963128624dc48a84d3043e04cc23a848512d6111423f820b030a3b444b8447582aa168c0bf920d0cf61644365897b065a0e24176894c87e3123c31a82e501d2154c30e85471e4e0f241e38013003a00843e287b90f520eec26985a30f4a3a5c1eb879d01820544099827d015e12f43e08c050f5a0e242ce87d10b22343a1ebc6151f690ba611281a923023ad41b9416d88923ddc2c4410f86aa0d7456940e98c4205b407480d307ae0ba44f78637011204240828201040608d4055810f131a3e4c76889e285d30f5c07480d302da154431083f108ea2c7c04482e9232e04240828201046a02ac51d872f0dd61a340eb8ed1169911d6074808908e913862c4844d004512b66a28d3c88eb123431b83f107ae03a4069816d0aa2187431081ed021204144908367040208d4055825f051209843bc8ad3152e2854830909d0366435457043d781d20b8c1eb84751ffe273a23ac2e307e20f5c310855102da03a42a98b0b05d22b54217808901a611d487d8a2288eb02cc31d82e30c424434242848923922c4a220c2ad053e35821ebc3d707e23c84220444f8a7e18ec2ad8ac8888305b407480d305c60f5c22083f10aa6271c21780891376113c171863b0c4208942fe8485090e47244e4444fa1f6261a220c3d70c760b8c07480d302da154c115848d07e211042178acd01120d5488081090ede080411a874109ce3b44864444187e20f5c79080e905c60f5c1f880d302da022411591b3091a18ec79d8a9301de2b5c72b8235152608ac50981331ec2055c567859b092647da077c73b0ebe1cf43b580ee87e33ffc07443d98c2a47a21ebc0e902da154431082e9811207b60698109020a080c87c4135846a06d2077c53f1b1503a626e85530c2a03a409a80ef22963e8c76b848f046e28ec4be80b513de2ba40aa822f229613348af80b3026645a407282e881df04d4074816d0aa6187430a85470c4218dc0f680ef121226fc4eb82e10b46273476b8201040608dc4c680b5021e484c46a909d0e7a0fbc4f18723097a10ec22791ad13b9043e242848723ae2772077c1ed026a05b4077918d06aa043c4ad913906aa1234115863706de1b9c39740ef891a08ac0f68637026a03a40b686151dae08dc0778917127207f64a283550266139490640ef8c2a3b5c11b8201091a154c30e85470c42457c0fe8f3b086203bc515909d07ae2cb20fecadb086213820f6c13502da07b448482e1091e27320f6c48f04de44e41ad83d8826b03a40b684dd0aa6187430a862105ca04d48ad8fa31dae123c101890b128e137405981fd090a475c4b7413585ca0b8c074816d0aa6187430a8547026a07b447f88fb12023b5c2178201046e23d447c85a30c7613347b5890d071223f4602890507af112425c41ed826a0b94171855303da254c49e842f06aa3cea0f6c13522be04d4220816c826b0b941718135091e23fa09ac2e505c605b42a98547091e0f5c1ad893081d31374266855306920fc40f680e922963e8c4be8ae913de05540598135147604cc072860905d32c041c48b54826b0eac7bf40e987e203a41b3410f8c6e13742a982b70a8e0b841179143139a460c8d9848d0e7a481408740e98c6e07b41f8834902da0adc1d580e91212251449c82e9045612342d181550d7a198c256896d09ca48348588b9d026a1dbc0348725009e11d2272c94502aa16444bf838d0712245c8d5813320c512b6249844508ba)) (q (ReplayFast.packedGroup 6 0xe8430e85470c4208ac31b848d02ba283c42e8859153a47a40d48a970b4605541748ab1218e166c02b816d1579015e26680570fd90ba683a919e82bb123431b822b099a0e2430a9109069209041c6854707b20ba42d1836f0db2057450c828d05da30148c7837314661b440d2872519a610ec2218ff5145d05761158637091a0dbc39e84e70d5a05542d184cd074204cc0ae817f0b1619ec85d86cb0a763f6c8c782b9057a0c3434181cd05690ba63108a15026621dc43a848d025a3a9c56f41fda352123431b838d122e087c30a862122760d6c099916b098207f44b9835f1dae0804101838919a63a8c1a141b58b8a130c0d5868e82bb04cc10f85b721121dbc3b481f30d1a1b1c0e982ab063904b60448493243503a607480e5012a18548d48241221247a41a48ae5158204b40ae84d310be2cca096c0e516a6164431688df11ba02548d48621146e087c099920d211612140c28b4481d304b407780e5012a18dc26686150a8e47cc174824122120d242c7838705d647a407488f311e206d2074c0e910b221740da40e9891a08ac2c880e9159647e422740e98b2208ac2d1815501d22e72227cae1017a113a2c7d1090692123431b822b099a0e8451e8a0f0b2247a450a85a302aa0dbc90685b7173a1ab439e87470ece018c27385e10d9604147ed918f01560ae418582b485d30b5c1d086150a8e44ec48b897f06b608dc1c38ed7129e0d7c2e3912321fe2512096c0ef01ca025409682e88aa313040d5878c825b071c30a839706d244241a4848d0c6e08ac26683a10a8e154442d8857158e13148f484e722d62a5c39e8739025a168c0aa86cf0ed61a642db8fdb21ca17042e1858f0d2d15460e38615072e44241a4848d0c6e08ac30e81330c0645ac82d91e9169e34ec0e290431fc63fb2174c2d701ca02542468637045625fc89d835b0c0503be04a80ef01ca2a1a077c0ef071a025417480e514050ba604a80e501de0ba4246822b1496248452c813302aa05fc33d86cb071243941768a6485d318548f482e889cb35241518d5485d3123430a892914960d7c05a8dc11dae427421882011a463f0c53b40ef812a039407782e904822a1c50191f3151e08ac246838705d6299452585c70b220cd425f80bd1506113e68881bb18d90ba630a80ef2212039404a8349150e2a3c2469209149503be072809501de0d6c89d40ef81ca02542a380ef05d22a1c5018a8f14b213341158637091a0e1c1cf85a314ca171c89d836f0e8d03be30a80ef05d32a1c547848d23fe44ea077ca03046e0d7c76b40e5812a03940778f03012a0ba48a8809505d20b64171844f13f6039411a82e305b220ac41481b4889f0b8c16c809505d229cc5378a4305c60b6431a848d026645ac2608a6d24063a9c53542e981de025407282d90c2a18841209109071a0d241c482e90166281453391e90352296c17684e5090a113c8148a88889f121441e883b0aa10ba6077809501ca3c0c077809501ca090416c862105d218548f4910906920e3412082d9089e28044fa89f7234644bc031842f021203544fe444f8c2a47a416c8635071244241a48241089e28fc5248a4102aa468c0318e770982291c410881f22120d248948af5085e2912227c61523d20b641c491090692113c5318a57236a06a4272444f8266087c30a91e90c6a0e24884834905b2151c361916b14a213040d48a55089e155c15791811dce074a227c82510462bd48c98a5281df025407282d90c3a18542a3862101de43dc2278fe11511113e88480b323d2296c1208349152220f441d844f140a482424285518912061453f444f8c5e0e1c53385c7035e29fc86f8a850b1a3a3435d40ef812a18540728f8101dd0bc66ff829f0542371c12f8d4685d714c414b40efa3e6025407282d905c603bc5378a7501120b64171853f091a08ac31a8105015602f44fd84c5213a17345368a5f1f6239cc2178a6881df039416c8621048203bc174c485091a122c419883514f60616044921a81df18540729109069218d416c80ef151647a452b8a490b4605542c885b70ece1b2c19691b5070e1cdc50040ef8c2a039488491e90692090417282d90a8e03bc51f8a4f103e20848d182f1036a27d2077c61501ca44248f4834904820b640778a5d108220fc36181b5140d03be1158615048244241a4863505b214fc904859101de46cc273842f097e16e43b4875f0bce171c0c2838710be29820c2c9fd072e3ec44ff40e980c63f1a072c2e505b21a7449580e5124e0eec1a4835f1b262474074838d0712243c2de891e81d30b64172869d01ca249c1dd835f123a05542d18d93069218d4496859101d244542db40e9925a14fc30e87670ed21b2c3af832d0bce0bac17685c5123e24940e2838522da14c481940e5830a0b9416c869d01ca0e34487848d0f3e1e84074842f12460e2448f8d931d8a2bd449240e985ca0b6434e80e5071a243c246822b0c2a18848f29181234a1cf41af86c91dae080c1c48343123e364c175813305d20a7c18c40e5891a08ac17282d9125a0394074818586b6364a074c63505ca0b6430e80e9121e218c4928d93097e03bc27340e98c6a180c6c940e585b20b94496869d0c2a151c49180e5085e0d242278ed7046e243a072c2d905ca24b4246822b0c6a248c217918101de364a04ac0e9012a03940c289cd13d2) (ReplayFast.packedGroup 6 0x13aa278c4f1004515ce31b85a1090e15ca3a3c7470ed225741ad88fe8ed30d5c1ac890a8e8f02cc498835d11f11cde2d183530c9d1c96392907306ba0d5449e472592ba242c1a889468e4718848f390c68e43122453f4715891a122c53d471182e22eb2387c11d08b91c367518c7108bd1c0e0a884648d870f8403046bd8ade40aa313c86b06a61f7a2e1c8a306a221ea278c6270c4a047c8ba42f18c720ec20d7d165035e170c4f441af891a122c5a2418585e206bc0c284f10b87121c4ee41af85e206bc8b185c285e30bc40c284f1090e272416e899c830b1234245818485e306bc2e1848905e11ab606a84268d2f18dc31c8b1a8d1f28c40d581a915f1193e31c864e8d070344030467f937e0d4c4e6467da32e3062331c05d04e9180e11886028c132c6c8298ae48c07089411589868bfb18ec8b545e7a2a62aa22e6cea308bd040610181008b8727bc4e782dd134913c64f489cb05ba2682270cea90f1d125623d91c288e711cc73f80b306ba1f6a239c84911460d6c3f3444f840643b21bac9cb043e287a178ca7f05ba2c4a0c2c18514f5076e08d81db20810bae2869090857b1874310850509c1076e28282fe835f2d4458e82dd151106165a282dd161d057604d8099043904d63138625058a0b1c8bd412d8c4e18941758dfd1d6503be6748ce281d314c414c4095814a087202bc0570c2a13c430a8057200603a4913869d243a3c9c3108bc9012a0b84171897d128a07b40778487238225b2077c35305c604d40f640958c2a015c80180e9244e1a7490e8f270c422f242a980ef05ca456c4a9893d12b224c40968487012904b61a785a3073e10bc269863705ca18742a3812d08e61c3c39e8747230245fc0f78225083a24441f784a91f82255a096c2e50c420252077c61500ae400c07492270d3a4874793862117922c7c58d918d2272256c0778487025903be1a786370aa62c24909873d08e604b2074c0570c2a13c402b80851ea203a416a82e300ae021411d86152006188489a8837107203bc17182d5151a015c0428a59107220dc11d810904260344067815d090a286c0cd415d86a604d639786e70ed618fc8e7412d8c42227c58891c11e4d03a602b80e9010a3d42074c0e900ae021430a900314de444c30a8057200629a42aa852700ae04b430a900314e210bc0ae40ef86c605841a18199023604240828041208103a602b82b70c2a400c16c913501de03a2096c5311ff903a602b80852226185402b9003010a03a40b1812d026a12147ae839881df0b6430a805720060adc077913482db126477140ef80ae0214077816d222604b20b6c057010a08ec30e86150c42149c24a8f1d16ce412a09ac057010a08ec2988527092a412c0228d8e825b0adc2aa40ef80ae021488980e98c2a015c80182d9163e2c4424382b70aaa14c4293849f1b1e40341418d8e812b47044aa4057812a015c0b680e922de2662074c057012a18540b6899922120d2412080ef23d203a41c48135071a260c4d08993132e06a44ca82ed073a08943eb87d50c42022408480c3147204b44ce413593320e3430e854705b226fc4db89e9131a270c2d182ed099a18dc14681a9180a0dcc4f186d90d9e393c8f889dc81df27bc16c89a481d318540b68057012a26648f4854701d20e1c07789a31326269c4d08997132a18d42c8853f099a3d52077c3a105b226fc4db89e913e2270c2d182ed099a18dc14685c71fcd03a68f9861502da015c04a899922120d2431080e9026a13fc298859d01de155c16c82f1132616444d340e99332090407489a31326269c4d08f6b130503a616c80e8826b47cc0b68057012a26641208b1902ba03bc16c89a11fba10bc4cd40ef8c2a05b402b8095133244241a482410c4203a63fa87f7136e27a44f8898d23fe1214243818513b90396100902e80af03a407782d501ca05b402b838d113e227409a415d8b1e37ea02bc0ef05aa039404a815d00ae2c7c899915114422c6c10f81330c6e12348b584c1162e480c588815702fe19ec390838f22e23fd202bc15d01d203bc072816d0c2a09048f48057071228ec5748b010166087c0aa828d03520bb41b986dd1fba41d459c415d889e03a607782d501ca05b404a861501d2227444f913322a204d45908b1f14423e0458d848d23fd03a607783a101ca05b430e86150a8e44248f4834902ba0e1c0ed80e916a22d545748b010166133411586310b8e0554176828d035e0dd45a386d90dba437c3678b4d065206c415e81fe82bb18540b6824122120d24072862102ba2d5451d88eb11de02cc7c08b5124121214244808924362d1a2e0c45f08ca15ec2ce45bd88ba04740a8458f9d2e097c03e8104889f3c0c0b643d995ee0dbe1e3840e863b08341c240ef82da025407280ef07ba280a077c0e5012a0c74547821f107220dc546816d0c3a3c0c0778a8714e218dc246835d07623d0437384c10e462a0c69d836f19a6080410681bf1d1204221b7c43b08863fd453e431d863a076e0ed816c863b039404a8a8d01de2a1c538848d06ba4652174c58b0b7105b60b682e905ae0b6448442e9812a05b447b82e5134507f6907867a82db0254072869d22ae05768ee805781d20e3407782d701ca025430a81fd22120d241c48057146e2b0457e91e9051a06a457282ed231e3fa41b94057871218548848349071a))) (q (q (ReplayFast.packedGroup 6 0x162c305860113b612cc2da87710dda3b5455a45a98806039c2bd86150c26120a275c42301ce15ec20186150c26133c26884cd167a120e1ef84828847039c2bd84030c2a18441fb842508461aaa241c4830855100e20183df080625c427585a9099e133430688cd119e298a306c4eb099a133c2d488cd119e100c073860d14c210942bd90c68c1b0f7c20145a988060fdc1ef8a5e880713ac26684d11182230c2678b3d14320fdc86387430ba6142420184ba89d71de4276902d14a912ce26784d1161a0d744ed443787ee1032202c5790af64372178c3b50d8a16d20fbc3c714c5039e38c840509da07dc20282f10e32184c073820309dd101e30a861309d507de20282f109a613440fb902d164d07de38c840509ea10dc30684d303ee07c430084d1080e2c0c3378a3d21b613bc59489d1144a090c1ae8b2512be0ec417386eb0f821a342f281d502561192203c405205a0bc2202c4050e321172202c40705e21c6426584d1099a0f242d483ed088623042258449218e109421584050966081410c903108c916a61e4840705e2134426683df1182174c22490c70a12100c50844bd837e008a203c4d3099a134459182f10e3244c20b5c44312e23d3423e861b041605ac28484070979108e106842309790bc638c845d0e32133c26885a905e225a43378b4292d31c642d484f509a2133c1788b0d086e18340f88b3f144e179427787c104860b9c4b44a2789a20bc426785a90e322cfc27a8b0d09de090c4b482e718950bc638c85a914ae0f7c26984cf05e22cc4337c64109d90bc626984370e3216a452b83df099e3f2c11f89d3048625842b28a2709ea2c1430681f703e211945978b2d02560d7417382f10f821bac2f2866e94af3f2c10184810c263eb22d4c4cd099e23342698b2b09a22cf41e4871914ae1c8c21582131de218842d4842514c70fe42844a61884a109c31084838426120a52fc425084e187481f47198926126c38c84d3099e134426688c3167a2c8c4608a5f0c3a431c22483e7097a08342134a5f89a2133424d84d316461c641f384248ba7174c2eb85088e33297c1fb84d10926134c38c4a5f8926295252ec0d50855296e2d4850894af134c26784d1099a2cf41ef8b2a94ab133c26884cd09362cf238cc4cd09362c8a38bc317202d1bce04f80228cbf026404f86aa886f10dc64e4439823a008a21bcc510cbe2ff426984cd170210dc379871705ca10e221bc4d3099a10da32fc28516f600b452a865f00d2013413c8c1a8cbf134c266865f0e3210e252ac0f118a10bbe2ba82ee80e301c438343f58a420fd2529c285008a2946141819e949f18ec1f94a4d886a10cc5574a4b84623e3a523c2411fb929162cf8621065e09841684a4185c2266a51fd04d09dd28f611f84ee94673474155829f1a5528c673d8274944741e412e46b187061ac2510c58105f9160e2c1857f0c5110de5c084370e321bd250fc5790aee18a2394c2210e5128662e991fa942717441c24a07828e053c7a14a05819a3dd2500cc8118fe08724fec549086615824f8c5a1091616ea275c3df1de2084c215406d8c7601b2037c3df1f3501b6117843509d50006037800100d9279e28884e90ade279a0c0c357030127762958408937b094c16949bb845a25024d3c4652152117a4cdc22d0765265e2a28412932b05840cc4993878e14042a2840c875f1b141d7498b93162aa4172893093170b8c89b42398472128427749818866414215fc221016a03ea0fac5290a8907ae16a828d0c7a152c0f582bf03de07d473c41eb8d6a3bac36b86e306f207ac7d441419882404438986b882770504001813a867700a41e9411f823e0cea4bec231149925de16c8f7c92af34444ab49758a6243d2435c53b10d51dde11387768d2f18d434b497386aa463a4b8c5a9237d25be2a6900692db00b4874496b8b9e3f024b2c5d71ce9258e2678f7092bb121c75344e78c6e139a464c95d11921fe24aec95d0fe2122c460495d891a121c3f549579d0e25246f482a51a6d25566e48dd492a310bc4e3494d9e5a103a41cc8391639252e31d8f7b0ac1156e31d855b07e5252674382a71bd1251e0808706928704040cd49419f521d6c412493f812e41fa32ac0530ca924a67488f3e924f1fd4462848911b9249677785130a2a38a2491c2a71ab524766f282a71c8524662b68598922333dc66e82a719c9243e71e82a71bc50b1616280e8921b354c0ba8db4920b00ac75c825c91e7108476c48df9d22068246ac765005a370a278c25709e122d601b8f1090ef013c0268dd090d714340d1485fa2920ab46a082ab2291216e6cf82b11a651ebe6ef82a71b311e866cd82a71bc10dd63d783748c071b5478043758c060dd23c7c6390f1e0ed2313d0b30f420d744de45c38c4e170a42bc1ab098242da424c81709822342420c63d076920e6587848b1395189e313835d10d5209631e85608faf18ec0d647d184621f2631f84eb1d9e2bea2aec63d0ab91f0631e855d0eb63ea23dcc0b722f11ece1e283ec8f5f180c114822313151eb609384608f5304742c447a1a1662b9a2e1c5c30ff51b26364831a8f0b47048ea46df8c6e121c87e90b08da70e742d1834f05da1e1436986df06ef43940f983768f1f1b142dc406586b6122c2d0815700c91e36029826a8ef3125c27647778452087c48847698462) (ReplayFast.packedGroup 6 0x10b248cc28d203a403c62048fd81be3a6a45fc59114650a2e0d4828a87070d8479e429d8a6a0e0c14e45278a4e14a431448bd891a05541aa8fb69153184c76b47839e4e142429682ce8f03149c2968f9c8eff1ac41dc86288efb1abc093c1271d591de618890168eeb36cc1568e688ea7438c3424745888e04a23a1c537081911fe0f391f4814314b405044519bb20ae46f94167878a059c23f84510a1102867e7829701420b4239dc0371eb11cae21889d68e33034c16846f3844a13041f946ed84863f2a364c52d21790a2e2e4828a893b127451e413b9eae04ea357c5ad23611636706830b1ae912be026906c883709bc168432b847e05841b19066856b0554846897281f7130c07d428b844a1304527872b095d099e1d283a316c107ce085824d0ade044427e864904ce42ba0ecc6eb0e2610cc2a480c71f8a031c21986eb0dd219b43aa80f71f4a27f20eac9ef0656106c0ea80d3059e0a2c168826103b20ea413789c103e60e348848389056a263c059834904f627140d482ed1d7e0dcc87186d90d621b3c314901909b2277a0f9c1f313dd106e4f781d90c8607ca195c2e512150ad60ea80d3059e0a2c16881d9071a44241c4898f016627140d482b48653136480d42b5869209842cf833713820bb41b98fe9065507664f781d903e70b8c4e741d993e616340ea83a90ff61fe420d890b01a6090416882cf03b2171c2e289c513ca0a4426b81c5043a017408381090076008c090904283b302cc12089f313d61b2437681d501a60b3c14582d104c218c41d487fb0ff213142f5877d0f021dfc08381090d9e1a3435780ab21c600ec02c900103ae076415a802303e62794185831106521e0c74989c08ddb1dd44c746c98a7e27ba348c4432085163677b890b08370b944f741d583aa47744f541ef85ce10cc4a041d583aa27cc02b89ef0aa62764217863b09ba134c30e85470d22273c861853f0eb21d443a987410e261d7c564858d131e27941c389c520aa3f0486e83ef0886107420d89df03de11ac0d641d583aa263c02b84dd071a1a444e741d580ae27bc2a989d9085e18ec30e86150a8e1fec3fc822503aa13044f2904f1e4e17e4224853b035a1b16242845c83ab089402b89ef0aa62764217863b0c2a151c3fd87f912960fcc39c873b0e8a1b5477286ed2182273c1c48f95138a02cc4858f890352442405582a90562075475f8373061e413c1408dc48d2327ac2a989d913de10bc30e85470c7e1334865839b15f63e444a086eb0dc61d0438991810d2227cc57f84c50bc2263c34c8fc121be0fbc4ef846b08351a4629d87fb0ff2413c85d41bf837e112c25b46738cfa27ba21cc03d087119561cf81550d21191606389808c5b0b5c06280f68c1b0c3c6d44095852a028404a460b85be152c31d806d086a3c22177c2211f79045608a82ee8c0f103c4ee84148c07180c37146018a7e26422d4c255137915e6045819e89db00640068150897b0e94103820f07460114634838e892f08a41168906884700cc1e64377992a0ddc5fa828516ee00b41e686fb0cca0ddc5fa828516ee01145e3842306ee2fd4141806b02ea320a241c24d0ca9108e26c84db009a013c60943778846125c25e837716ee325428a86250436136426d8e55189a0b447a28ca5009e42440788cb286ef0ddc1f48ca486ef32541bb8f47174232cc2418cc3081632bc20c8b810de21bf449f8c3509d714b42fb854486ef0ddc25ecc35053e31321bbc37708473d1c5d04377813a32541bb8c6706f63f3c24b4377897a33141bb8423092e0c5c5ac8fce897b189410d8209178e125c62682ab174202740f38e5509620b4413f81088967144c3398918892f330c241c2ad18990dde089811106ed108e2b7856d06ef319c62c8cb886a723ec47e82ed11f10cd61a782ed0b46171c316859122ce1b2c36a837685e31b2436c41fd898a089419a41f184063b5a0e1c1fd02fd05ae1208e5681cf039c24d816a81cf070c2698353099e05ac27a8b0501ce162c30381f10c0213bc51e84ed0486274c3208961165e2cb459882e706ba0ed41788aaa838705ac07381c30af215ec8cd84ee838705ac1a984d309a2070c21184431151108e0b581c3079213bc10085d3169614220e1c4ef040212e430884ec82d70d4c07384d309a21334591816b07c60fa41f384d3099e133459588b1115e174c2688b230386108c4ea41c3888622c445784b90386286c78c4423899a134c2688b23099e2cac22191d315b2162c3008b351fca1d9c36589730846071457882ed155d108e45888af0ba612e20fdc1c3097905f601d86f282d713341a984d309a22c8c24984cd06a6134c45888af09a22c8c2678b2b07da05f4040816a82fb0d4c26984cf099a2cac1f6806309a22c8c2af8ad901ce162c0f881fb0c0227542118b351fca1dbc340817d088604ac22f442386aa2cd2203c163080708cc0cd435386a6285c20143538806133c26884cd06a62cf4249840686a7126c21184d1099e22f445f840306a618545318a3e85e3039c2c5860b03e218042ab82f08847100c24b840686a7100c30a861301ce162c2be857b084613ac32285a9090a120c309860b099e07c430084d1161a2d045e684d1099e2c341a48353096516a620184eb0c8a190421185a9147a18321a9c3531fee2b72306c4d1099e2d045868b4301ce)) (q (ReplayFast.packedGroup 6 0x70c41e80f91f0e060c2688992848b3c0c4c941c385d200740c187fb0456058c0e182450c7e1da416a8f3485d300741e283c70d5a22e421788ee838700740c187fb04560e8441588b9019a264c321801d03061fec49f88d9099e058c8f4887b071a13440598155103604cc0e141ad8266215a00ec01d0307127c4a4417f99621da2010c22b1ec100761e283c9003a2e2c249847b08fa184c31082030426058c3d9828704fe022476b82d11cfa170c70c401d804205fc00e85050a021fac11588c702c60f1c206853b030622ac21785490fae0b8c16c891c8307058c1e283c7085a1ab4417860b0f7900864c98013893640f4010801307922acc3f3417f803a264c461817f092620220bfc4990fe60f141e48b8b10e60d540aa893f119e058c3e2822702fe19ec0c1806309261eca0bfc7c50e92133c41a865705d206c41c58884803b05fc24f81ad0a0a00741e383c908be11740a584b11e26104a0d6c87f02ff05fc0d687da88cf126c22e42e9902a20d43e281ab0e92195a0d6c157035a05fc4c9893f02c60084009882102a2201417488510f4a119c42a86370f1a1542174c17f035a004c0108151100a087c174846710aa264c2b984d1869211cc253c6432211119e2338993004224fc24d89a685d3264c174900510a90ba61e283c709a21e94356884d085e21720d6c17f13261f6c25381ad1372215417487a509a310d442e42e9878a0f1c3568896835b264c0d689b910a906b60ab8163079218dc11586df23223d820bfc99302fe06b417487f3094e139c268896089cf0f1c20787f7017a10d43cc44d182c63e1a253c38d08e50ba60d689b9132506b60bf89930042004c1e481510fa6117c231858b035a126c3f941ad927e1fbc0b186370fda130439e92110ed609148588643069e1f7c8f48799016a42720bfc17f0792227c22e417f82fe09142d08157045218e41ad816307920ec483786e702561dac25385b682ff264c1c6815706b61684010801302a206b4268817f043e126c40a417f86b6055c009802102a2058c1e4817f0d021dbc174846289a3058c1e4863704564224253c58b08c506b6009802102a2264c099849b102a08ac31b8133035a129c3ce41ad875603e44008819105620342a68163078e0b6421789710359129e09984a7204210d440c44a7875603e40998801018a0e840ab835b09a2058c1e48463127e162c40890b10ede1d040ff84a709cd252e6a48d5d061a358a445cd151115239e6ee8d97054e3872465c49f242d22c60a88462911737746cb82a51a5d1f8e2a289568837034c20d4749818e031445847278a9a1d220b1c02100260f2424288cb02c6117c0958151090a1c9c24288cb02c60f141e48b8b08ba0e2c2c587e3071a3c823f1c485078a0f24465847d08f6054c2cf8b8b0fc621ec059888b05da260419647e391ce12141e283c9119611f40b18153171612343ef87db131e1f8a473c485078a0f24465847d040611ec3098e9d02a6058c5c5802100261fcc471887306aa117422f858b0256252c473815110aa0e2c442898f85da43944c0c6cd0d8e0c6a4b0c38d0489252e1e4848508ba141464b48cb919612144a441ef8a9207ba465c485119626044618961090a252a4c0c485129612144c0896195661c9a465c9610a0a14043f5848d119525261e2894893031fcc24588e292c3121c24487fa906b0e6c1d080f91069257e31e82dd0ac522c6458842d1069252604583ec923b03e4417482187360e8407c882082c70f141e48162914f229c6d148e99b1e24746d148a7914e349c1558de4914f0a7c1528d34913f14141e38f130819226e01c851511d23bd2447c6a50ab5202604487b28f1b031c3c6884d085a20823daceaf09691e3606280cd0f4a20ac426455b8a321e321b7c2af015609ee29d8948848b1ed444d836f048a229c1e3882b111e09ec44b8809044a156a44bc93f003a02f4303427b848a229c00e836f105624fc44b87b51136130413d86068ab7156c206487f810e127c3d9482b878a0f1c35647b586de091478188a686df0074009836f01821ed444d82451372229a3dac245114e24fc44b836f015603e473e889f10561ed4062822f12be431407b84c10cce20247758f07051a0e2c43f495f886a227a13dc0bd101109162ee899281f303e4122827b1ffe0e62454c37b06c109ee07c88a9071200740698ab90c864424120827b021122a64af82451012258444d84c1044a22a4216888f0ab714ec44f8549085e156a4b0cf0301f122a61e3840c848b091407c44838a42120a449c0c112ad0d8611e836102c222a41a140f981f2224c1c6896092d3124c2d747278a0a0f2439349618a0a14041e383c90b3a118c0f389969297008400983c90fcd228e7048e49061a36920b1c16308f9224e00e8013078e030420747e782a2117a07cc89f0f6a0b9444f842d111e1ed407c894b113618ec11785490866228c3f384991126121c7c54499878a0f240b1849908f91f9e451889b0c76152421987e71e1244824a5c06309361eca07cc89f01f218d445140f98f6a227c4b0842d111e152421980c7078e25a444d894b01f219b43ac856112e314ec20649698866031c11780f90cd61cfc04587e72242228a4b0c42d111e10cc678495f927e225a4a5c221044e202411c87e6927f0f1c1e48b92885b154c1e283c701be) (ReplayFast.packedGroup 6 0x8b43e042e7803e004481e8150856b3cf43f2401d8a9618ec78386b300390766319899b1a4a1e6a0dac1bb1f75056e54c83f282af095c1298382824b095c12986af0a0e140c79e88c881f718ec2a48f292039037e128801b04aa0044449402181f606d401091c707920c9421887c6804306d407d802104a609548e38585059618842a386150f8e081436d87a701be3b5c80183490f2e1f2c89787a281bf094412a87b104620b8c6f18d9f054e2502010c0fb036a056c06f85850c421b6c12a82530596084c1028615024a21d4434863b1dae400c1a487dd10f2210c89087390e1642fc1ea81d9004246644374021a2421cf43b5848d2162055c187802083b3095c0ec412581f606d40ad85850c421b6c15a812506ce03ec2c2825304aa056c0da82b5113a095c30e82cb041a0e1443e863b024a211c1768def06920e7c10980c30a8e188411784cd1142168c3698c0506e2225451c91bd1121049612982510512022c03187e5024a228215ac2570b0a187412a8253059608341c282050c2a3b5c8018349056a216489587d8856b095c17388eb056a2222173c257225e1fd43f082b585da07661728e0481bf161431086db04aa094c16582050c2a037c446886d1dae400c1a487e9116e44bc425415b836a08bc26680fb01be094c12a863f056a056c1738afb03b2161416586210a8e030c36d832310d9056e19280c7045e094412982550b0a0b2c31085470c3a083410986db10ea056c1a483510512022c3fa415b8c7e0e6c3978a4b1f0e1bac2428713083e10741ea83ef090212ec46288d10b4e056c4b142b581f606d415a825704a609542c282cb0c3a0c74443432581be22ca15ac63f045e037c1738f9115f6076444082e9115a130425f880b071622ea0ecc2e703b106d60da80fb01be22bc46e854909a6095c1298255238e161416587c30792188430a861d0186083436d838510e2220c1cf83231132400c3f888e110a6089c31a86d305da37bc1b882b486470e7c12b825304aa0b9c31e822d1c0a378c6e9836b06da0c8c1928f6488e7284c1c743c9836a03ec06f83c906370c6c3e143c9836a03ec06f83b1886a10cc45743959ff23e4418dc42f0f6d07f62ae875b17f506e612b8255037107be42488dc81bf037c2a985a8836b03ec2c2825304aa0b2c102861509e503ee0fe87ff076203ec26881b5105207bc18d88331e6e1f242608831081e0fdc416842f106d0c6e802839483df0e5424281ef0cde20ca0f7c1ef0faa123441d41ef836a20a40fe87ff106e4304374875507620e5407d903d106607bc29d83c9105a39c43cf80b5086a34ca0fec39509ce20dc1ca881f03fa06d441484d107620eb437487550dc61b541c5882701f60c6c29d85f1079220b44318fb910621e7c2e481b1086a0de41288d33054a367a1e4c549085e20921d8c1b510520b8c41b4395836a20a41ca83b105c20f743cf43b1836a0ec441882e907210ec61ca883f076212fc2b28832876320fc0da882909a212644c84395907e13440da88290ffe0e541748831098620dc1718600863703ec0f7c25104aa255a07dc4d1036a07bc18d80fb05d20e5218dc011003607bc06084d1036a20a478188330c7e0f2477286e506360ec21e4c011003607bc0608f0310661ffc05581b508e507be0f783c909cf26e441943c9836a20a405e879f05c213440f7881f03fa0eb437186d50dd619b43a082570716209c0f081e70156007c129901d105a3f0c41886bb10461abc41b806d090a269a0f7c1b5105202f43cf82e1079202ac268883f01f618cc52086eb0cda07bc419901d086e20b20f7c4d1036a20a48168837105a14fc0f744d1836a20a4114823104461f5441982390ffd03ee41f883101f6126629f883681f706d44148633015603ec3ff81e5017a1e7c1708991097e3f2c41943c9879211ee28185448793095c12885f7106e11ec3ff81e70792354440f447b836a20a441b85f50156006c00881c7218203043758f810d1a20cc239c1d710620ba41c7442d8616074a1e4c0bd13721e7c21a88328637207c0fec1b510520d6441d41b5903e10b441183c90faa20ec1aa81fd036a209c176833512e620fc366838d0d8e1ffc099831a885b0d7c12b825303e30d0419f861303e10f2612b825307920e0c41143c983fa06d4413850704ae094412a883b06ca207c176834f1ca637b46d58f13054e39420fec81f03fa0f2441f41fd83fa0e343ff41fd903e07f43ea883b038e06d44138257003e0944008835b0266054421684731a9a0bb41af882288e7095412b858b04a2252c186829f1ac910b612b82511aee0c346a741fd83fa20fc321900283fb20ec2c8881e836b207c1c387ff05d220c41c4883f03fa1f5410f8133036a20ea0fec81f03fa24ec41941fd871220fc0fe83c98b2220ea0fec389107e0e1c3ff82e9106217140fe883b05d220c426082250a0e18dc1c4883f0b3a46ec09583c885d3071417443c9890a11921e3c2f307090f1601b8c3d07a50ba612b82550bb60e12122c22304421ec20e1c17502f233ca0c1c4351d5505fe31f817e82c700b45ae40f987421c9a00ec43505ca1582009c993003a004c00e818301f220f40e187cd02c6182c4774183803a264c0c180138026238a0c1c1c3003a1f340c1843511dd060e1d5818302c611cc7c341c3803a058c12288e305d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac1178021018a0b7c30583d50c761334010854b0742095c12984850ac61c243ac87510b3e11ac83a8eeb02a60b041938347090221ba036c18300ca04c4058802105be18ec2a5806d1f65073601088bb111a0e341c4880b05de2202036c22f0042031416f866d01ee01b445d888d071a02d4405406d845e031416f866d01ee18ec3a083f300da13341d08f8d217e02440ec846d03fe073426487330dfa0fd4834801c83b3031416f854b05661d447758f07058241a43268eba830704c403280b10c7600843db87cf03061ec41c683890f361eac11282d903520a3462086b90e821c4c83a91810de625bc0a9846d090a1efc1ea87bb088611f20c1c0b10042019416e814195f61ba43aa83c882630194058863b099a00842a583a102621edc0a082dd072a1f4457d8231128212fc2f084850dd61b8c3df86990e26167c4b783d508d63d343dd414180421ec4122879b0f122b22098c0b1045e019431d80210a7e060c05585dd04a2140c12a87e281630084032854b01620b7c0a081d9026222640f588e4826307640a080210162019416f81310a961594403881d03d714fc4dd41d9828204c403281d90042239440983870f1507660a0886104a2006c2818255002203043f14141826205041c685ff1025050601080b1018a019416f854b04a209540f5814103b222320f5c021018a0b7c2a5825104aa22640ecc9bb06de41420a0c0210162031403282df0262152c4dc88070c7a26ec828899b0a7602ac37587131f2e3e32058c13100ca00843cd87b70f8607643e7838d0716489c05887ab051a07ac0a085bf0b920fbc7e087be83b3091491381d8848b00841c3878c83b300842a587b10a7e250411c82290f2d04c6032813103b21edc3e1827b0f5503360d48021019a134c12b8253048a1ec41d986eb0dc641d4775905502a60b042cf8327068e1e9a13dc1a90042152c16c8977051a1f3c0a08c410c820fbc35a8eeb0dae1b8c3a883791f5617ec2df85c90f6215843df853b096a13d422a85f883b3076409881c7072d076603281310442008406282df016a03dc3338eeb1e0e00841469005110506ee6ba8d65061a352a0d2c1510b1904c603281310376088401080c505be0ba405a862d20a219a477281a511ca229446d81ab10ce074c099893b0ff9069600d81c70022030412b825104aa0e2450981a50762211a0ddc1c70042094400d825500221f3c1c480c1244e1ec413d8fea8263019417480210a9604c416f80c5145904c631780210f7e1714261853f1e0a1a2a058c021111a22941c5887d051a050462083ef0d6a25ac36b8f011129019603280210f8e02c440b82d7004222cc2a684d311ba0e8409888f10c6206ec44e8387110e171c1468c410d721adc3a087130c1e484c85a896f0b3e11ac24288d107aa3d3446241bb91ba22cc09888f10c6200843e88afb1f223fc437584bf01561c4c468901103760fbc25b8fbb0886249a098c021071a0e2c44e888715f60a3461440b180421f1c062806511ba22cc058813111e2076444e863f0ed107660108389110e02d448c4131816a2b8a058c7c7015b0b5c01040658aca1f1c459881705ce23c40329227077602c41af888711d621d419a885880cb1f1c056885911e213d4010854d0f2a0e84124893b092223ac3fa8065118902c6110802105d223440d584c3016a1ca47b9862c815b216447887c7102e0884010854d09a61e541d08393113a0ba431981d911a23fc437586e30dca171426180ad01621a3437087131dd61d7c34c85e90bd604c47508fc912de281428b856909050b9e3e38565102e0884459802104a2006c00880c105ae02d431686670cd63bac3748c41051a221c1c4889d05ce21641d68d13062234121d8cd13085a34b218dc3b106351e364bb87aa8f1725dc441478380421ec444a81b110f9018610b821b00c10afe26182be8edb166c224845c8ed302d41708fa08eb7029c29b829885e30bc435d474981ba008a30cc6170c2a0984330821d0c3205842ae90e304e91c760148ba48d0f1c74343473d889a15f4094401380261e0a39cc01311a510e6009843882fb004c0be45d38026174a393c01314b507ee00981fa8e47004c503470b8026407a36fc01311bd1b6e009892889e3004c27846d180261ee2361c0130e451ace00990c68cf7004c86846578026413a306c0132081056600981588c13004c54f46018026286a2e5c0131d91170e0098f268b6f004c57a45a9802640c22d3c0130f151696009876c8b0b004c2e54119802604622b9c0131d2515760098e908a13004c74440238026008a1b9c0130a110cb60d48133043e168c0aa82ed065a1b44366868d0d8e1b5c0e98319054a0dca2a8c92b22ad1416282829f157d14166c682a11a2d139e2738e848a0326c405944e785560ab46a344e18c1a3652268c5070a06232215ac25704a60ad443444cf90e221b42178874893312e430343c98a96257a09ac5cf0bf104b609a812c878f141c1e4432b837a0f1a0afc4a1065501c60af8070892f08c424b441f81ce311a20ec013056e00847a14051899e0142087c10f0c110af628382bc825b14c409643c98b5613820edc25703b50e7e2a4919287370e7c51c438381ba1b0a1a8c35120a50dc6283859c86db094412a836b921e367a192c021051a21120d8c1b10b490c8e246860a863b) (q (ReplayFast.packedGroup 6 0x305c6078c0700720c3403142458a26092c1168b791932316c18685990eba13f42908523191a321c615422d8a26092c37886f709fa1d3c2cc830d045a14842918245190e308a159c265198e10341f782a7186d09ee13282b30a2a0ad460e805304f60fac5be8cb52236314a15ac26504520acc28a803907a61bc41df824b0bca305c5e5851904f6115c65d856d082a427c20642b3993e179464c427b850609941df824b01ee159c13d886b0bca307464f851916f21bc427e85210a4630da13dc26508ba10ec6638c99045a144c186901484cb0a0c124c40d17f2321c1248bd684c70f9c20a80f704a313fc840424985462f6a114c283025608a45ff8bd317f2142c126824903d609445f483bf0a321a5437c8eb117cd09461f3846483d715b42b781eb17e10926290852317d6321c5eb42298452143c2898cc6845300d409582830451091626c84d718be2f94655422d89b2135c6358be5197508a62318c59024a405412e8c9f1932316c34f85e5175107ae62c8bde83b32fb414f8c2e83af0c3c4f341cd9dda181a0dcc17702f22db20d2cc31054e32ea0c1c0f118850606630846918b9055e22c845b195a129465b415397e6324c6328cb7113632b2098ccbd062e2fc2092c125179e2e9c1868bb4824b42b4637830b17fd03de2328bf708b9039e06a8fd081bf08a439b40dd81ba276424389d081bb122439840ad81b203743004065823611fa031c5110bca194c77e401d941a130c55d401180c61e8c00e806300ca006c12a8011015a219c06f884707120e341928803018202d468f40df81be18f442c40df8756095c12a899b0dd61b8c34686d501be200c1c780b505d2284c427820103ae40ec42940df80420e2c4228f0110ca213a00ec01d0262008200ec0630f46018c032802101be039c1c38859108a0c9429f81b1003a213c816885281cf018c2ee8859072e200c317853f05d20afc42740df8bba018c03280210a06151406f836d01ce40b47da8f0d0c5606e407b854b0a7e0c743c140f7804222744688887045a180c1d940e790b210d442940cd861e0c5c6d5406d87121512031c0630f8e03dc09283490f96054c3d88bfb0dd21d54373876b0dc6033403686350042152c12b8253050e060c0fe83c901ce055c35783630f7627c43cb415786921f2c3c98021074209243d383670b4609940b886990b6a000428f856b0b2646ba0a9c34906be0d943d3879702a61f3c1c4838d0f560cb43cd4153819a095c00f825100220cd42c887ab1b520e1c0d240f780c603da092c0630f960334010825304aa48541f5808b0f2e0d6c0a98451244e12341dd87c280c7095c12981eb00c621e41318063015a03340ec4063815a07ac066825704a604940ab827b00c61abc1b3406382ae02b40668257003e094412a801100c607340c14063848a03340f580ad024a09ec1a4806500c6060444e88c50c720aca0c0c2dd0c6a141c00f843503022264816845308cd060615988c10566141c00f902d08a61b140c08565101d0ace2459008848b03340f580ad024a09ec066806d050e060c026824484f7054c1ac835b0569098e1b18f3c82af049406680ad00da022c0c1804d04f5049605681eb019a04940ab8875127621c421a82dc824b07ac0568021019a140c09288750fba0d6c0a983b707720c8c4388fb52076151406f41258042098c3fa835f0776049430587f084c702b4066835b06be054a0f5c02105ae098c06682b303d60d940a941eb80da095c12881ea85670acc1a7834d0ff10ace0668153019a0a1c0c180cd04ae007c12882550022073616e80ed056607346d48d95061e2fbc6a542dd84ae0944160ce051c7e0c346cf4263863e0334913826306960d9c0a94263819a489c010806d04c6022c13d81828567095c128828d9a2634b41868d3884f705c49138245819a01b412b8251048a411c6cc4245805601ac33286fb170208c6714830d1c0507ae1908e0d06263652036c25704a2094c03641d984ae007c128850304aa00440e68da91b123654187856f1a9605440f38d130552369c4928d9907961bdc3a785950bba15120e6c1cd1bd616340a881e7054a34e20e6c30d062e376c6b2815103ce0a94696418384ae0944058415384ae09440a0ce1f1b2e0c3470040cd80420334098c2d701ef008416c87c6819b033407b85030a8a0db207bc5f7019a0db2079c22f01ed033628380cd200a1672066c0650042141c00d801101e62374789859d081a10541fb80cd11a2221c060897d071a2272079c0210b1601942838f130b3a03cc21a840d082a0fdc06688cd0362220a079c0210a96039c03283a104ae094c3e187cb0c76103420a83f70f7e03343d585c90da61e9c35787bb0b42121c2d940cd803600441c580c0816333740798cea80db37346c2830d1bad0196058806d00ca141c00f8011116610c446e85651f5a126c24e86410b3a1c0a058c7c700db019418d806d0f6e02c480287ce816300842a5862f1fc2489c7f0825704aa15947d68fcb0f36184410080cd070a1eaa036c0210a96039c16f8433200a22ec317806d1fc22232036c99b0dc6401445d88b704ae094c12a8fad1f96184c308820104060d1c1c2886d23722202032c02100ca02c40c182df02620504036413185be18ec2a58ede80db01940988183039a02c47c690bf00da008416f8c210952) (ReplayFast.packedGroup 6 0x2ef462d8179060e26a41908c0f04fe09e45b88be7039f425c32e90828373049426c84d702a6269c086800318b204fc0dc8bb502f200dc37781a506221bec5ef867904be04e40e88b8c837304940a9813f03720c1c1828ba704f20a145d5905f16b506e609284d909ae054c4d3810d00c2082410b819d0c46000c62c8343027e405c0d28ba704f22eac19089a902f60a145ad41a582f2055e01b8e40824b136426b8153134e04340018c59027e324c6328bc5060e041c0e88b9f04be04945f941538006316409f845902a6324c6328cc10612011480b8bf282a7000c5fb856708b2316409f815704a20a140a985b10a220f2c37b874f0b2e0c241898bde82a731bc5ff8153202d055e001845918b204fc62d8c9f061241aa0a9c309060a2ffa001c13f00c2060c0018bf319262e0437886fd02a6321c619815721020a945cf4157990e30cc29582a7197d054e22e845f02a632b40ab8c7120d20dec619400388be117409f800300c2060c0ec8061042e188c1a28c1117a6303c7418b81180e1bc438d90aa8307085c30b82090c4609e414283450342060676b8f208007117422f83d500c2085c3118261068a3a0c0018ebb034a060c0c08c910642156c35486f91702108c5f8825f1735069622f845d00c2188c10b8261068a3a0c6498c65064206941e5888f0de10696649845f0a2a01145f9400388ba117c32586f10006324c5c0842317e6097c5cf40038c961bc438086ff00c2188c10b8261068a3a0c1ea81a50302316c63083cb079a13e4001843e834b1c1432c83210ab504fe030821b042e08241088a010372073c62b824b1816069409f8c7c834b01841258c0b03720694639845917ee322427f851107961bc43258c7b202631dc6439081184e2e441508c3e849706e40ecc3d504fe0fb20e7c1b907aa069403082110436085c1048a0109b2188c26b825717ca046c22e8c7d1d0615f4234834506e60184108821b042e082450084d509b2135c1f68c7b00b200f426f8023167a100483e41b9834a018410b84d90c46135c26d8c751e8a0d140dc8c5703972f94741845c837301846398c7501ee0fa45b68c7b1df201240e58c77005a0f34378871b034a3bd463e8459191214440dc41cb80c2102c642850d0373446c61f41a580c2136426b84db134e005c0d283e518e906960308c730422086c10b820914022ee437786fb0cca1bc432584d909ae269c00c80370c4a135426d81a504fe31ec3038c0b09be404c1688c3f18ee321c2058c27190a0ae42ab8a86834b0184108821b042e082450081b9210e2db209fc469030641ec832413180c2086c10b8209042228045f98e83024b324c63280f98a2a0c1480a40c9807a0542030c27d00c101b601b813a80c30184141806d08b611541f383eb024a03e46438131027e03245d58bbd17622d6c0298515223504fe0ec8c48826330b414f8c4481f30184851840c819301b4104806108b6187c1088c870192429c8428385210207a41cb40c9990e0184036828308b611541f38125069217742fb8415210203e406481a481f330ac1538c988193146c01a824b099614545c086f10dee1cd40648c17054e3002064c6a50c96044c1df80530a323aec1ed84fd08e211bc06485750ae210f426484c70396073c27180f9073609b2092c6250436135426b84db17a62e9c5f38bf117d22fb41268037077a044c0298519079a1bc437a864b0c921d3475d83db202602345f589dd0812321c5fc851b210a0b4c5eb850d09fa1774147843d0a8210bc5404107806e19d409f406d80da136426b89a7002e136c143921880db01b40928131020d09461ea83ec830711a475d41319df20054631412581ee041e14383ec81ef135c26d8ef9002a181a036c21b04120a1c0844061843608240928061020e042405b83eb00ea117407b850708710186143812503060f541f68197050601844928c0318922d9462182510262014c848806501da2e22030c12504361894168818307aa0fb40cb845700c2098c34e835f1d16181427f806c84c7004409280610c3e188c2c48373220a2f52098cc5317b60c3461c412582620a0c312821b05a2086c23283eb04120424231843b024a094489d84d509b6293416c891a84a324945ed9015188504c614184630876049465a8c8f17da144c80a412589ae13640928be502622f0a0c1c283030632a45f48c8b0a2600e45bc86fb0d46094480a9077062e31745df819700ca103c5cb8c8721310946654851319162de437d86a30072117462c907718b9060e14184d709b60fa477c83e700920054232845d0c0e3164116825117ce2dc46478c5b0a260c340c1890484a33be402483e9050614441148bed07d22d7c77c804922362f6a114c51107961bec351825116d208a48494251807241da116c465183a2ffc64f8b7d0a2a08a6848904701c605c48824061845a01841148ca880c308b403082291915018611680610bca329c114c26308190186132851316f21bdc3a78229048a0944231845d07ce0182128cc59176a10345fb825108290916289830d170908b6132822907aa0efc13d82b30a2609140308bbd1756118c5bc851908763164116856f1769018610d82170c46065c1f58061082a1034020809f2102140c011814702360d1c1b3816b09610ad601584b2848b0efc22e80f7087631642b382450a32))) (q (q (ReplayFast.packedGroup 6 0x367a132c85f10b638f2131c2e105ca2aa212cc67d0cfe19ca128c3170b19092e3d08e2e849336946f382a71c8d08a62568228845b144c01a8be08453351470e41eb92ae07ac796421d816e008a10dc3bf078638b210bced1081108466fd836a84133fcc05585051b3e0a946f141eba08631e20eec12505fd07662998408839f174c25d41cd9b4635bc1858e0683833a8c7d78be4837b07040de802282cb059409441cb840a402a0b0c3a702c202320dcc37b1d45017602e805b011906962178906833b14541e84199861e43c20cac4e91e1e43a20c3c48d0c6e45dc75288bc8307060c0c3817b02ee353a0c3ccdf02f233520c1c90d19c1000e0018a20822f000c08b41818006149a0aec0030efd0256001809482a7000c0ae413f8006160a09ec003143d04ee0018a308273000c0c3413180063962092c0030b0104860018ebc8233000c2e5411580060482086c0030b5101560018054820f000c08c40f780063a62048c0030c510236001821c80d717dc1cc40618006077408b401d8a220072028c9071206121c4854049801628d2001c00306ed00261478008803b0c3c7a4400380060fac001805108b601ac64f806118e60074189804517cd0076046806b16e2000c028845b193e115c648806118e6085c30b82090c46007415a8be704f20d140c0401d809201ac5b8804f0006014422d8c9f09aa135c00e804503ce2f9c5ca8513120a03b4647408d80d62dc4001805108b6327c22b8c9100c231cc26a84d7029604945f3802b062612cc00ec01d098a12fc505406b80060fac046800300a2116c035804517fd01ae07b808d00d6000c028845700921444083827917e207ac5af804f005a1d948488f110de21bec0858665210e02440b881150219041e0468051020e144407b808d00d6012409281eb16be00b43b290471e221bc41aa888e824b011402840f7811a014407b8125008a2d7a092c06b0612144404680510092013c016876521221bc437d86a50cca421c0b8834d0ab6041c13c810d97be01945c180eb17b5041e0228bd281ef0234035800300a2116c0248bff16fa00b413c83cd183a1bc428c90470d4a0d34476408d80d6000c028845b0092145401c8b790df6199480a8313060a31bc07b8b7d210e05c404640f7832a02360328ba30556314a035c00300c201ac1f58b6c80d70144030806b008a2f8a035c00300a2116c0308c890a221d9437d8665005a01ac030800300a2116c644830d18ae0124027908700d205c40328b9101da31ea035c05100c2011480b8be280a3000c1f5805080a73ac4378810b02220232028c053042e0184311806b08c631641a180490436185c104819901ee01445dc8b5b17823b5c0848bb101e21c92048c355210d014662c843b00c2135426b84db01222d5c6448c570a223ac42b78757061e04440838f490de21bec37b80631722042c3a78c85081631ec2cc805118ee10642628b2a812331640488315060e31ba048cc5909aa136426b8091021a04442298b6918de159c0ba85111d6204ec37b81c70e9e451c4c44091824a024433886f1027a3ac40ba8b7c824b2da463781751d2902460858091011b15bc04690f081232df40ba8e40811b14447588e950dee0d5482b405380c201ac2318c5900920efc26b84db18e62ef464f8c5b062a093c088856f024a014c5b8804f02ea2eec09e83690ce219dc3248761011a1dec64c89dd191a024404b8b950d9230aa029c11100c231cc18a804904fe303c28c8053064242bc36086a704d504965de80f7006a0a145f3406b80d603dc1f5800281ef03dc01b802d16b503de5de802916e101ae07b812500d62f9a092c0f7177a000c22a8c9102260184639804906220fac5b88175039d03de03580f7202e000c22a8bf1174e044c0308be300060fac1e68b5f0df605d45c740f780d6018407b8be3174e0c1c5ef90a70bee092207bc061024a0c441858c57214e17dc64282a701ee309a092c06117720c145da90a70bee2f2c1538baf01ef321c206406b89ae136c12f81cc8093000c1f3806118ea322c0358be901ee116c22a8bbf194200dc0898049024a1bec33c813903a2097c5cb412580060f9c3778bbe80930f9c0ba804881ef000c1f3806b17d2322c0308c75195214440228463177e3164758831518ba1bc437b81110ade042c3a78e9521e20d542cb406b80060f9c645806118ea145401c83d30df61a8c8529015177e0c4c22d8ca880930fac5b9400380c2085c26c862309b604fc001812502a63d141f48ef9068a01240ce80f708b2060c0dc81cb00d600e45c086f1021604c45ba8b69034a2d8a098d06d026101ae6498b7102f600ac03541cb8cb6199408586fb17023e9c62d8c91034b0c84182811481ef054c07b83e9000604fc0d2825f03732fcc5f38fcd20be2d7a0d2c1531df204940308623042e136426d8f45068a067402480f707d2000c09f8259045a08a4649904516e1067626c84d70395054e001813f00c206740d28c5d060a054a0d2c003024a04fc030821709b2082431184d717ca11740c18e8318e22fa41a2837b185a09fc0d08065054a2e5a0cec003191604fc030901702a7060c5f44125800604fc26c84d7134e117c086801718b23be46458bbf18ba0c1c0d28ca2800704fc030821709b2082431184d7000631641a18153033a269c08681250372) (ReplayFast.packedGroup 6 0x9f438c835f04aa0574847837b09fe16bc3a280fe830b01ac0c280570e3209fc76e4185811202f4035824104be0a241d180e5089e042409d80bb099901ce4fb82d9142901ae7ef806b0476021403981850312079c1c783a503590616035849f00d608ec042844f0d3501ce035823b010a061412f828904c21984039827101a6046402b8f9c80e701ac042818504be0a2403982610cc208ec0c581ad82a6145c7a780d10c010616035808503963d3a0b2c13d027e1182039d217047602143838f150512085409d406b9fbe059428b806b01a61e042a285f70026061413f8072830b145c0b2806b0f0215142fa83a90be2102c07281cf089e034c0098f81017a0dd421480b7017617dc05580e300ae1c647ce8091072a0494194826104f209f413782710d92167c7a2802306d20fb40948f21090a04ac0d6818503aa1a5c327918b12a2272a0c2c18507920b8c2ac8b1d0f0e2b420d6cdb30a42397c72d8cfb04b6441a0c2cf2107c6138c0d682e3085e2c1450e9125161501ae044816500d6121420580e50156145c05e81cf030a3c0c881406b82ca02f403582d588ca117408e91f48573060c156832d069905960b28fde82cf033c1ec41658112145c0b38165017a015c7ce83e714ba0e3c1498373081a0fc463c4165817a1a244cc825f02ca09f41b78323081a1d6c284424381de14240ba841082cb059c28b83e7089e039412f80b7017a02ec05582890d06008c1218d91071e0e64179834702ca116c79c4243890a112c0c2c2b909960b542624167816e02f405d81670a2e015c0c287191f3a09c401183ed1e8a10a4799844d08ba166c1cc418582ce015c121825f0309090e12180e70212034490c4185830a130c6c7416787ba3f7c044849302cd0f8e7a084a9085e17f450e41ad9e4206b20b3c0bb016e059c13e83e30abe0d9a1f1c51707c6008c3be836682cf097c14483ed00ae145c05d80b707c6008c09382751f3a059c3938293071d059e3a18166824f049c0c645198c361462290ce651c9a398c7358e670d7a1c7c77a451f8656183228dc1810a89145e01082d90a2d146629c843c8a2f008416a889c8a1f176c8a245098a1237d414f8db68a130ab48ac45059d3e02741c3829489fb42142a244f98a8610f21fdc3fb0d5513de12b802289e30cd416bc4f1129e0b5c53244f185ca0b6448f446986b611a2274ceed0529135e8d284d689cf453417282d91259139611b835f1dae184c1c68387008a151474b84ff001e0c0486c834289c3124c23244dba27a0b9416c88f689b3364c89d44d589aa44ec89e8133234d135e4a282d714b1135617282d922a9134e7518462823f047c1c244cda212184c32191ed06860e5c179860c89972a1c5018a83151a44944d144c7846a07a215cc2e305b2131c15c8a6f213a29b2263c2e305b227ea262d14f057103be07782ad19b5130e3ad840c86df44cc171836e897f408449b44b3887a0242255c59109cd11be4db846f0165066e06d819a87a736dc1e98d7a8953346c58f44a585860d1a24ec5290baa0dca248c32906e50d564da83551529122e27f829a84332b4410c8b1c808f02fc023416f845623fa08ac589022a11140b74483827e118a223c0910252111c22685ae854737dc1518e6e89033c6c1cb447d9f3a1854884447185f20e142ec83728873400c11e84390c860e5a237ca0f1582449455e432d865a33640bc8d0088db342c664817919a10d461a783590789066e300819a835b0f248c481ad14763e4c5a641ad9a361cbc1a886eb152e2854570868d03590efe193915d064a0b741df83c488d711ac157834c88d7342c66744699a0e0abc6bd44679e661032228c13f0b5d0efe0f6848d077d11067768efb07123f3a150cd070542357a21fc39508c510f62d5837288730adc01083a905220e042ae808c885b06bc17280518e2201420fdc1fb09750f0e1e188f8882311042724401827a25a21fac53301210efe7ed86cb0ece1a5c88041ed83da0b8c1df43f39cc20ab46d843d59cda0ab46da43d3861639421e8c5ed1a060abc6aa43c993d2043c5a840ff8176008a050c5af012101f605082cc80e71c6430e862100e601f406982b700420ea488880ff0a1213c408a8588878b24f41728ad287870b944db43bf85ca25621d8cdf3053e36d21d6c3ad07610ece6d9829f1be10ec66bc89b4875b0eb4558843112710eb6172842f12650b866dc829f1bed0b7617082e305b90eae47c893512ba24da173c091070a04942d741218242078c0ef82e687430e041c7439b870202947e74395856e00841d485f50a8604fc1b940df85c20b8c06f8944872717c42fa809086ef02fc1cb436f85b2290a10cc3551395081e103821902110db63ad841086d7062c0c8808c869b35ec67e81771cd9098e193915d0e8e0d6c131434b80863b4a19dc09b01810c9e19382e323390cb60bd81751b010c9e47f82e513990c9612c82e50e490c8e1ad835705710c76249812e863736ec6718d8704d203c46df400782ee0cec1e286fb000e199438e42ef82ee1bbc779800085d3027429b8f2d20861022173c16f01190b761a8894484d3013401680690cb6199435286fb04d213dc3b242d39e5619ea15cca7305b22c7a15ac00b0082265413a42b38e160232147c11b0045094612884e084f70c4418a8da884db174c0ec426b8622)) (q (ReplayFast.packedGroup 6 0xd2a0b2c6010d3501a6034841481bf3ccc20940698076015c034827d01be0b44109820500d6035c631849f0d3505761bd82fd09fe42f206fc03b00ae01a413e82d101ae0b3435883a901be123c1dc815d02ca10042fc806b002200ec034827d00ae0b4410980df07720ea424781ad000602bc06b8c6302ca0b340ae90bd09fe16bc23b812906ee1ce20d6c03b0752037c034805704fa0b3416880d702ba0ee42478165080201ac63180110526120c1b9416580d600ec02b806904fa0b4406b8c6301be123c1d482cd02ba059485e84ff0b5e0a1c1f6847908bd059601d83a900d2015c13e82cd077201ac008829302ca0dca06fc06b0076015c034827d05a2084c16688d7002245740f683270d2e037c813818785260dec21e834681bf123403580df078a45dc0c3876f0e8244840788953085e256a034c057007601ac0088243052a01a40d6827f05a2081406b83e91dae020c1f5808b0c2612542168d18835b090c0348d11052a00ec14482c3035a127c0cf814d029610e20d6c24300d200ec2568295091e01ac8af406980d2022c03582af00d30a5402b803b00d601a413f8753059a0e1c813406980d600ec14a848f0486457c0d981ef07ce1dd41f981ad01e2013c01680690cca1bec77e8b811b6d07be121806b00760a54247915f0366142402b90e318c60ae40f783c3035a0ad485e84ff05fa0f4c1568dab06a60bb417289c2856b14241bd83d3055a14346d980f111a90a5614a808b04860ad4256806b22ba00ec144826f05ab0d444c542b5852a022c14a806b055f015c01d90e318c63d4a14ac06b03da4574121803b064e09a4131848d05120fac1ea426980d6098413783be84870a1413c81cf082907be03589bf05ca23ea04ac06b04861a7201dc095050e0a1401d81ef095900ee0358095050e0a1434e803b0a0a14240f7c08b013301ac2a881f109b50256035869d074602640f7828306ca0edc1dc8d1104d20e341c48095052a082c109800d01ee13541e8426980d613642a880570d3a0e8c27381d5095507be04c806b0d3a0e8c0f7823d04d20a2468882a3055e062c04a88a9070204ea157cf31132a04ea151c23d07463b1c78a813a84d301ac34e81ef2006190c27386110c2602642a88279008a3f5c79884d704d20e1c27884d884d301ac273855109b23a5c1cb8591069e003469f90a7210a3f4a0f7c09900d6154426d81ef095a07c61ad84d883df01ac26d80990aa21a7413c804503de0e341c384e709b213a416b859106b60cd415184d7214e07c20f7c06b09b6136426a8468813301ac2a8869d01320a0c1b2835f09b2441426b81ef08221354121c38d070e13c427341ef80d6441426c85510d3a423c60484ff070e0e242ce84d509ce164423a409980d61a7400881ef047a400c0e782b5223a186404c8c63039507be03584db039e09e40f7824318c6096e04f840c83df01ac26d85510d3a14148478c09008213fc1c3838909aa139c26c859d0b220d6c6be41cf84be0a220d9ccdf055a33f20d6ce5d055a36ba0c2c13d090503fe07f846a81df04ec14440e784763092042c3a3013a47ac0ae407580ea3fba039c9a10e2a2a22035cfdf01ce01ac02081e700e602141b280d3087211f2042c0e7008201ac0398365010a485412f828904820e8c7a780e50c1a04ec08d836080e7039c0f38041015604ac035805704820e8c0718065030a06b41a4828704fa0ee41af811723ea3f8410680d5003e0474077853b1caa102c23884b7072e17dc2f8854305aa024439384850b3e01cc0e782d9133e26844c1909d134901ce0d982d900e607bc53c839f151101ce3b787670d1a1a0436a8073043e442a039c9ff00e627d435d89f883df18d42dd41b383661a3c51b8a2f12ba28ea077c1e723ea047400f83b90692019412f80ab0256130c2388dfb072e16142fc8cd30b16116c6c780ef099611bc12d81ef131a270c32889e281df03bc16c855706360a7c6fc82691b95096e265846f03de12345808a3b0ca22d320f7cb4915ca0bc457e41cf93d2462c31b89ee835b01ac073804103ce0614032825f04820e8c88486130112039490a828902761b441a1418584820e8c069811681ff11b4157832c81cf3f7c03580e7010a0d9490a80bb016e1b6a073c0e71fc201aa073c0bd01ce01ac02b8185050e09f438c835f077203fc0728e5500ae0e8c0d683970bee17c40488463092611420d6c05707460e240fa82e281ff039c07f8fbf072d03fe0358057030a0ee41d1838903aa1192073c0bd01cd03d6288851510d6371a073c06b0746015c0c283b906be03fc12d8397035a0a0c13e8719039e37ec12080e7069202ac07a41ad827a17bc24980a081eb121409a82f90042133c0d682d902aa11bc40b81ef01e90be62c285f884b701ac0c2835f00ae09f438c80ff039e0ee414382410746039c072844f02a6015c12d837f05c7124c173425b8a1e0e140ec840c83ab04f42ce41cf80ae0e8c04e815d211e13fc4b440ff80d6015c0c2827d0e320d7c1dc8283074603fc60483970006363c0c28283050e03bc2088177035a01ac02b835f077209041d180e5089e042405d860d0b0a111a07fc06b0712061414382830482042407f80ef0822363c0bb80bb035a183417c859d05a906b601082d90fe903fe0358241030a0a1c08480d10746113c0a980e500ae) (ReplayFast.packedGroup 6 0x2c1a0d2c1a513aa10cc4f4435386a616447d140d981b21d221f8c42f12250fa620784210c0d0f8e1708915086628a21ecc6091e5d0f5605989af06ba2a821e9c0bf017215720c5c18b06fb054c258433f86fa0cfa1e2c00307890f4668280ed1ad90f2680b8d12878b35cc1e1cd5b055234121e0c32d202d0eee34383da876b0eec1e083b513950f061ad835716390efe2e8838e877702cc553835d13690ed61ac89ea8767088448343b1845e089447a43938b360dca0e1cf230726070a1d6c2051edd0ea62aa8090838738640e18d6e843b02ec10e439fa02e33721cace291ad22eec701439382f605e466b43878a860dca0abc11102ad0afe29f862f057d0e061848d9486ef1acc212437590820ed434b8b5086a70d4c1ba897b08662cda1bac42f086a259a1b7c9c9090e273a134c1a5086a1caa0f2c2691ba902360f281e101190d86310851886a725fc5a984311675025e7188dd71bd6025c71a43519f5e3a8a192cd6b064a38c213dc27b1b2e359c18b8e1e869f0c146a5434d9ace387c1878e0086970dec4ab4345938e273421789ca866b0b945c0432d9b2e359c1858e00806714bc1fa402f805e00dc0198d0484f709ec6a583131ae90ca66cf8327a02e3882192c3171b350c8e8b08a4d126610bc49b426b84d635b218dc35d24150c667108d9f1c7e098c70a42f982361eb20d2c909034a240210bcd6d062e38fa0ddc21703750bc61d384b285db024438c829c85cb3adc1ed42e382be0e4a170ca2b122e10c451b402f9a6200bc6b442c3832a3652124c0030491092e001824a80a70c3c02940fb885e03ea009c2c300250b760019024832b00dc0ca42d98006430a16bc2c30b4d0b562198f8c8587471c00842b9810601ec044801100450ad61728a2c855f352c6ad82a51a0909b61368498855b0ff44d342ab9b3636746c28d9f012e3622128cd691b320c2c70142359c52366418b8d6884330d0c8f6857282cb0594129833e80bb189c10c405984c2198402c80e500b9085e095825082cf085c1b9413188e60e62081c29f0689040605e82351dd204045d981030262059a151c0bd1766131a150c2ff21d50a7e3688100802b00541f242979c1e384c70d8e011c2e226c6cb42959a720a4e6d482a51bd508c61188d98852324146cc427f800634c46cc82a51bbd09a60018dc91b09098e18990168487000c48740978a4a025c20c83c1202507be00181ee847f14d414b41f180062e1c62782b117b107be0e58e2683db000c488415f97a2057a0e5c0030f5d06ce6d190171c4506b66cb90171c1d060e00188e682bf000c60f8f6d170d036e00188a6819b377c69882a91c4d02660018ee0812b000c7b4406b806e352a01dc6c91299000e01d806b0006025413f80af11ae004402b82cd00fa3bec24e829107160e543a98498812b000c045806b00060a1c34e83bb007606b4142855101320fac1f48d15076210b42af84d7012a44140d940a5844e245204ac06b09b2025426a4003807601ac0088003014a033480183650c2a190c0af8efb05120b3c13880d70c02072a066c0a5000600ec0358011019a09f402b82cd00fa0b4477d84eb0522036c300843e819b02940669037000601ac02b915d02be0b3c06b81cb18c6262c1a88d14819b00ec77d80a509d6000c02b839519350296001806b0d3a0d940528289093e0a8a052c003093e294a001c03b00ae029400180cd04fa0b3403e80ff87123bea066c0a50006123c0c1806b0512098407f80cd22be3452066c03b00ae03fc16782051dae190c06b81a7077601ac631915f09fa0b841d981b308c611947d1843b1d82121424980cd075903fe02b803b0a5a3bec2758395071a0e2414d800d003222c2001c0a50746015c0c1803b00d6136c2a881ad03da0d241dc835f09ae136404a84d501fe07bc1c482d700060bb44b986cd0d8e0c6414f82ab1a4107be03584d9007606b42a884fd117e139a07fc06b09aa0ee401d83a300ae004488281ef0a8603fa0f7c06b09b200ec0d6855109fa139c2c8917c83db01ac01d81ad0aa2136c052818303da07c468a41ed80d600ec0d6855109b61364882835b036613541c684fd09ce164417041b39abe0a7c6a741ad835a3bea052c057030601ac34e832722ba06cc16782cd040a035c130827d04d209bc16e8325078a222c63180a5090a1e1c31584f2836701ac34e83a900ae00ec008852d1df617d42f88091087a0d9c035803b0d3a3bec2fa818305123eb413441ad95860e2434e4183807601ac1418279008a060c02b82cd0d3a154404c825f0542135426c809509ca135a0c1c03b008a01ac77d84eb08821a7402b843e82cb10f41a140ff830a0dca052cce7053e060a034c0a5222d00ee03480ff094200ea0afc28504f201140e582d0807701ac03480ff047e015c01d801102be09f4168821301ae036c0b2415f835a01ac03480ff127645740d984ad02be0b520d9c285008a067a0d6c06901fe08fc02b803b00d600448718c6309421a6c109855d05a201fc13e819e81ff01a424d806909ea06b40348057007601ac008832701fe34640d98229050e09f466582d102ee08141e8903b0e460e620d9c06b04c503fe1418285008a03fa0d6c069093601ac02b803b21c6318c03481ad036607b413e82d1040a13ba0f6c06b07760ae419341b3a1b61d4a0d6c27921b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c618790f280eb083406c401f820a09f400f804100e202f482491f5089a0a0c07183e7000624940cd80b1055608c200fcfdf024604641dc844f01ca02ec05b81450be2102c25d8543048201d400f411982460ee41af81192142146c27085ae82333f7c09183b906be09f414180bd072e3b3408c83ed1dba118408f8ec1010a000c47481bb0341046676e83e701ce038c249811902dd048e13e81231fbe039422780b7017602f420583991f0a11942a185f507ce1a0c00fc46309c2468400f82bd027d007e1b9801f025d048e7ef8465220602f405d80b704fa0f9c227868301ca01c485d840d0e3229743ad81230c220d9c1c78131065613da0d0c36901c6000c1cf846d005206820d1c57306cd068623682ef02ee0e520cdc39f10ee0aac14841818bea17c4200414584820ee40a990cf081a048e09a81d90bf1047e23c857f0b5d04660678299058e13fc2d782ec81eb0bec0078e9681cf03d40d1405f84a6017c0114087877e17e2038c08701ce02f403840e780e22ecc7dd40719196021c0a280e7024608ec0c083a3093e01c41d681a11e2a0464801847d094e073c308811f072d06060a2838f074a08ec073814d0246127c03883ad1e2a046409880b7051d05be0f781ed220e092a0a2c0871ea6039e7ea820d019e0344073814d03b6180412a83650261039e0918fd501fa084c073412d89820b72091c0870246127c4a34123810e0d940918145029a2ecc208825504ae04c2092c5110ca5048e11d849f1285046e8218f2d0536175c25a40ff892e05ba050c4970142089c4ac40db9c4e405c6d340d9842604a406c40af843e0eca050c49702de272a024c4731c510036143800d09fa166c006846b09f900360068049012f19bc27a90db0731012624d800c802b09bc46b400d8092003413e83ed01b6004423285f508ba00541b1814b0312063c760838f06760e9404b83f108f2060204bc5f50b0a028420788f3025a066a00ac5f50022161413e83ed06ce441407f86af0a860bc41b9876d0029012600880db001a16141f683a306be0d94321838d0022119422e9105009213b404b844508f211ba04bc0a107ca16dc1f4400d893e025c1b380db0be217d4242801109260f9c13e82830236115c882800d1f3605a48738543028e0a641788373240e0e3a006c5f10bea00442a184f9081e0bc41b982d30b1202bc17a82f704da3cb400682ca8237036c2fa85f106ce000c49283490022118c21d80ff03760b0c13981c71f36439c1c7854309f20a648fe40ff874e468204bc49301b60d941c485f1071a190c1af83a30bba0d24008827d07ce0a0c2a183730ace046c3b990e701fe000c0918621012e115c2164097924a118c0db8ec10586121c04b8328824724940928185025644141048123016208c4146887703a1048e1cf83ab04fe03b41e4411b823602bc03e8ed10006048c0db82e109da434a0dbc43108c5048e191832882370e8c00882d301fe04940c29105000624941048323051a02c411881b70555036e00890a1092219ec77d81f501b60d8c1b2864705420e441cc90eb0236048c20382e681b712448508efb0a8a07d4008867b05060fb4234820f07460d7c17c851b08f2000c1f683df03ba34a488280db041211441a982928923124c24f846905f21242139c32304e512560dd82c285f342841d1835f0b5e146a0eec2f903b9124677d854503ea083a235c011070d10062a18490855721dc848420f86ce0e9c87541d181da424204bc1d10816030404b82ab004a288a0e8c20f03a20f2469843f38802450421a83f282df08bc0b741dd88d60772186ce451c0e0c346d14487890e38921cfc39f19dd0b0e1618d991ad235fc70142c3a02e0b0c6d44487a02e369200ac40f07d2108400a433b83ce0aec020838f0676284a239d0171b5111be0c0837285c3441420741b788e603b40db40a1827e0282161d0170586352a149c2930519005e28783331d85002e005801705c1111e866898687f733fc6a180eb1c7d0abe0758d08841f000c1574061841e01821f8c7270f09016e47e805a83e3126c23240a9817202a20afc15f03e10b1e29882c6851f095c147411584260452173c3a505cd07ce18781f2830f09540c340618402018207fc0ff15850f8e1fd82e187c211ba12cc2e107c610d417083f107c5004e850801280bb0174392843504b10f5e1f58288828f053c0a38022876314ac2a2427381660f5c2238273044e26d218bc3171bad08ae11583b0858f0b1c6fe43d78166118c232843b090a124c1398aa7136a2adc1ba83d71fe909ce0bf89ad20422a8a0b4c07b04e605a41c143a7874e0ccc0c0447588ea34d2241c0d908ef1acc355405b884e016c13a447582ee333218bcd59062e3612239cce51a3e03b46f1405583c6077c02a447186a60c8a1bfc33306fe0242237c0d9085511b66a590171ad111ae1d282fa87f7008c06c83fa880310044ad44698772191a21cc45d089a114a039c07308d210e44d243ab875602ca228c4510a0111a603987150e4111461ef8322880310044ac444d8e1e1192223c935097e23e2220c2d7089a0b2e20e82ca8873121c246899c88633b040dd442d8c0a1622214c2cd05ae0b2c310861d083a046c3d44419883a0b3a208c60d1ff5066e16582050426035c0cd4401885e10d44a943f59d063b0422f43f38866) (ReplayFast.packedGroup 6 0x1ac1ee838d137200d4050858b02fe14f45b7859f01210076086801c806f043401b40c3821a1a4a054c00b13720e3400183dd006a02841da81d10dd619b437386cf00d6162c05480910b3e2dbc29e8b5112f2035c13280ab05b6414454480c303f200545228ae681af097c20a40a9806a002c1c689b900060f7405440918be617bc04840a981420ed40e886eb0e2602a45a88979166a0b547cc86448153162c3c7407d83ee103203bc2291b2e383c0f383c080d7002c30a862107ba0044035841300660e4a035c06b00160f7400886150c4202e4206803321a610141b9406b80160f74008854f0725015676c8412806b0f7420a81e7093e08cc00883d30d35009e013806b1b31009e01c80351ad1002e005838b09a6002c1ee807d071a1a7401389250391009e005838b00aa009c1c680a904be03d403b8f21024502a603e83dd071a1a7202ac38b00160154013825f1d2e436400784631d4606341a181650b5614ac05440558016009c79c838b04be0152054c96b08a5015686c84d30685002e022800b0716079c85d8f3900fa05540e0400b808a078c0ef807d07162b0c06b802707ba004400586210152051c02a8ea901dd002e03e838b1586035c1ee80110152002c0a340d7871601f456183dd071a1a740138045063201141ee838d004e26e41f9832303ce222c1ac853c80fb0e2c03e802707ba004407390bb021e035c166410f804e0e2c073807d1e5a04940f3841281cf039c03e8233004e043c0ef814302920b2c20e82710272057c0b683ec821f01f401381c700ee134c0874077846607a486c820d00ee3cc2087c00304be09ec49282c281af0b3c138821301ae022c1ec40e780fa14b436480691f7501f6013807d2176154c1c580e7206e3cb47e7896b0315039e03e838b004e000c2a990bb07ba0e344dc80e71e42385419181a70076053c21440e780fa098485d853b004e000c2a98547071a3c8470d80e71c3238541ee838d137214f41f984df034a07f408740e7804e01f4001838d1e4209c4164838b0aa60f744dc8e150646069c249812080fb039c013903904de3ce41c5807c81cf039c1c5818103ce0f7400884131e5a1c8c1674181871a3c84073838b004e17740e380031c3a387c6b38e0f0a163d6c0eb86fb1c021a8c07a822d1b2d039e21f838b00fa09c41ee801103021c8c09040278716009c75181f308c5009e01381f30006071c0cc80e7092905666b68e2100871c5c6cf402783320e2c79c8277050207cc1ee8011071a009c86c815906ce134c1a3402783320e2c79c81f307ba00441c68043004e02e41e981a2804f09dc2318ea3068e009a0f9c19903cb079c20a41d583760cc413d41c9838e12520d3c4d3069906661ee800c827b000c14a4127827a0dca086c003083d01fe2f2824480ef01c4008807f00ee049a084c05f021103ae075810c80ab03ac02a411981d604620c0c0eb0301007e075801e81df03ac077418581d60dfa046c0eb011900ce075803282f703ac0ea412181d604820afc0eb06d5054e0758152827f03ac09f413d81d604f209dc0eb027504e60758138820f03ac08340f781d603da048c0eb012104b60d5812c82ab30241b641378b863e72013c3671b22009a093c0eb04660aca092c49f0af103f600782f3043103ce0fb847681c73e6c3ad818481a3082c19f405f84be034c261805e819f000c0f2405f817603f40f680d101aa034c0678205041a038c0f780eb000603cc027804d04960f9c1f288e9024a361413e813b024e017a092c0030a2a23540bd818304fa2552079c2eb212214546d340c585be031407940ed834e1ddc22340eb800603ac0768b8704be0c0a076c0ab097a057a075c04504ce057a058c111026d024e0ba8c54811f34dc0768e3c809703ac0788d40803b15bc01481251d6222d42f185df0de21bec33c801c806f00dc1de856f0222081c1e78e950e76178c2ef86f10dee087c0e4810b0e9e0664058905d02aa2b142d186d90dba1b5c36781ff0e960cbc047851d03e500760ca801d043e042c05881a9033204441278037077a1afc10a83790412012c0498648842b1b643b59176841f0fec07680f11a71082632a877122ed049609290e8840f142c2cc8f4b079d07760ba8000822f099c08b41db805a12ba030c20d00c1076614e8fe281ff190409a40a18142137407f40af844a02ba08ac21502290746765837483830b8c4ab41b784ce0df20d3c21f0442088c47f41a19df613ac02d40c19d020dca013c08b0805009601280c1004d066e0018d74825f0c14097418b98f20274207415183ce0516020909b04ce05140a841638a1a058a0b6c1a7011605b41f2410d80e2004408686de830b1094163842680b717d402d80891fbe061400f81ce830b0224103405b811201c412985a5031613fc080810500b602ec20582f103220f9c356826f0aa9016e0c58089020a102c04480e5020a02ec13c825302020984330807103220f9c249805b04fa129c0cd818508c625d40e08130833701c4790904908ae000c14b41918b7a11920c5c253070d05be03883448057144c0159094828b0644038818a825f000c7064117a20a079c0c7818906f900f61d18071007a045a091ce1b1ace34bc7078e010eae387a01ec041007a041208fc2fb05fa0064245411980660ea200dc5030036102206cc2e50799)) (q (ReplayFast.packedGroup 6 0x8c3218011071a116c249849f07261054206811104be0d7c1088fa306460964078813306b60372011c011210a1054011840c815f126c00d84850b16041c7d183f300421a5c2dc8003075d01f622a83e72146103420a80e305d1008e04f8167227e102200dc07d0046166c00d90a3094e119c044809301ca04c203ec45b01120a8a011c01b0112167485385070202043c1cc401b801a0f9c044841504fa116c22780e5017602dc341801b06e201f4011401b87ce09f4044844f0d06003420a80b7017602f4072845b081a024c22a859b19a604a479980230262291c00d40a5845e056a041cfaf1f820e3a03cc0af04560292009c00d010613f423280131dae020c850861100b60044064814b072e01e40698efb0709034e745808b1d8d0326041805b220a2f72009c0d3047a004c11b813f089a032209fc08309f9034e85184648107001c2fb86431dae08f400980830321004e02d813f07da428c1d891f321423bec009840f242a1194226804500ca079c020848308320a2406580d320e1004e0cf823d075a3c547638045002603ba09fd2150a86190c80183730c8617dc003805b07da3efc88284ed0eda11741f4813e828713fc29583768153063c123400d801a016e851805b0112007a02dc05b01520f741cb40a9a3e602240fa80a908f6163c0d080e5020a02f405d8399048205ac28f80ee82830d54059413b80e2063c0c481b6822313fc2d7803281c3044419080e0807300b401c8cdc81fb01dc6d44019803203f2030c04100c10456101811480b717dc02d403d848200f203cc0791e290426084810482730e4409bc007071d04be2f3831b136e0d644f740e78282039c1c08da88243084c252411987ee10e2087c2411dba3f7c22780e52212073c3098343027504360ea8316820f000c021407f837e1ed2021c07f1ada010c71c810d020e05e41438e14820f043c6cf81071c7e01fc7108d6d033a0462087c285021b010c71c807f1ada33c40bb8e21021e010c71c807f1ada33c40bb8e211b3e411c6e9827d1c2a09ac80b410780fe05641428e21008638e4678896d0df619941418e1503b6048203fc0451c7604340978d9f1c4201fc71b8b810de21c6c0218e39012638148558bb71c56128c0838ef51bc638cc12a8f3318f2029c2bb83e1084202440bd83b9028e0e62083c139020e04da09cc5f7026f0a9c71e412f821a367c7108e15202e0c1408cc0931c09043603f804308b9020628983130b624164015407f8102367c22c8e3f1c7638f47108b810dee1d3c03f82a71c0a06e46f1408181021164083805b001902067108d9f1c2a098c22c8e3e808702046b68457008502061f58cf1010205d470a82831b3e04ac08682170651043622a80428103010c22a83eb19e200a471f810d0df619941f38080821b43a4710404387d633c40218e3f08b635b408c8e1502ea0434710810f84f2043a08cc283021b010c71f845b0231010e09b812f0b1604340218d6c821b0fac6788d9f005638540cb858b02720b04032810c8273367c5bf8e20826f162c02180451ad904be35086f907d633c44b68e20824309e46e94081810233c208ccd9f1ada0c9c1858e050afa003c789908504ca447c121410fa08e374a086c105001a1052049c00f214d010e71f83eb1c42024c14180428127388471b811319e2024c70a4081a10e38aa03cc079010206f2083c00d011213f400f40f586f600ea078c2690349039e189812e81c31a9408584fb11d903760018d6681a706341f240c586b62c2a060c08d12ad02a60d08f9c8143007c144408f81aa034c083407d8e7a167203bc0031c960a9c6f5404b8096023a039c3d101e20aba02ac27b0359005604e8684801f003c1fa800f002a0e243864015800e01cc2be85f704ae27b402a825f002a01dc09b80910d663b642064055800e0e3c17989ed001e17dc12b807d008a015421e85ad055a0d8202ac2570afa17dc02a407d80e617dc2be825700ee015604886570d66015203bc333067a0a22039c00f0bee022400a870d007e0d2a007c00f00d6097c039809106660cf41eb40738be617bc2fb857d04ae1acc2e1862102321032007c00f00d717dc20a400f8afa0bfc0078c0d1d2e0e241bd85f7002a01c4790807106ce060a01ac3f906ed00861918fa306b20fca00ac007002a426c065840d04ae05f42be82ff0be6008419e826f00660302010c37b0be615f412b82d7039e0dcc0c283f91db10056003857d21360c02005c2b70042170a003c00b0bee002c0358091000e01f4001800b0b3601ac01a83dd071a0e2c05480150b5a3c8417e8076802b26e41c683dd006a01ac001807d000e0e2c05480a1035e01440708fa90dd619b407383b501ea3c8400a80ab0829005632280c501ba005403940e78a02121411481e70b9a0cb2054c61b0c2600441b38337067202a417840e190720dbc244848d162502fe7058da7061635ca054c5ad090a00444b2841503ce02e405f808d134e117c813844106c20fe407040078506002c03580911d2e003c001803f008a01f4242803507ba00441c681c7000e0e4c79089650b5a269a003ce1d1ace383c676850d000d01f6005841504be02a42cd83dd00220e344dc80e700fa0fca073c2110716409a054c0a9000600d41ee838d01ce1d1c3e880f58a7a10d41ae8359136d039e00580a90006) (ReplayFast.packedGroup 6 0xac1318da6805700041428cf68003389c0168001079a1bec35180451b4e00a470e802b01f2392c020c0931c1500a600080bb0829000600082831b4e005c7258e270e2e35ca000c04f0052390c6b9805719ee38740ba80490df61994000825f009500a602b8cf71ae6387401480591baa12bc33286fb008101666b98e1d1c4e1de413c8da680af35cc14382851c3a369c3bc8e2680ab0d7c09c404f9b4e389c6b987791c3901267138d731d62002472540418dde389a01dc37b023e13a4247813880730124556803b1412013c553805509822a9401c804100b22aa400180fa80ab013c5548aa70c76010400c80590866031c02b83ef082602ac00180a4809f01248028aac809300ec50480591552010421980c70a920ad201dc0b30aca01645548041086615240038aad007626b455391210e7e1d5416c4041955201640838435154e15945548059020e10d45538aa1205a2a945049005057e2ab201dc239154e041c02c8435155100e680280ab155201645538435016600e450481b51f3e3a3c4d6910f154500e605a8058806f05c403c40318a1600da010cac1008e29240d88aba80330044009c49b0009004604b80058006008400885dd001a150c8518925000a127c1f38043003e159c1f580131c1e01547088ced017a013c7929090802724940098039079a1bec37b86650e9e006466e8d9b1b521cb48434019801a405c13180e7004603d409e4013924a36647148cef0626166460a802a800b004c0088543001a000c010845d089a24942ee805f003e46842b3857f01ce06cc02485990eba1d843b1810b0df21a8c1e58d991c1e380c040825d19de0014018807b01160ae418f8d31022a0062010c0030086011412f80110a86428c006812508c6007c13c85870afe0d04091805d07122484044803b086a033401e81408023000c0088efb0195004627e800d0086033c05e80410026004406280211c3d0046226840b214200441ef80b90872187404240cf8086097c27e800d04f61194067809a8197010c27e80cb019a0314067c3e7002103360068e1f1c5237ac69c84230df619941528da9008a00fc0cd8cf9041e0772065c4fd214200340098043019a387c0658020819b010c27e90a1018a032e00883df0232103a008c0110a8903263218f6681231d6c048407f86a201fa056c65f00e1006600c80ac810b006404240118022050a054c019015101e600c8078818b006423840c180320512010c0190041005600c8014817f006407640bd8032054205dc019022d02e600883e280bb006402e40b7803203c2057c0192135027600c82ba81370064191405180320142046c0110d85022600c892e80fb0064882407180321a12032c01909610186008860080bf00442c2405b8032091a02cc0191261011e00c8936806b006447c401f86e6004600880198032022400f40198b1e022401a8241094e4424082921507ba018403280590c26087400c8396806b016c376810700e20ed4097842f00be0f5401a804702dd00d61ea83570069017e02d80711e4202246de838f00be0954129825701a204c202fc05f00fa16ac057407d81120a7c0b4807d00be13fc740816480bf0354079405b80b6163c04d8fdf00be000c0448071089e018408481831b2e48540468241013a0b1480b8023073227b42f98127065a116429b8296815f022408140ad8172091c0a940a18eb604c204dc0031c1d02467d781d9047e2bb2047c0030199021600881fb1f82032a03ec553083501d66b98cd705d635a200fc017003d01960728edb01dd018604480a1002e0a2201bc30f006d015e16a87911dfd011e1ac89d8807b0d3418a83091ac900d606283d4804b0f9c071402384f6019407340178012008c78b8017000e167200bc0250046005c004820104161a6a012c017001a024c1b284670261008e13e801700e2004400681930312063c0a5814d004602b41c180f70c02026c20a4023802e052c09d8459050600340f58412802f008c00b83710b3a42141cc857707720094047816a804b005c0118009001a17042768c630829005e006859b08ce002401a845f004a02442cd85f30bde0a1c011801708f20fb200bc5af06be0e3c00b832b08a500d601280910b3609f41418093004600f42d7835f06720e3c01a800d030e130a01ec00d0b5a0d9c1c48035082a055438c8116804b166c14180930046002c01284ed01d200d60068957022e018402f803d02610096001859b00161884004866f04fa0a1c1418093001a009c01a8047017e09441e686fb0cca009426883930a62033c0f6804d0e3a00ce4918d4a804b024c13e86210b36002c00685f30d5e0d9c1db8025072600cc2064047806a19bc00680db0a020e7c3578367082a021406781cb208e405c7b14035839a06ca012c50300220dc47ee85550121008e00681e5000e006e2ce857b08be002685180d708b6006c00883e7004600d42be90e71f360fac22a90a30012011c03a80e30856015c20b8025078e0f5c33180c0804b09f401381ef04960364067400987ce008c873841707d61154851801b00fa09f400180e3004a086c0f681ef0496033c43b833507b60eec1268da11b12352c3828113001101f601183e701c6006c00880351f36428c2be84ff07ae255c065827502ca082c2cd8480806b00d41b94023815e006c851807d0936))) (q (q (ReplayFast.packedGroup 5 0x74c5578177011a1054001825f015a0e7a00ac985136a04b44d9400d826e002e0078485005a0064002800700060e240598501002a166c01e80af04be47d422f843b0886003401b848d008e283454d839d03520084005806f21c6026c5578071018e030c0b9839e801b26dc4c2800d136a26ac14589b2807b1c3400184131a6234b47968957008a00fc682847502ad005600784850032119403e8414801f4014002800f00060034021400f801e126c00a400f802a002400a800f000e0304001800508c6006412f8027015e00041f384930086026c071843701fa072c1248453006b159c0314015805a006400380031a6a02bc8fa84650006097c4748015002e070a016c0ab001f006420a400d936a00d421a89b6800b0014006825f00d50036001800d005a04ac0078017065900b61838311001e3652006c007001a13b402480650057004420a400d8096000c06e802b001a00ac851802b04be0f142cd80de8057012c06e800304f600b401e802b003200ec1e2404b802e0012024c45b000900ae1a4800304be008c03e800d801e0d3c6b24005a00a0014006846300561172006c0052176001c006811d009211fc12f80bb00ca027400180c9013e039c04385870c2214e400f400d801a13845f28003008206ea024c00508290036006804b0022115c001804880970034224844b026a190c09c80550006012402580510a1d015609a86430272173c0418f3901fe003422480070006012402580550a1e016c7458ea907fe018202ac1350c8604e40e285cf01063ce485d800d0892112c00380490096115c2878e8b00aa015c01181c080af05840a680a301d5015678f808b075a0582028ce8b0272001c05d834b06c63c7a006c5cf208612e409c82010c863b5c00681348097173c02584bb01060e6c3218134809701240228925000e027404884a30bba2e6429b80a71e5a08c414680e7114601a408d838921de00342218457010e1bdc07f830d0e6a02a4264902300c202d402840498b9e001c025804f0032119409a90bb1e72190c041803b07420122027c1bb173201fa025c0190096010411a404b826a190c09c9043005a143c760831f0002142c23283cb0de21a94020810d0ab60f9c1924049805a00f409880a11b2209dc09082d080830124141825f00760104016853b1ed20c541e14049805a0a0c01e402d809206ec13d8da9001a0004158802d1a7101261428cf91c52066c14182791c3e375c0ba804d0032058c000404180320002016c00d00ee05741bd80548027004c015c0bd082900a60718c788003389c0148e1d0002392c0158da701f20102000c00119ee00b41438e1c805b) (ReplayFast.packedGroup 4 0x24232840d07ce001c1248e491c4a33d46b880291732013c00e8e08800f004420a80bb0012000c23283e709c2118c20680270002001c057800f17ca00a418e81bb01fa00d40f7400f881a11241fe801e800f004420a80bb08ca0f9c2708463081a071c0f080071da2259400f4007800600240008be5005206ec00780fd03de0654003400589c2118c23281f10006010c00489250002003400280b7086e00945f2800f03de09240dd89e100d900460068005082a01f400d400d893e022c006400f8012000c019400d801e003400b819e801f1194006c00d02960304032801104b500260228008801b004c0154009801a000c00482831c1d0026007800504be2f7414180030002097c004800d1876037470f8d2f012a0aa401d80311c01002612f80090055003e045849f14a1003600c800c8017002c66b400d84be00ac0048285001a000c0178041002a000c04c803b001d0056001827900020084047803b0029008613c802b07ce000c43b817502c500560ba80031a62380c6e780e1009a196c3388067016a02c2007c00b19dd0036142800319ae09e46ac804d19ae01cc03a400b99d6014c67c4007a02e3652002d005001e00b400c8005000e000c00580bf0072003405985010d22005418d848d16d62b040238a0d15761bac0d586450d1a)) (q (ReplayFast.packedGroup 1 0xc00880010012003420a8023081a001423680030012004400684150002008c0d68009000605d467781ed1732002a000c2870022105405d80030002) (ReplayFast.packedGroup 0 0x32003420a807d002200041f584648003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27238 : (runProg 6 (evenMask 217) (s27238,get4 s27238 0) p27238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h20 h22 h84 h86 h88 h90 h94 h100 h102 h104 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z5098,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1907 102),Z6236,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z3235 63),(R Z7489 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u100 Z182 100),Z4482,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1010 84),Z5499,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2240,Z6476,Z2240,Z2240⟩,Z3437⟩,⟨⟨(R Z400 u88 88),Z4743,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5705 u120 120) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2535 113),Z6876,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3647⟩,⟨⟨Z589,(R Z4903 u124 124),Z589,Z589⟩,⟨(R u94 Z1481 94),Z6034,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2953 113),Z7165,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z5145 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z6298,Z2015,Z2015⟩,⟨(R u127 Z3257 127),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4546 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1079 22),(R Z5534 u90 90),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u100 Z2286 100),Z6580,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),Z4802,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5751 u120 120),Z1343,Z1343⟩,⟨(R u49 Z2706 49),Z6933,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨Z616,Z4962,Z616,Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6088 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3024 63),(R Z7209 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4368,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R Z5419 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2108 u42 42),(R (R Z6362 u88 88) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3293 127),(R (R Z7557 u88 88) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4678,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1154,(R (R Z5581 u90 90) u120 120),Z1154,Z1154⟩,⟨Z2352,Z6688,Z2352,Z2352⟩,Z3555⟩,⟨⟨(R Z485 u42 42),Z4832,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,(R Z5855 u124 124),Z1389,Z1389⟩,⟨(R Z2774 u38 38),(R Z7020 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z658 79),(R Z4989 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6144 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3125 63),(R Z7277 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4032⟩⟩,⟨⟨⟨Z139,(R (R Z4414 u90 90) u124 124),Z139,Z139⟩,⟨Z917,Z5446,Z917,Z917⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6428,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3355,Z7658,Z3355,Z3355⟩⟩,⟨⟨Z349,(R Z4714 u124 124),Z349,Z349⟩,⟨(R u22 Z1196 22),(R Z5644 u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2467,Z6759,Z2467,Z2467⟩,Z3613⟩,⟨⟨(R u79 Z544 79),Z4878,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,Z5966,Z1426,Z1426⟩,⟨Z2883,Z7080,Z2883,Z2883⟩,Z3848⟩,⟨⟨(R u94 Z705 94),Z5047,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1798 100),Z6186,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z3185,(R Z7402 u88 88),Z3185,Z3185⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),(R Z5104 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨(R u63 Z3241 63),(R (R Z7497 u88 88) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4506 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5504 u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2249,Z6492,Z2249,Z2249⟩,Z3454⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4748 u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1292,(R Z5729 u120 120),Z1292,Z1292⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6894 u104 104),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3663⟩,⟨⟨Z594,Z4916,Z594,Z594⟩,⟨(R u94 Z1530 94),(R Z6048 u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2961,(R Z7188 u88 88),Z2961,Z2961⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z5168,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),(R Z6310 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z7530 u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z244,Z4626,Z244,Z244⟩,⟨(R u22 Z1086 22),(R (R Z5539 u90 90) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,Z3505⟩,⟨⟨Z455,(R Z4810 u120 120),Z455,Z455⟩,⟨Z1362,Z5827,Z1362,Z1362⟩,⟨(R u113 Z2731 113),Z6944,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨(R u15 Z621 15),(R Z4966 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6106,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3056 127),(R Z7214 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4000⟩⟩,⟨⟨⟨Z88,(R Z4380 u90 90),Z88,Z88⟩,⟨Z811,(R Z5427 u90 90),Z811,Z811⟩,⟨(R u106 Z2115 106),(R (R Z6376 u88 88) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3317,(R (R Z7563 u88 88) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z315 15),(R Z4686 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1174,(R (R Z5586 u90 90) u124 124),Z1174,Z1174⟩,⟨(R (R Z2373 u38 38) u42 42),Z6713,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3566⟩,⟨⟨Z496,Z4837,Z496,Z496⟩,⟨Z1394,(R Z5863 u120 120),Z1394,Z1394⟩,⟨(R u63 Z2814 63),Z7038,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨Z676,Z5006,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3140 63),(R Z7293 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4426,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z5456,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2191,Z6442,Z2191,Z2191⟩,⟨Z3393,(R Z7671 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z363,(R (R Z4721 u120 120) u124 124),Z363,Z363⟩,⟨(R Z1207 u20 20),(R (R Z5650 u120 120) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2478,Z6791,Z2478,Z2478⟩,Z3617⟩,⟨⟨(R u79 Z555 79),Z4889,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5980,Z1447,Z1447⟩,⟨(R u49 Z2914 49),(R (R Z7085 u88 88) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3859⟩,⟨⟨(R Z719 u110 110),(R Z5051 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6200,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z3200 u30 30),(R Z7409 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R (R Z5113 u90 90) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6272,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z3248 127),(R Z7503 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4530,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R Z5508 u124 124),Z1063,Z1063⟩,⟨(R u106 Z2269 106),(R Z6548 u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3460⟩,⟨⟨(R u1 Z414 1),Z4757,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5740 u120 120),Z1302,Z1302⟩,⟨(R u49 Z2549 49),Z6902,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3684⟩,⟨⟨Z604,Z4920,Z604,Z604⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6056,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2978,Z7200,Z2978,Z2978⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R Z5181 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,Z6328,Z2039,Z2039⟩,⟨(R u63 Z3267 63),(R Z7538 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z258,Z4636,Z258,Z258⟩,⟨(R u22 Z1095 22),(R (R Z5563 u90 90) u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2319,Z6628,Z2319,Z2319⟩,Z3534⟩,⟨⟨Z465,(R Z4815 u90 90),Z465,Z465⟩,⟨Z1369,Z5831,Z1369,Z1369⟩,⟨(R u113 Z2739 113),(R (R Z6949 u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨(R u15 Z634 15),(R Z4973 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1629 u30 30),(R Z6116 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z3087,Z7229,Z3087,Z3087⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4404 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5431,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2125,(R Z6399 u88 88),Z2125,Z2125⟩,⟨Z3323,Z7576,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z331 79),(R Z4698 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),Z5604,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6726,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3578⟩,⟨⟨(R Z506 u90 90),(R Z4847 u124 124),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1400,(R (R Z5869 u120 120) u124 124),Z1400,Z1400⟩,⟨(R u127 Z2847 127),(R Z7046 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨(R (R Z1736 u36 36) u42 42),Z6170,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R Z7311 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4048⟩⟩,⟨⟨⟨Z172,Z4454,Z172,Z172⟩,⟨(R u84 Z949 84),(R Z5461 u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2204,(R Z6454 u98 98),Z2204,Z2204⟩,⟨Z3412,(R Z7768 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z372,(R Z4726 u120 120),Z372,Z372⟩,⟨Z1260,Z5683,Z1260,Z1260⟩,⟨(R Z2503 u110 110),(R (R Z6799 u88 88) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3632⟩,⟨⟨Z565,Z4894,Z565,Z565⟩,⟨Z1467,(R Z5992 u98 98),Z1467,Z1467⟩,⟨(R u49 Z2929 49),(R (R Z7091 u88 88) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3864⟩,⟨⟨(R u15 Z730 15),(R Z5055 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1891,Z6212,Z1891,Z1891⟩,⟨(R u94 Z3212 94),(R Z7427 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4180 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),(R Z5135 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,Z6290,Z1978,Z1978⟩,⟨(R u127 Z3252 127),(R Z7507 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4538,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5519 u90 90) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2277 100),(R Z6564 u98 98),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3467⟩,⟨⟨(R u65 Z437 65),(R Z4766 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1309 u30 30),(R Z5745 u124 124),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u49 Z2610 49),Z6912,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3691⟩,⟨⟨Z612,Z4955,Z612,Z612⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6078,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R Z2990 u42 42),(R (R Z7205 u88 88) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4360 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),(R Z5188 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6352 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3271 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4644 u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1130,(R (R Z5575 u90 90) u124 124),Z1130,Z1130⟩,⟨(R Z2344 u110 110),(R Z6660 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3542⟩,⟨⟨(R Z481 u42 42),(R (R Z4823 u90 90) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1377,(R (R Z5835 u120 120) u124 124),Z1377,Z1377⟩,⟨Z2750,(R Z6958 u88 88),Z2750,Z2750⟩,Z3758⟩,⟨⟨(R u79 Z647 79),(R (R Z4977 u90 90) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1645 94),Z6124,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z3095 u52 52),Z7237,(R Z3095 u52 52),(R Z3095 u52 52)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4410 u90 90) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z864,(R Z5440 u120 120),Z864,Z864⟩,⟨(R u106 Z2172 106),(R Z6410 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3328,(R Z7617 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z341 79),(R Z4704 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1186 22),Z5628,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6746,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3593⟩,⟨⟨(R u15 Z529 15),Z4855,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨Z2879,(R Z7054 u88 88),Z2879,Z2879⟩,Z3831⟩,⟨⟨(R Z696 u30 30),(R Z5034 u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1783,(R Z6178 u88 88),Z1783,Z1783⟩,⟨(R u127 Z3165 127),Z7338,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4462 u124 124),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5486 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2229,(R Z6466 u104 104),Z2229,Z2229⟩,Z3420⟩,⟨⟨Z378,(R Z4737 u90 90),Z378,Z378⟩,⟨Z1280,(R Z5699 u120 120),Z1280,Z1280⟩,⟨(R u49 Z2511 49),(R Z6805 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3639⟩,⟨⟨Z581,(R Z4899 u124 124),Z581,Z581⟩,⟨(R Z1471 u30 30),Z6026,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2943 113),(R Z7100 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨(R u15 Z735 15),Z5090,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),Z6228,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z3224 u110 110),(R Z7451 u98 98),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4134 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z5099 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z6240 u88 88),Z1911,Z1911⟩,⟨(R u63 Z3237 63),(R (R Z7491 u88 88) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4498,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5500 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2241,(R Z6480 u110 110),Z2241,Z2241⟩,Z3445⟩,⟨⟨(R Z401 u104 104),Z4745,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1287,Z5726,Z1287,Z1287⟩,⟨(R u113 Z2536 113),Z6884,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3649⟩,⟨⟨Z590,Z4906,Z590,Z590⟩,⟨(R u94 Z1482 94),Z6036,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2955 113),Z7172,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z5146 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z6300,Z2016,Z2016⟩,⟨(R u127 Z3258 127),(R (R Z7526 u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4548 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1080 22),(R Z5536 u90 90),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2295,Z6584,Z2295,Z2295⟩,Z3496⟩,⟨⟨(R u65 Z449 65),Z4805,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z5824,Z1355,Z1355⟩,⟨(R u49 Z2707 49),Z6934,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨Z617,(R Z4963 u120 120),Z617,Z617⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6100,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z3025 63),(R Z7210 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4370 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z793 79),(R Z5420 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2110 106),(R (R Z6364 u88 88) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3294 127),(R Z7559 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨Z1167,(R (R Z5582 u90 90) u124 124),Z1167,Z1167⟩,⟨Z2358,(R Z6696 u110 110),Z2358,Z2358⟩,Z3560⟩,⟨⟨Z486,Z4834,Z486,Z486⟩,⟨Z1390,Z5856,Z1390,Z1390⟩,⟨(R u102 Z2787 102),(R Z7021 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3763⟩,⟨⟨(R u79 Z659 79),(R Z4999 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z3126 63),Z7285,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4034⟩⟩,⟨⟨⟨Z141,(R (R Z4415 u90 90) u124 124),Z141,Z141⟩,⟨Z934,Z5450,Z934,Z934⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6430,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3357,(R Z7660 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z353,(R Z4716 u124 124),Z353,Z353⟩,⟨(R u22 Z1197 22),(R Z5645 u124 124),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2468,Z6762,Z2468,Z2468⟩,Z3614⟩,⟨⟨(R u79 Z545 79),Z4879,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1428 84),Z5968,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2884 u52 52),Z7081,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3849⟩,⟨⟨(R u94 Z709 94),(R Z5048 u120 120),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1800 100),Z6188,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z3188,(R (R Z7404 u88 88) u104 104),Z3188,Z3188⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z5110 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z6248,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3242 63),(R Z7499 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4508 u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5505,Z1023,Z1023⟩,⟨Z2252,(R Z6536 u98 98),Z2252,Z2252⟩,Z3455⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4749 u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1296,(R Z5730 u124 124),Z1296,Z1296⟩,⟨(R u49 Z2546 49),Z6896,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3680⟩,⟨⟨Z595,Z4917,Z595,Z595⟩,⟨(R u94 Z1536 94),Z6050,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2965,Z7190,Z2965,Z2965⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z5169 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),(R Z6312 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3264,(R (R Z7532 u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z247,Z4628,Z247,Z247⟩,⟨(R u22 Z1088 22),(R (R Z5540 u90 90) u124 124),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2304,Z6608,Z2304,Z2304⟩,Z3506⟩,⟨⟨Z459,(R Z4811 u124 124),Z459,Z459⟩,⟨Z1363,Z5828,Z1363,Z1363⟩,⟨(R u113 Z2732 113),Z6945,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨(R u15 Z622 15),(R Z4967 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨(R u127 Z3057 127),Z7215,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4390 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5428 u90 90) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),(R (R Z6387 u88 88) u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3318,(R Z7566 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z318 15),(R Z4688 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),(R Z5595 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2401,Z6714,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u106 Z498 106),Z4841,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1395,(R Z5864 u124 124),Z1395,Z1395⟩,⟨(R u63 Z2815 63),(R Z7039 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨Z678,Z5008,Z678,Z678⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6164,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z7305,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4428,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z5458,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨Z3395,(R Z7672 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z365,(R (R Z4722 u120 120) u124 124),Z365,Z365⟩,⟨Z1235,(R Z5651 u120 120),Z1235,Z1235⟩,⟨Z2479,(R Z6793 u88 88),Z2479,Z2479⟩,Z3618⟩,⟨⟨(R u79 Z556 79),Z4890,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,Z5982,Z1464,Z1464⟩,⟨(R u49 Z2917 49),(R Z7086 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3860⟩,⟨⟨(R u15 Z726 15),(R Z5052 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6204,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z3201 u30 30),(R Z7410 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z5116,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z6280 u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u127 Z3249 127),(R Z7504 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4532,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,(R Z5510 u90 90),Z1064,Z1064⟩,⟨(R u106 (R u100 Z2270 100) 106),(R Z6552 u98 98),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,Z3463⟩,⟨⟨(R u1 Z415 1),Z4760,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,(R Z5741 u124 124),Z1303,Z1303⟩,⟨(R u49 Z2550 49),(R Z6903 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3686⟩,⟨⟨Z605,(R Z4952 u90 90),Z605,Z605⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6062 u98 98),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2980,Z7201,Z2980,Z2980⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4354,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z5184 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2040,Z6332,Z2040,Z2040⟩,⟨(R u63 Z3268 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4638 u120 120),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5564 u90 90) u124 124),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2339,(R (R Z6640 u104 104) u110 110),Z2339,Z2339⟩,Z3536⟩,⟨⟨Z471,(R Z4818 u90 90),Z471,Z471⟩,⟨Z1371,(R Z5832 u120 120),Z1371,Z1371⟩,⟨(R u113 Z2743 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3742⟩,⟨⟨Z643,(R Z4974 u90 90),Z643,Z643⟩,⟨(R Z1630 u30 30),Z6118,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z3092 u52 52),(R Z7231 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4406 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5435,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,(R Z6400 u88 88),Z2135,Z2135⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z334 79),(R Z4701 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1181,(R Z5605 u120 120),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6729,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3579⟩,⟨⟨Z512,Z4851,Z512,Z512⟩,⟨Z1401,(R Z5870 u120 120),Z1401,Z1401⟩,⟨(R u127 Z2852 127),Z7048,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩,⟨⟨(R Z692 u30 30),Z5031,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6172,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4456,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z951 84),(R Z5462 u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2212,(R Z6456 u98 98),Z2212,Z2212⟩,⟨Z3413,(R (R Z7828 u104 104) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z374,(R Z4728 u120 120),Z374,Z374⟩,⟨Z1273,(R Z5684 u120 120),Z1273,Z1273⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6801 u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3633⟩,⟨⟨Z574,(R Z4895 u120 120),Z574,Z574⟩,⟨(R Z1468 u30 30),Z5996,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2930 49),(R Z7093 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩,⟨⟨(R u15 Z731 15),(R Z5056 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z6216,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u94 Z3216 94),Z7429,(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4184 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z5136 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1998,Z6291,Z1998,Z1998⟩,⟨(R u127 Z3253 127),(R (R Z7508 u88 88) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4540,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R Z5528 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z6566 u98 98),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),(R Z4799 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1311 u30 30),(R Z5747 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2700,Z6915,Z2700,Z2700⟩,Z3697⟩,⟨⟨Z613,Z4958,Z613,Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6080,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u106 Z2997 106),(R Z7206 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4362 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z789 79),(R (R Z5190 u120 120) u124 124),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2083,(R Z6353 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3272 63),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4646,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1133,(R Z5577 u90 90),Z1133,Z1133⟩,⟨(R Z2345 u110 110),Z6668,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3543⟩,⟨⟨(R Z482 u42 42),(R (R Z4824 u90 90) u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1381,(R Z5836 u120 120),Z1381,Z1381⟩,⟨Z2753,Z6977,Z2753,Z2753⟩,Z3759⟩,⟨⟨(R u79 Z648 79),Z4980,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),(R Z6130 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z3096 u52 52),(R Z7255 u98 98),(R Z3096 u52 52),(R Z3096 u52 52)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4411 u90 90) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z882 22),(R Z5441 u124 124),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u106 Z2178 106),(R Z6412 u98 98),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3351,(R (R Z7645 u98 98) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z343 79),Z4706,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1190,(R Z5629 u120 120),Z1190,Z1190⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6749,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3594⟩,⟨⟨(R u15 Z531 15),(R Z4856 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,Z5960,Z1410,Z1410⟩,⟨(R Z2880 u52 52),(R Z7068 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3832⟩,⟨⟨(R Z697 u30 30),Z5042,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1788 u36 36),(R Z6180 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3166 127),(R Z7398 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4068 u90 90)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z4464 u124 124),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1004 84),Z5495,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2236,(R Z6468 u104 104),Z2236,Z2236⟩,Z3432⟩,⟨⟨Z379,Z4738,Z379,Z379⟩,⟨(R Z1282 u90 90),(R Z5700 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6822 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3641⟩,⟨⟨Z585,Z4900,Z585,Z585⟩,⟨(R u94 Z1478 94),Z6027,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2946 113),Z7116,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨(R u15 Z737 15),Z5091,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),Z6230,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3232 63),(R Z7472 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4136 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z5100 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z6242,Z1912,Z1912⟩,⟨(R u63 Z3238 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u84 Z184 84),Z4500,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5501 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2242,Z6488,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4746,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1290,Z5727,Z1290,Z1290⟩,⟨(R u113 Z2537 113),(R Z6887 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3651⟩,⟨⟨Z591,(R Z4907 u90 90),Z591,Z591⟩,⟨Z1499,Z6038,Z1499,Z1499⟩,⟨(R u113 Z2956 113),(R Z7174 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4320,Z35,Z35⟩,⟨(R u15 Z762 15),Z5166,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z6302,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3260 127),(R (R (R Z7527 u88 88) u98 98) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4550,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1082 22),(R Z5537 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2300,(R Z6588 u110 110),Z2300,Z2300⟩,Z3498⟩,⟨⟨(R u65 Z450 65),Z4808,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R Z5825 u120 120),Z1356,Z1356⟩,⟨(R u49 Z2719 49),(R Z6939 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩,⟨⟨Z618,(R Z4964 u124 124),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6102,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3036 63),(R (R Z7211 u88 88) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4374 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z794 79),(R Z5423 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2112 106),(R Z6368 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3300 127),(R Z7560 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4682 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,(R (R (R Z5584 u90 90) u120 120) u124 124),Z1168,Z1168⟩,⟨Z2364,(R Z6700 u110 110),Z2364,Z2364⟩,Z3561⟩,⟨⟨(R u106 Z489 106),(R Z4835 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1392,(R Z5857 u120 120),Z1392,Z1392⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z7029,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3764⟩,⟨⟨(R u79 Z660 79),(R Z5000 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z3127 63),(R Z7289 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4036⟩⟩,⟨⟨⟨Z146,(R (R Z4416 u90 90) u124 124),Z146,Z146⟩,⟨Z935,(R Z5451 u120 120),Z935,Z935⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),Z6432,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨Z3359,(R Z7667 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z356,Z4718,Z356,Z356⟩,⟨(R u22 Z1198 22),(R Z5647 u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2475,(R Z6779 u88 88),Z2475,Z2475⟩,Z3615⟩,⟨⟨(R u79 Z550 79),(R Z4881 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1437 84),(R Z5976 u88 88),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2885 u52 52),(R Z7082 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3854⟩,⟨⟨(R u94 Z711 94),(R Z5049 u124 124),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1817 u115 115),(R Z6194 u98 98),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3194,(R Z7406 u88 88),Z3194,Z3194⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z5111 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R Z6254 u98 98),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨(R u63 Z3244 63),(R Z7500 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z194,Z4522,Z194,Z194⟩,⟨(R u22 Z1025 22),(R (R Z5506 u120 120) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2261,(R Z6540 u98 98),Z2261,Z2261⟩,Z3456⟩,⟨⟨Z406,Z4750,Z406,Z406⟩,⟨Z1297,Z5738,Z1297,Z1297⟩,⟨(R u49 Z2547 49),Z6899,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3682⟩,⟨⟨Z602,(R Z4918 u120 120),Z602,Z602⟩,⟨(R u94 Z1542 94),Z6052,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2972,(R Z7195 u104 104),Z2972,Z2972⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z5170 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2029,Z6316,Z2029,Z2029⟩,⟨(R u63 Z3265 63),(R Z7533 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z249,Z4630,Z249,Z249⟩,⟨(R u22 Z1089 22),(R Z5541 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2305,Z6612,Z2305,Z2305⟩,Z3530⟩,⟨⟨Z460,Z4812,Z460,Z460⟩,⟨Z1364,(R Z5829 u120 120),Z1364,Z1364⟩,⟨(R u113 Z2733 113),(R Z6946 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3737⟩,⟨⟨(R u15 Z630 15),(R Z4968 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1627 u30 30),Z6110,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z3063 127),(R Z7220 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4392 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5429 u90 90) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2119 106),(R (R Z6388 u88 88) u110 110),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3320,(R Z7571 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z320 15),Z4694,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z5600,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3574⟩,⟨⟨(R u106 Z500 106),Z4845,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1397,(R (R Z5866 u120 120) u124 124),Z1397,Z1397⟩,⟨(R u63 Z2826 63),Z7040,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨Z680,(R Z5009 u120 120),Z680,Z680⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6166,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R Z7307 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4438,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z943,Z5459,Z943,Z943⟩,⟨Z2198,Z6446,Z2198,Z2198⟩,⟨Z3397,Z7680,Z3397,Z3397⟩⟩,⟨⟨Z366,(R (R Z4723 u120 120) u124 124),Z366,Z366⟩,⟨Z1236,(R Z5661 u124 124),Z1236,Z1236⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6794 u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3619⟩,⟨⟨(R u79 Z557 79),(R Z4891 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5984,Z1465,Z1465⟩,⟨(R u49 Z2920 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩,⟨⟨(R u15 Z727 15),Z5053,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z6208 u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R Z3203 u30 30),Z7411,(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z5124 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),Z6286,(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨(R u127 Z3250 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4534,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R Z5517 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2272 106),(R (R Z6556 u98 98) u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3464⟩,⟨⟨(R u1 Z426 1),Z4764,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,Z5743,Z1304,Z1304⟩,⟨(R u49 Z2551 49),Z6905,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3688⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6064 u98 98),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2986 u42 42),(R Z7202 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),(R Z5185 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2050,(R Z6336 u110 110),Z2050,Z2050⟩,⟨(R u63 Z3269 63),(R Z7545 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4640 u120 120),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z5572 u90 90),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2342 u110 110),(R Z6652 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3538⟩,⟨⟨Z473,(R Z4820 u90 90),Z473,Z473⟩,⟨Z1375,(R Z5833 u124 124),Z1375,Z1375⟩,⟨(R u113 Z2744 113),(R Z6954 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩,⟨⟨(R u79 Z645 79),(R Z4975 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1631,Z6120,Z1631,Z1631⟩,⟨(R Z3093 u52 52),Z7233,(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4408 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5438,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2165 106),Z6402,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3325,(R (R Z7614 u104 104) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z335 79),(R Z4702 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1184 22),(R Z5606 u124 124),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6731,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589⟩,⟨⟨(R u15 Z518 15),Z4853,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5872 u120 120) u124 124),Z1404,Z1404⟩,⟨(R (R Z2855 u115 115) u120 120),Z7051,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,Z3829⟩,⟨⟨(R Z694 u30 30),Z5032,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨(R u127 Z3163 127),(R Z7318 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4062⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4458 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z969 u115 115),Z5463,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2214,Z6460,Z2214,Z2214⟩,⟨Z3417,(R (R Z7829 u104 104) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z375,Z4733,Z375,Z375⟩,⟨Z1274,(R Z5685 u124 124),Z1274,Z1274⟩,⟨(R Z2505 u104 104),(R (R Z6802 u88 88) u110 110),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3635⟩,⟨⟨Z579,(R Z4896 u124 124),Z579,Z579⟩,⟨(R Z1469 u30 30),Z6008,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2932 49),(R Z7094 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u15 Z732 15),(R Z5088 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R Z6220 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u94 Z3218 94),Z7432,(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4186,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),Z5140,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z6292,Z2001,Z2001⟩,⟨(R u127 Z3254 127),(R Z7510 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4542 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5529 u90 90) u120 120),Z1075,Z1075⟩,⟨(R u106 Z2281 106),(R Z6567 u98 98),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3489⟩,⟨⟨(R u65 Z441 65),Z4800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1314 u30 30),(R Z5748 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2701 49),Z6916,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3703⟩,⟨⟨Z614,Z4960,Z614,Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6082,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),(R Z7207 u88 88),(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4364 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z790 79),(R Z5191 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2095,(R Z6354 u88 88),Z2095,Z2095⟩,⟨(R u63 Z3273 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4674,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1135,(R (R Z5578 u90 90) u120 120),Z1135,Z1135⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,Z3550⟩,⟨⟨(R Z483 u42 42),Z4827,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,Z5853,Z1382,Z1382⟩,⟨(R u22 Z2762 22),Z6980,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3760⟩,⟨⟨(R u79 Z656 79),Z4987,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6132 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3097 u52 52),(R Z7256 u98 98),(R Z3097 u52 52),(R Z3097 u52 52)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4412 u90 90) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z888 u20 20),Z5442,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),Z6416,(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3352,(R Z7650 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z344 79),(R Z4710 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1191,Z5638,Z1191,Z1191⟩,⟨Z2454,(R Z6750 u88 88),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u79 Z539 79),(R Z4857 u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,Z5962,Z1413,Z1413⟩,⟨(R Z2881 u52 52),Z7069,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3842⟩,⟨⟨Z702,(R Z5044 u120 120),Z702,Z702⟩,⟨(R Z1789 u36 36),Z6182,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3177,(R Z7399 u88 88),Z3177,Z3177⟩,Z4070⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4470,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5496 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2237,Z6472,Z2237,Z2237⟩,Z3433⟩,⟨⟨Z380,Z4739,Z380,Z380⟩,⟨(R Z1283 u90 90),(R Z5702 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),Z6827,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨Z586,(R (R Z4901 u120 120) u124 124),Z586,Z586⟩,⟨(R u94 Z1479 94),Z6028,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3876⟩,⟨⟨(R u15 Z738 15),Z5094,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1905 102),Z6231,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3233 63),Z7481,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z5101,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,Z6244,Z1917,Z1917⟩,⟨(R u63 Z3239 63),(R Z7496 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4502 u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5503 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2248,Z6490,Z2248,Z2248⟩,Z3452⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4747,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1291,Z5728,Z1291,Z1291⟩,⟨(R u113 Z2538 113),Z6889,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨(R u94 Z1529 94),(R Z6046 u88 88),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2958 113),Z7186,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z5167,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),Z6304,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7529 u88 88) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4552,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1083 22),(R Z5538 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2302,Z6596,Z2302,Z2302⟩,Z3500⟩,⟨⟨(R u65 Z452 65),Z4809,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,(R Z5826 u124 124),Z1361,Z1361⟩,⟨(R u113 Z2727 113),Z6941,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3729⟩,⟨⟨(R u15 Z619 15),Z4965,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6104,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3037 63),(R Z7213 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3998⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4378 u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z810,(R Z5426 u90 90),Z810,Z810⟩,⟨(R u106 Z2113 106),(R (R Z6375 u88 88) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7562 u88 88) u110 110),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4684 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,(R (R Z5585 u90 90) u120 120),Z1171,Z1171⟩,⟨(R (R Z2369 u38 38) u42 42),Z6712,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3564⟩,⟨⟨(R u106 Z492 106),(R Z4836 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1393,(R (R Z5860 u120 120) u124 124),Z1393,Z1393⟩,⟨Z2806,Z7036,Z2806,Z2806⟩,Z3765⟩,⟨⟨Z671,Z5004,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6156 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3128 63),Z7292,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4418 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z937,(R Z5452 u124 124),Z937,Z937⟩,⟨Z2189,(R Z6436 u110 110),Z2189,Z2189⟩,⟨Z3392,(R (R Z7669 u104 104) u110 110),Z3392,Z3392⟩⟩,⟨⟨Z359,Z4720,Z359,Z359⟩,⟨Z1202,(R Z5648 u124 124),Z1202,Z1202⟩,⟨Z2477,Z6781,Z2477,Z2477⟩,Z3616⟩,⟨⟨(R u79 Z551 79),Z4882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u90 90) u124 124),Z5978,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨Z2912,(R Z7083 u88 88),Z2912,Z2912⟩,Z3858⟩,⟨⟨(R u94 Z714 94),Z5050,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6196 u98 98),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z3199 u30 30),(R (R Z7407 u88 88) u110 110),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R (R Z5112 u90 90) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R Z6256 u98 98),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z7502 u88 88) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4524,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1026 22),(R Z5507 u120 120),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6544 u98 98) u104 104),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3458⟩,⟨⟨(R u1 Z411 1),Z4753,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,Z5739,Z1298,Z1298⟩,⟨(R u49 Z2548 49),Z6900,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3683⟩,⟨⟨Z603,(R Z4919 u124 124),Z603,Z603⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6054,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2976,Z7197,Z2976,Z2976⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R Z5180 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z6324 u104 104),Z2038,Z2038⟩,⟨(R u63 Z3266 63),(R Z7537 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u22 Z250 22),Z4634,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1092 22),(R Z5562 u90 90),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2318,(R Z6616 u110 110),Z2318,Z2318⟩,Z3531⟩,⟨⟨Z462,(R Z4813 u90 90),Z462,Z462⟩,⟨Z1366,(R Z5830 u124 124),Z1366,Z1366⟩,⟨(R u113 Z2738 113),(R Z6947 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R u15 Z632 15),(R Z4971 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1628 u30 30),Z6112,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R Z3068 u115 115) u124 124),(R Z7228 u98 98),(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩,Z4005⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4402 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z6394 u88 88),Z2121,Z2121⟩,⟨Z3321,(R Z7574 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),Z5602,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6719,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575⟩,⟨⟨(R u106 Z503 106),(R Z4846 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1398,(R Z5867 u120 120),Z1398,Z1398⟩,⟨(R u127 Z2846 127),Z7041,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨Z684,(R Z5010 u124 124),Z684,Z684⟩,⟨(R (R Z1735 u36 36) u38 38),Z6168,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3153 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4046⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4446,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z5460,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2203,Z6448,Z2203,Z2203⟩,⟨Z3399,Z7687,Z3399,Z3399⟩⟩,⟨⟨Z369,(R (R Z4724 u120 120) u124 124),Z369,Z369⟩,⟨Z1259,Z5682,Z1259,Z1259⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6796 u88 88) u98 98),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3620⟩,⟨⟨Z562,(R Z4892 u124 124),Z562,Z562⟩,⟨Z1466,(R Z5990 u98 98),Z1466,Z1466⟩,⟨(R u49 Z2921 49),(R Z7090 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩,⟨⟨(R u15 Z728 15),(R (R Z5054 u120 120) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u94 Z3210 94),(R Z7416 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4178 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z5125 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,⟨(R u127 Z3251 127),(R Z7506 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R Z5518 u90 90) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u100 Z2273 100),(R Z6562 u98 98),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3465⟩,⟨⟨(R u65 Z434 65),(R Z4765 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1308,(R Z5744 u120 120),Z1308,Z1308⟩,⟨(R u49 Z2609 49),(R Z6910 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3690⟩,⟨⟨Z607,Z4954,Z607,Z607⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6068,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R Z2989 u42 42),(R Z7203 u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4358 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),(R Z5187 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6348,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3270 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4642 u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1129,(R Z5573 u90 90),Z1129,Z1129⟩,⟨(R Z2343 u110 110),Z6656,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3540⟩,⟨⟨Z480,(R Z4822 u90 90),Z480,Z480⟩,⟨Z1376,Z5834,Z1376,Z1376⟩,⟨(R u113 Z2745 113),(R Z6957 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R u79 Z646 79),(R (R Z4976 u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1644 94),Z6122,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z3094,Z7236,Z3094,Z3094⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4409 u90 90) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5439,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2166 106),Z6404,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3327,(R Z7616 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z340 79),(R Z4703 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1185 22),Z5607,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591⟩,⟨⟨(R u15 Z519 15),Z4854,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,Z5906,Z1406,Z1406⟩,⟨Z2875,Z7052,Z2875,Z2875⟩,Z3830⟩,⟨⟨(R Z695 u30 30),(R Z5033 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u127 Z3164 127),(R Z7319 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4064⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4460 u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z998 84),(R Z5485 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2218,Z6464,Z2218,Z2218⟩,Z3418⟩,⟨⟨Z377,Z4736,Z377,Z377⟩,⟨Z1277,(R Z5696 u124 124),Z1277,Z1277⟩,⟨(R u49 Z2509 49),(R Z6804 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3637⟩,⟨⟨Z580,(R Z4898 u120 120),Z580,Z580⟩,⟨(R Z1470 u30 30),(R Z6016 u110 110),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2940 113),Z7095,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩,⟨⟨(R u15 Z734 15),Z5089,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z6226,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u94 Z3221 94),Z7433,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4314 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z5144,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R Z6294 u88 88),Z2002,Z2002⟩,⟨(R u127 Z3255 127),(R Z7511 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4544 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1077 22),(R (R Z5530 u90 90) u124 124),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R Z6568 u98 98),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,Z3493⟩,⟨⟨(R u65 Z446 65),Z4801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5750 u120 120) u124 124),Z1341,Z1341⟩,⟨(R u49 Z2705 49),(R Z6932 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3704⟩,⟨⟨Z615,Z4961,Z615,Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6084,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3018,(R (R Z7208 u88 88) u104 104),Z3018,Z3018⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z791 79),(R Z5418 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2107 u42 42),(R Z6356 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3274 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4676,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1153,(R (R Z5579 u90 90) u124 124),Z1153,Z1153⟩,⟨Z2351,Z6684,Z2351,Z2351⟩,Z3553⟩,⟨⟨(R Z484 u42 42),Z4830,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,(R Z5854 u120 120),Z1388,Z1388⟩,⟨(R u22 Z2768 22),Z6981,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3761⟩,⟨⟨(R u79 Z657 79),(R Z4988 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3124,(R Z7276 u104 104),Z3124,Z3124⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4413 u90 90) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z5443,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),Z6420,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨Z3353,(R Z7653 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z346 79),(R Z4712 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1192,(R Z5640 u120 120),Z1192,Z1192⟩,⟨Z2465,Z6752,Z2465,Z2465⟩,Z3596⟩,⟨⟨(R u79 Z543 79),Z4877,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1425 84),Z5964,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2882 u52 52),Z7070,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3847⟩,⟨⟨(R u94 Z703 94),(R Z5045 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1796 100),Z6184,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3182,(R (R Z7401 u88 88) u98 98),Z3182,Z3182⟩,Z4072⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4472,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5497 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,Z3434⟩,⟨⟨Z390,Z4740,Z390,Z390⟩,⟨(R Z1285 u90 90),(R Z5703 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6868 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3644⟩,⟨⟨Z588,(R Z4902 u120 120),Z588,Z588⟩,⟨(R u94 Z1480 94),Z6030,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2952 113),(R Z7157 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3877⟩,⟨⟨(R u15 Z741 15),Z5097,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),Z6232,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3234 63),Z7488,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27238 ok27238)
