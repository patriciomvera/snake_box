import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s30877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192119652376) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 9150512887853136592924) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1004423676470984774) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 97863783088178) (lf 2007157) (lf 2007157))) (node (node (lf 79791760605869320014209030) (lf 1135014320695902262) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8929061900174174208146) (lf 7527172397661583638574) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 882780301003620360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 1044942872938086468) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 918829986595848208) (lf 14161207443) (lf 14161207443)) (node (lf 138550948823196) (lf 9298239987019668127816) (lf 138550948823196) (lf 138550948823196)) (node (lf 942187) (lf 882782500026875916) (lf 942187) (lf 942187)) (lf 3440925)) (node (node (lf 3959660571) (lf 7600878297068635340824) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745161) (lf 122605479067668) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 8117333095634495160358) (lf 132506789388489) (lf 132506789388489)) (lf 3318163))) (node (node (node (lf 1597575) (lf 878300893853155356) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 981883680853491752) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7583932489) (lf 127558314950744) (lf 7583932489) (lf 7583932489)) (node (lf 16712114357) (lf 1098976173398622258) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476770955) (lf 981896882039767116) (lf 11476770955) (lf 11476770955)) (node (lf 16443154581) (lf 9150485879449511854132) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 7305577262904345001996) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007735) (lf 115455969394770) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 1080973869248479248) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 9298276018015710412876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 76973062422540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 10478164982626875818004) (lf 8043699234030272217112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233316286277107722) (lf 1004413778718703654) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1098969576328593446) (lf 16846250155) (lf 16846250155)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 117660831105064) (lf 4630683653) (lf 4630683653)) (node (lf 7315218445) (lf 1080966172666970152) (lf 7315218445) (lf 7315218445)) (node (lf 16309215443) (lf 630578721870413832) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 990902974870536248) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771370446980) (lf 1135043458626453624) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813337) (lf 9298239976024551850036) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 6567806579146423091212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 3691175955) (lf 1135039055815114768) (lf 3691175955) (lf 3691175955)) (node (lf 98531217821732469624815622) (lf 122608700391487) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 765693306419363860) (lf 1892455) (lf 1892455)) (lf 3326265)) (node (node (lf 10551816850932691550222) (lf 9298239960631389061144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7315497035) (lf 122606955888682) (lf 7315497035) (lf 7315497035)) (node (lf 16175194343) (lf 9002812842170206535722) (lf 16175194343) (lf 16175194343)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1116999921649516590) (lf 11208302727) (lf 11208302727)) (node (lf 1966254) (lf 963883575726948392) (lf 1966254) (lf 1966254)) (node (lf 120960373522580) (lf 765686709349597192) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905708437736) (lf 891820484265033796) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13892968591) (lf 900805692213133328) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 7896125307828606435400) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353229) (lf 9002812825677532119052) (lf 16980353229) (lf 16980353229)) (lf 3457297)) (node (node (lf 31337759301641) (lf 981868287690604568) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 1004396184787566604) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 882786896731209748) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)) (node (node (lf 1466531) (lf 7527109337371195686940) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 14965997624) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 945849387484594218) (lf 1990771) (lf 1990771)) (lf 107214463729680)))) (node (node (node (node (lf 90119) (lf 927848735823216664) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 8855419025868775440412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 1004418179181199434) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 882803389405626418) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83572078723204) (lf 1135014320964337722) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339638579221) (lf 7379517383576880857140) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401673) (lf 990866690986934280) (lf 5973401673) (lf 5973401673)) (node (lf 70926889558125) (lf 945864780647383110) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7748434236364146507923) (lf 900818886352863248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 8855365009061525962828) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 891789697939456012) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 10537361555) (lf 7379535382582227583000) (lf 10537361555) (lf 10537361555)) (node (lf 128106595131529) (lf 1004418175557320724) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465828) (lf 7748434242956652068902) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473761))) (node (node (node (lf 1335443) (lf 963877533110681628) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 837769590141796392) (lf 3959775243) (lf 3959775243)) (node (lf 925769) (lf 122610311331932) (lf 925769) (lf 925769)) (node (lf 9298276040563618513076) (lf 1098976173398786098) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476885643) (lf 963883583041880142) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855654) (lf 8855355988668131672116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 8559955859918876213260) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 127550597431384) (lf 2056439) (lf 2056439))) (node (node (lf 10537345173) (lf 963882476215304208) (lf 10537345173) (lf 10537345173)) (node (lf 15369576645) (lf 9150566958536455831630) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 1044912086612508684) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 10537361557) (lf 7896134288639582126104) (lf 10537361557) (lf 10537361557)) (node (lf 129207314784459) (lf 1044957720237375526) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389533805) (lf 909818391442309158) (lf 8389533805) (lf 8389533805)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 138549404860456) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 927851479636181032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 8117233999950018412552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295513) (lf 115454627168312) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 918820095354028164) (lf 819738698689216528) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279136281) (lf 7896107283534492270646) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869901) (lf 7453250294686092181516) (lf 6241869901) (lf 6241869901)) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 8043483061248158040088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 127008023060679) (lf 1004393985495842824) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118569510) (lf 801722101290909716) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506491)) (node (node (lf 1237135) (lf 918820090991149084) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 1004411580500721714) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 93464394399786) (lf 16040943791) (lf 16040943791)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 918841538447507508) (lf 11208417415) (lf 11208417415)) (node (lf 63225610018867) (lf 981902372551442472) (lf 63225610018867) (lf 63225610018867)) (node (lf 134155184144532) (lf 801715506368626696) (lf 134155184144532) (lf 134155184144532)) (node (lf 2056315) (lf 909834882774548548) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 1134992876326060048) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856947) (lf 8043708267617806041160) (lf 16845856947) (lf 16845856947)) (node (lf 1827035) (lf 945832893065134092) (lf 1827035) (lf 1827035)) (lf 3277077)) (node (node (lf 48932092846101) (lf 8855220865286147522584) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745223) (lf 1004411577950584844) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 909808495837659156) (lf 62129453998121) (lf 62129453998121)) (lf 3244363)) (node (node (lf 827445) (lf 8043681221830785957916) (lf 827445) (lf 827445)) (node (lf 121509793800333) (lf 134155384815672) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255332403) (lf 93465736839210) (lf 8255332403) (lf 8255332403)) (lf 113260637044752)))) (node (node (node (node (lf 1106053) (lf 1116982327987077144) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 1080959575597105192) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 122609103372362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 7748524321546269409330) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 109961364447366) (lf 981894683016511560) (lf 109961364447366) (lf 109961364447366)) (node (lf 3825639445) (lf 9297978767246163886132) (lf 3825639445) (lf 3825639445)) (node (lf 48934106505241) (lf 990866692060708872) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025499227619420) (lf 9003056051943247773766) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182728842672787832836) (lf 981883680853491728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1614019) (lf 8855401037858544992332) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 909804096448970764) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 12550627475) (lf 7600959361861928157208) (lf 12550627475) (lf 12550627475)) (node (lf 1044945627757707400) (lf 1044957719029415956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621449416) (lf 882796790993584166) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195235))) (node (node (node (lf 872488965) (lf 100066497314856) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 963870381587218472) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 134155384815724) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 990899676335603768) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 981902379597906006) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 8855364995867386429492) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 6567788564747913576460) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 1099005860212736104) (lf 2023647) (lf 2023647))) (node (node (lf 10537312389) (lf 981897974504865808) (lf 10537312389) (lf 10537312389)) (node (lf 8412634141899923931268) (lf 9150566962934502342742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893029) (lf 8560036929110215540756) (lf 893029) (lf 893029)) (lf 3424565)) (node (node (lf 10537312397) (lf 9298086838244058185752) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478226456770) (lf 122606955462698) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 91266713583654) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309941))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1117002666804314152) (lf 16040452267) (lf 16040452267)) (node (lf 16443400389) (lf 747672308692598792) (lf 16443400389) (lf 16443400389)) (node (lf 70926621024345) (lf 7248478264) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5301739535) (lf 927825091356721168) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 8855355989767643299894) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 9002776796880513089548) (lf 8389369933) (lf 8389369933)) (lf 3178761)) (node (node (lf 14429659287) (lf 783709901133512728) (lf 14429659287) (lf 14429659287)) (node (lf 7896134315035445444742) (lf 1004411577682149384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 801722103438393364) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 2214830105) (lf 1080949679992406044) (lf 2214830105) (lf 2214830105)) (node (lf 6241755205) (lf 1004423675128807474) (lf 6241755205) (lf 6241755205)) (node (lf 8855513644349823500462) (lf 1098971775351849002) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 981891933230809140) (lf 22541666164741) (lf 22541666164741)) (node (lf 11289920815357093109778) (lf 1080983764853276712) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587159) (lf 74772696727560) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 8560235113882099269700) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570224147) (lf 112155286634512) (lf 5570224147) (lf 5570224147)) (node (lf 1126002723126591642) (lf 8043744296414825070664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8657805401) (lf 76973062160396) (lf 8657805401) (lf 8657805401)) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 7600869289869380583448) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7047028805) (lf 990868890009985036) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 81371108933652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342675)) (node (node (lf 30239321546759) (lf 7600977378459460927516) (lf 30239321546759) (lf 30239321546759)) (node (lf 120960038027404) (lf 122608700555332) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 9003056036550084984874) (lf 16443662547) (lf 16443662547)) (lf 131952334995472)))) (node (node (node (node (lf 1597573) (lf 107212853018652) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 900818886352863272) (lf 57727112241161) (lf 57727112241161)) (node (lf 925775) (lf 1044957723190165586) (lf 925775) (lf 925775)) (node (lf 16980582645) (lf 945853785531105330) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885804043) (lf 1117002671837872200) (lf 2885804043) (lf 2885804043)) (node (lf 11363716797751741530132) (lf 7600959377255090946100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901657) (lf 6272559594774731063308) (lf 8120901657) (lf 8120901657)) (node (lf 16980599029) (lf 111057922883658) (lf 16980599029) (lf 16980599029))) (node (node (lf 10182836931263069331460) (lf 918834384642424848) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8560235083095773691916) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 8043618171440365453450) (lf 9150485864056349065240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 1004400584578973734) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 91265371144230) (lf 7181262891) (lf 7181262891)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 109964249595944) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1135007169977434152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 630578718380752904) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 108857557303352) (lf 16712130743) (lf 16712130743))) (node (node (lf 5167620109) (lf 1080983770423492698) (lf 5167620109) (lf 5167620109)) (node (lf 135252212596886) (lf 9298122882434240004148) (lf 135252212596886) (lf 135252212596886)) (node (lf 138003407855771) (lf 747674509863337996) (lf 138003407855771) (lf 138003407855771)) (lf 8658067569)) (node (node (lf 1237015) (lf 1080981565829988368) (lf 1237015) (lf 1237015)) (node (lf 47834057990151) (lf 9298276025712291807322) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 765693304271880212) (lf 16443580645) (lf 16443580645)) (lf 3522871)) (node (node (lf 990878240020267148) (lf 8855419023669752184856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478159274122) (lf 1004418177033715754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 1098969576329019430) (lf 7449960495) (lf 7449960495)) (lf 3424633))) (node (node (node (lf 4764917767) (lf 963865988708352046) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 981896874993221672) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832672917) (lf 747672312182259720) (lf 14832672917) (lf 14832672917)) (node (lf 113643749955258445950812216) (lf 127550597431352) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 1116976278524854288) (lf 11745222795) (lf 11745222795)) (node (lf 94300641405253634983526424) (lf 9150566945342316298294) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353243) (lf 7748434228663000907788) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 14429642887) (lf 900803493189976088) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 1044957718224109576) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 909808493555810324) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 270361) (lf 7527082315773431414812) (lf 270361) (lf 270361)) (node (lf 6241755149) (lf 122608700391480) (lf 6241755149) (lf 6241755149)) (node (lf 7584194665) (lf 8560172049193664806954) (lf 7584194665) (lf 7584194665)) (lf 95668450910254))) (node (node (node (lf 40134926082057) (lf 837769597188259894) (lf 40134926082057) (lf 40134926082057)) (node (lf 133603213615283) (lf 1135039055815114792) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713690646) (lf 1098953083654176776) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980598971) (lf 107759388000324) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 131948911853584) (lf 10403094675) (lf 10403094675)) (node (lf 1482909) (lf 8855419050058031251528) (lf 1482909) (lf 1482909)) (node (lf 843877) (lf 7748515293456293724172) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 10268885140) (lf 9150395792063801491480) (lf 10268885140) (lf 10268885140)) (node (lf 57729259970569) (lf 1099000914021089292) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 9003056024455457079316) (lf 136905372803303) (lf 136905372803303)) (lf 3391835)) (node (node (lf 10847144912193109426215) (lf 9150503880653881835548) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5302214727) (lf 1099000917779185732) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 909824986230226994) (lf 16846315731) (lf 16846315731)) (lf 89620398538776))))) (node (node (node (node (node (lf 90117) (lf 900809545872900120) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 8043744272225569259548) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 1044957722384859206) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 1098976173398360114) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79791760605869320014209028) (lf 918841538850160698) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8929061901273685835922) (lf 8855337970971087274030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 9002893888271801679880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 9003056050843736145988) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 927837185984806928) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 9298276015816687157320) (lf 516155) (lf 516155)) (node (lf 13060808272824844976194) (lf 9002893890470824935436) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3473693)) (node (node (lf 6107144219) (lf 7896026202248525037592) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147973) (lf 1004410478975811604) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 8560054953404329705510) (lf 136904835899593) (lf 136904835899593)) (lf 3375457))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1080962874132037672) (lf 1400875) (lf 1400875)) (node (lf 925773) (lf 14966161496) (lf 925773) (lf 925773)) (node (lf 16980549861) (lf 9003001997752602951730) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 1080976073842098252) (lf 13624254603) (lf 13624254603)) (node (lf 134152566751380) (lf 9298059832039456702516) (lf 134152566751380) (lf 134152566751380)) (node (lf 67626206978123) (lf 7748299120674179547148) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 9003056058540317540434) (lf 1007727) (lf 1007727))) (node (node (lf 12147925139) (lf 1117002666804314128) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512599404548) (lf 8855401038958056620110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1098955282677694476) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 10478164982626875817996) (lf 8855355973274968883224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416455883) (lf 1004418176765280294) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 882796792335859750) (lf 15772246187) (lf 15772246187)) (lf 3244397))) (node (node (node (lf 565253) (lf 131952334995496) (lf 565253) (lf 565253)) (node (lf 892941) (lf 1116994970222805032) (lf 892941) (lf 892941)) (node (lf 14430134419) (lf 6272559592575707807752) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1044946171204288568) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095354028164) (lf 702645106632753168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 66524279136309) (lf 9298276004821570879540) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 765688906225369100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075)) (node (node (lf 3691175943) (lf 1135043453861691408) (lf 3691175943) (lf 3691175943)) (node (lf 118211393167559) (lf 122609640030271) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 8560054943508725055508) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 1269911) (lf 810733698323644444) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 1099000916034355242) (lf 5167996941) (lf 5167996941)) (node (lf 16175194319) (lf 882798990016839722) (lf 16175194319) (lf 16175194319)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1135002774548742190) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 1080977167783411752) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 8117333079141820743688) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712122612) (lf 8560181070686570725444) (lf 16712122612) (lf 16712122612))) (node (node (lf 927837190347636870) (lf 918820090991050768) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11585104751532957843482) (lf 8855355999663247949896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832738461) (lf 882782497342423052) (lf 14832738461) (lf 14832738461)) (lf 3490065)) (node (node (lf 48929945346057) (lf 1080947480969150488) (lf 48929945346057) (lf 48929945346057)) (node (lf 5973286983) (lf 1004400582834143244) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 8560172037099036901396) (lf 66527500738601) (lf 66527500738601)) (lf 3342663)) (node (node (lf 434217) (lf 7527172387765978988572) (lf 434217) (lf 434217)) (node (lf 121509793849541) (lf 122610311200824) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 9002956957358282653738) (lf 7852679251) (lf 7852679251)) (lf 100066497314832)))) (node (node (node (node (lf 155655) (lf 963859940656201752) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 9298140883638609985564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 122609103208522) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250566708) (lf 882803390747803698) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 900803497552822404) (lf 918844288233209928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3557187605) (lf 7896026217641687826484) (lf 3557187605) (lf 3557187605)) (node (lf 8120901719) (lf 1044909887320686600) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 990900775847395398) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 918833285130780688) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 9150512914241415659596) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 891789699281633292) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 10537361547) (lf 7527109335172172431384) (lf 10537361547) (lf 10537361547)) (node (lf 127556839325892) (lf 122605479329812) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080992019110461640) (lf 801731999043043366) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 7181131819) (lf 900819985864507432) (lf 7181131819) (lf 7181131819)) (node (lf 598033) (lf 1099000919389798492) (lf 598033) (lf 598033)) (node (lf 2023543) (lf 891820483057057848) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 1080977171206242382) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 9150503893848021368884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 666609717912698892) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 134148204101720) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190661) (lf 1080976068271767568) (lf 99516071190661) (lf 99516071190661)) (node (lf 13490495621) (lf 9298140911126400680014) (lf 13490495621) (lf 13490495621)) (node (lf 860261) (lf 9003056020057410568204) (lf 860261) (lf 860261)) (lf 3162419)) (node (node (lf 10537361549) (lf 8043708241229526974488) (lf 10537361549) (lf 10537361549)) (node (lf 120410282221707) (lf 122606687453222) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194637) (lf 945847188461338662) (lf 7584194637) (lf 7584194637)) (lf 3178869))) (node (node (node (lf 10000375941) (lf 138551552344104) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 963880277192015912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787653) (lf 666607518889443336) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077785) (lf 115455969345592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 112160656171140) (lf 837753097467133968) (lf 112160656171140) (lf 112160656171140)) (node (lf 31339638497305) (lf 8043681236124437119030) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369947) (lf 7748398199865981878284) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 10268893331) (lf 8855139800492854706200) (lf 10268893331) (lf 10268893331)) (node (lf 118210990497927) (lf 1004400582565707784) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 7231925398996240449556) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 1826967) (lf 927827290380107804) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 1004413779524010034) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 990885382684344362) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 927848737702264884) (lf 13355901063) (lf 13355901063)) (node (lf 32439284424723) (lf 1080981565829988392) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 801715507710803976) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8560199085085080240196) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 98959536488464) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 8855365006862502707272) (lf 12550758555) (lf 12550758555)) (node (lf 1827031) (lf 76971719983116) (lf 1827031) (lf 1827031)) (lf 3293461)) (node (node (lf 48932092846089) (lf 6715425574329711493144) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166964745) (lf 1004413776973873164) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 9002920916466635718676) (lf 66527500509225) (lf 66527500509225)) (lf 3162451)) (node (node (lf 1315106070263562244) (lf 8855337961075482624028) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 120960038027460) (lf 1004411581708681284) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 1098971775352111146) (lf 7718199347) (lf 7718199347)) (lf 113262784528400)))) (node (node (node (node (lf 1138821) (lf 1116999920173121560) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1116988373152940072) (lf 7046766631) (lf 7046766631)) (node (lf 647245) (lf 1099000918181838922) (lf 647245) (lf 647245)) (node (lf 16980549875) (lf 891810590002561074) (lf 16980549875) (lf 16980549875))) (node (node (lf 109961364447364) (lf 1080973872671359048) (lf 109961364447364) (lf 109961364447364)) (node (lf 7852204085) (lf 7527109350565335220276) (lf 7852204085) (lf 7852204085)) (node (lf 66526426882073) (lf 9003001974662858768392) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227553884) (lf 1098987168515063878) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182836931263069331474) (lf 1080962874132037648) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1630403) (lf 9150548943038434689100) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8560199054298754662412) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 14698111123) (lf 7896107267041817853976) (lf 14698111123) (lf 14698111123)) (node (lf 127556839325832) (lf 122605479493652) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 891803990382542886) (lf 1925227) (lf 1925227)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 102265520603176) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 981884780365135912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 5460866824533992112136) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 1044942872669356088) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957195) (lf 1117010366271782998) (lf 1140957195) (lf 1140957195)) (node (lf 135801968320663) (lf 9150512901047276126260) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 747674507715854348) (lf 138003542139083) (lf 138003542139083)) (lf 1958111)) (node (node (lf 12147990677) (lf 1080977167783411728) (lf 12147990677) (lf 12147990677)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 747678909252026388) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 121506572181645) (lf 8855401009271242670104) (lf 121506572181645) (lf 121506572181645)) (node (lf 8043708269824413548682) (lf 1004410480452206634) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 8560280133385698639910) (lf 1957999) (lf 1957999)) (lf 3342709))) (node (node (node (lf 2617319431) (lf 837765199141748782) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 1135017065582231592) (lf 11745419407) (lf 11745419407)) (node (lf 14161584277) (lf 747672310840082440) (lf 14161584277) (lf 14161584277)) (node (lf 66527500640313) (lf 134148203937848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301723147) (lf 963853888912556048) (lf 5301723147) (lf 5301723147)) (node (lf 11511025036863824265240) (lf 9150503894947532996662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241755165) (lf 801717703244398604) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 12282159251) (lf 810731499300388888) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 1004418174752014344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8560090972305744085012) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 2214830097) (lf 1116978477548240924) (lf 2214830097) (lf 2214830097)) (node (lf 7315497029) (lf 1044957721042681906) (lf 7315497029) (lf 7315497029)) (node (lf 1974385) (lf 7305793452179133595690) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 1116991674574110772) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619602099) (lf 1117012562409111592) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 990866690986672136) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599027) (lf 945863681135755332) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 113254932480016) (lf 5570256915) (lf 5570256915)) (node (lf 1532085) (lf 8855401035659521736776) (lf 1532085) (lf 1532085)) (node (lf 6241853473) (lf 1098955282677432332) (lf 6241853473) (lf 6241853473)) (lf 3408153)) (node (node (lf 84122774184073) (lf 7896017195049270280216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4899512329) (lf 1004423672578670604) (lf 4899512329) (lf 4899512329)) (node (lf 108807751456828358694338600) (lf 1098959680724205588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 56628540153895) (lf 7896125283639350624284) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 1004423676336767044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 1098971775352274986) (lf 16443662515) (lf 16443662515)) (lf 131954482479120)))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 1138823) (lf 1138823)) (node (lf 3825541129) (lf 918833285130780712) (lf 3825541129) (lf 3825541129)) (node (lf 647185) (lf 122609640243282) (lf 647185) (lf 647185)) (node (lf 139104933028021) (lf 9002956961756329164850) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033517067) (lf 1135017070347386952) (lf 5033517067) (lf 5033517067)) (node (lf 12148170901) (lf 7896107282434980642868) (lf 12148170901) (lf 12148170901)) (node (lf 12691900403601495359512) (lf 6567707499954620760076) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980599005) (lf 8560280153176907939914) (lf 16980599005) (lf 16980599005))) (node (node (lf 86321931657363) (lf 918844280247222288) (lf 86321931657363) (lf 86321931657363)) (node (lf 11953940561512800755778) (lf 9298140910026889052236) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 945832894810177548) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 1286173) (lf 9298059816646293913624) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 122606687027238) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 990883183661088806) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 106501) (lf 112161125400616) (lf 106501) (lf 106501)) (node (lf 8633913991695749628042) (lf 900822184887795752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 7231754255613330292744) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 1044943972181000248) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000833945388945089052676) (lf 1117012567442522202) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252212498582) (lf 8855419039062914973748) (lf 135252212498582) (lf 135252212498582)) (node (lf 138003407790235) (lf 8560036924712169029644) (lf 138003407790235) (lf 138003407790235)) (lf 1056893)) (node (node (lf 1677910023) (lf 1117010363385823248) (lf 1677910023) (lf 1677910023)) (node (lf 98531217821735768226848834) (lf 9298276037806919712880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 7231889370199221420052) (lf 15638241477) (lf 15638241477)) (lf 3178809)) (node (node (lf 516129) (lf 9150566928849641881624) (lf 516129) (lf 516129)) (node (lf 1679437) (lf 122606955724842) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 801734195918815274) (lf 7449927727) (lf 7449927727)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 963877534318641198) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 1080976068271767592) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482261) (lf 765686707202113544) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445145505848) (lf 1099005860212703288) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1134990677302771728) (lf 13892706443) (lf 13892706443)) (node (lf 11511308765289616048152) (lf 9150666024534118629430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853149) (lf 801717705391882252) (lf 14832853149) (lf 14832853149)) (lf 3326221)) (node (node (lf 14429905047) (lf 918817891967893528) (lf 14429905047) (lf 14429905047)) (node (lf 4899528773) (lf 1099000913752653832) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 81369766494228) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 270353) (lf 8855247889082935050268) (lf 270353) (lf 270353)) (node (lf 7315496973) (lf 122608834625592) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132323242088) (lf 882798992701292586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939072528))) (node (node (node (lf 79791760533807327459983364) (lf 918841538581725238) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6863008549520194945170) (lf 1135043453861691432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 7305793433487435923464) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 1098986069003272260) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 136347495235600) (lf 12013707411) (lf 12013707411)) (node (lf 2072757) (lf 9150566955237920948296) (lf 2072757) (lf 2072757)) (node (lf 942181) (lf 882782498684698636) (lf 942181) (lf 942181)) (lf 3326235)) (node (node (lf 10268885128) (lf 9297969744653746339864) (lf 10268885128) (lf 10268885128)) (node (lf 7047159881) (lf 1004393986301149204) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 1098959680724369428) (lf 132506789404873) (lf 132506789404873)) (lf 3440987)) (node (node (lf 10847144907794660253702) (lf 9298077833243826683932) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731147) (lf 1004413780866187334) (lf 7449731147) (lf 7449731147)) (node (lf 16846315699) (lf 945853783786061874) (lf 16846315699) (lf 16846315699)) (lf 783715955561054232))))) (node (node (node (node (node (lf 155653) (lf 918823944382414872) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8855401011470265925660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 122608834936902) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 7305793456577180106802) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 110511187370119) (lf 963877535123947578) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 7600977388355065577518) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 891787498916200456) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 1098986069003436100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 819754091852234768) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 7896134317226884448332) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 7453376395475658784780) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 6107389979) (lf 8855256894083166552088) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 1004411578487455764) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 765703203366191142) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 1335435) (lf 878301993364799516) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 1116991671687872552) (lf 3959808043) (lf 3959808043)) (node (lf 630801) (lf 134155384815704) (lf 630801) (lf 630801)) (node (lf 16980549813) (lf 1044932977333436466) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 1117004870861127756) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7896125296833490157620) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 666609716570521612) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007679) (lf 1098993765584830546) (lf 1007679) (lf 1007679))) (node (node (lf 86321931657349) (lf 1135017065582231568) (lf 86321931657349) (lf 86321931657349)) (node (lf 13758963909) (lf 9150548944137946316878) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 8560280119092047478796) (lf 7315726437) (lf 7315726437)) (lf 3522857)) (node (node (lf 10478164982626875768844) (lf 9150503878454858579992) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129206509478091) (lf 122606687289382) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498567338) (lf 8560172046994641551398) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 136350381572136) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1135009369000722472) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 666607515399782408) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 111057922768952) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112159649513604) (lf 83565568262160) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772715033) (lf 8043618185729653817398) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 7231889365801174908940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 5838659591) (lf 702645107438092312) (lf 5838659591) (lf 5838659591)) (node (lf 127007486189767) (lf 127558314950719) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 765693307761541140) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 1269903) (lf 819740897712603164) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 122607492333618) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 891806189405798442) (lf 16175194287) (lf 16175194287)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 1117005965339246632) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154513055892) (lf 765686710691774472) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712122600) (lf 891820485607211076) (lf 16712122600) (lf 16712122600))) (node (node (lf 1140973577) (lf 927827290380009488) (lf 1140973577) (lf 1140973577)) (node (lf 12550824107) (lf 9150503904843137646664) (lf 12550824107) (lf 12550824107)) (node (lf 16980353181) (lf 891789696731381772) (lf 16980353181) (lf 16980353181)) (lf 3178773)) (node (node (lf 31337759285257) (lf 1116976278524985368) (lf 31337759285257) (lf 31337759285257)) (node (lf 7047028807) (lf 122604942196748) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 9002893894868871446548) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 335877) (lf 7600959364060951412764) (lf 335877) (lf 335877)) (node (lf 112713566560397) (lf 127558314950712) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 990885382684606506) (lf 7852679219) (lf 7852679219)) (lf 109962102112272)))) (node (node (node (node (lf 155659) (lf 963877532842246168) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9298239962830412316700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 1004423676739420234) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 9002893911361545863218) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 109960357789828) (lf 927851487487967304) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852171315) (lf 8855256909476329340980) (lf 7852171315) (lf 7852171315)) (node (lf 5973401625) (lf 74774039166984) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 1044943972181147718) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004465171) (lf 927840484519739408) (lf 29139004465171) (lf 29139004465171)) (node (lf 614467) (lf 9298086866831360507980) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 9002902897670079692812) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 12550643867) (lf 8855274908481676066840) (lf 12550643867) (lf 12550643867)) (node (lf 110514207752328) (lf 990873288056496148) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117020816129425608) (lf 801732000385220646) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 95668450738216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380318601226) (lf 918834384642424872) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 7583899665) (lf 127558314983528) (lf 7583899665) (lf 7583899665)) (node (lf 8121147479) (lf 909834881834975288) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 1080977173353726030) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 9298077846437966217268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 9002677717688710758412) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1044956067077619804) (lf 2056415) (lf 2056415))) (node (node (lf 10268876933) (lf 1117004865827602448) (lf 10268876933) (lf 10268876933)) (node (lf 15369609413) (lf 9150666037728258162766) (lf 15369609413) (lf 15369609413)) (node (lf 7852630117) (lf 1098955282677858316) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 121506572230797) (lf 8855364980474223640600) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206375243915) (lf 1099000915765919782) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389501029) (lf 990883183661350950) (lf 8389501029) (lf 8389501029)) (lf 3195253))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 981894675969933352) (lf 11745452199) (lf 11745452199)) (node (lf 16443482323) (lf 9002677715489687502856) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 120952453791800) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171471) (lf 900803493189845008) (lf 1171471) (lf 1171471)) (node (lf 66524279119913) (lf 8855337975369133785142) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869853) (lf 765688908372852748) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 10268893319) (lf 9150287705672744402968) (lf 10268893319) (lf 10268893319)) (node (lf 118211393151111) (lf 122604673761288) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 7305712375291212873748) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1826959) (lf 963856087935942684) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 1004418177570586674) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1044928579018096682) (lf 16040911023) (lf 16040911023)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 963869287243235380) (lf 13356032135) (lf 13356032135)) (node (lf 63225878470707) (lf 1117010363385823272) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587207) (lf 9002812823478508863496) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 909834884116725828) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 100059182333968) (lf 3422724115) (lf 3422724115)) (node (lf 16845856939) (lf 9150512912042392404040) (lf 16845856939) (lf 16845856939)) (node (lf 1827023) (lf 990868890009927692) (lf 1827023) (lf 1827023)) (lf 3326229)) (node (node (lf 84626873552489231146975240) (lf 7379508360984463310872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259986953) (lf 1004418175020449804) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 990873288056700948) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227987)) (node (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 1004413780731969604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 8560280135584721895466) (lf 16577896691) (lf 16577896691)) (lf 117660831105040)))) (node (node (node (node (lf 1204357) (lf 1135014318682636312) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 819754091852234792) (lf 31338833174537) (lf 31338833174537)) (node (lf 647241) (lf 122609640079442) (lf 647241) (lf 647241)) (node (lf 16443662517) (lf 9002902918560800620594) (lf 16443662517) (lf 16443662517))) (node (node (lf 1138699) (lf 1080973869248479299) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 8855274923874838855732) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901705) (lf 1098953083654602760) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824900700) (lf 945866979670638666) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10182836929063844724740) (lf 1116991671687872528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1663171) (lf 9298122895628379537484) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 909804097791148044) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 12550627467) (lf 8043681219631762702360) (lf 12550627467) (lf 12550627467)) (node (lf 127556839309448) (lf 1099000914557960212) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742795) (lf 909818389160460326) (lf 7315742795) (lf 7315742795)) (lf 3309923))) (node (node (node (lf 73733) (lf 109962102112296) (lf 73733) (lf 73733)) (node (lf 1053944579064422562) (lf 1080963973643681832) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 6124949611188743929864) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 107759387836472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946296333) (lf 1117010368419266646) (lf 1946296333) (lf 1946296333)) (node (lf 100617260679318) (lf 8855401024664405458996) (lf 100617260679318) (lf 100617260679318)) (node (lf 121510733373595) (lf 7231871351402665394188) (lf 121510733373595) (lf 121510733373595)) (lf 137455464202462)) (node (node (lf 12147925125) (lf 1117005965339246608) (lf 12147925125) (lf 12147925125)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 9002758786880050085908) (lf 958565) (lf 958565)) (lf 3424567)) (node (node (lf 14832345237) (lf 9150548914451132366872) (lf 14832345237) (lf 14832345237)) (node (lf 8634004080183119200394) (lf 1004411579963850794) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 1044926380263669798) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 918841538044854318) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 927853678659469352) (lf 16040452263) (lf 16040452263)) (node (lf 16443400341) (lf 8117315064743311228936) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950943320) (lf 1044956066809086008) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301723143) (lf 981868287690473488) (lf 5301723143) (lf 5301723143)) (node (lf 11511308765289750364200) (lf 8855364996966898057270) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369885) (lf 7231925394598193938444) (lf 8389369885) (lf 8389369885)) (lf 3260681)) (node (node (lf 14429642899) (lf 819738698689347608) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 122604674023432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 801722104780570644) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 270365) (lf 1134992876326158364) (lf 270365) (lf 270365)) (node (lf 5167947789) (lf 122607492759602) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946281) (lf 7748515309948968140842) (lf 62129856946281) (lf 62129856946281)) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 1116999922052169780) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617462112403) (lf 1135026961187029032) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106488855) (lf 1044909887320424456) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599019) (lf 990899676335767620) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 117653515862032) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 9150548940839411433544) (lf 1532061) (lf 1532061)) (node (lf 1056861) (lf 7305793435686459179020) (lf 1056861) (lf 1056861)) (lf 3424537)) (node (node (lf 84122707067016) (lf 8043591147639215128600) (lf 84122707067016) (lf 84122707067016)) (node (lf 57730333745221) (lf 1044957718492545036) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487591464) (lf 9003001981259928535060) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277145)) (node (node (lf 56628540203047) (lf 8043699236229295472668) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960037978252) (lf 1044957722250641476) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880275) (lf 882803388063350834) (lf 16577880275) (lf 16577880275)) (lf 138551552344080)))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 927840484519739432) (lf 7046897705) (lf 7046897705)) (node (lf 7583948817) (lf 1099000918718709842) (lf 7583948817) (lf 7583948817)) (node (lf 16712114405) (lf 990889780731117618) (lf 16712114405) (lf 16712114405))) (node (node (lf 9597722763) (lf 927853686511222860) (lf 9597722763) (lf 9597722763)) (node (lf 16443154611) (lf 8043681235024925491252) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 666609714423037964) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 1044946171472969802) (lf 16980549853) (lf 16980549853))) (node (node (lf 99516071190675) (lf 927851479636181008) (lf 99516071190675) (lf 99516071190675)) (node (lf 11953832472922519257092) (lf 9150666036628746534988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 9002956940865608237068) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 51129237020685) (lf 7600977376260437671960) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 1004410480183771174) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1044926379994841126) (lf 16040943787) (lf 16040943787)) (lf 3260777))) (node (node (node (lf 4630618117) (lf 113260637044776) (lf 4630618117) (lf 4630618117)) (node (lf 352269) (lf 918836583665713192) (lf 352269) (lf 352269)) (node (lf 12470512453668770955282) (lf 630578720528236552) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 108858899480632) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093899) (lf 1135026965952036954) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107986125593821334) (lf 9150566944242804670516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 747674511205515276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 3691192343) (lf 1135026961187029008) (lf 3691192343) (lf 3691192343)) (node (lf 98530627489893313900199942) (lf 122606687084582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 7305676346494193844244) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 221207) (lf 9298140881439586730008) (lf 221207) (lf 221207)) (node (lf 5167996997) (lf 1004423674591936554) (lf 5167996997) (lf 5167996997)) (node (lf 7449731119) (lf 7231925411090868355114) (lf 7449731119) (lf 7449731119)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 981880387217866798) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 1117004865827602472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443285653) (lf 7231889363602151653384) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 134148204101688) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 85764591550480) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 8855337977568157040698) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 8560090967907697573900) (lf 139103053766861) (lf 139103053766861)) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 927825091356852248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933166964805) (lf 1004384090159480844) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 81371108671508) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 1368227) (lf 9150395794262824747036) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 122609103093816) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 891806191956049962) (lf 16175194345) (lf 16175194345)) (lf 95668450738192))) (node (node (node (lf 79791760605864921497911300) (lf 963877534855512118) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061901273753084066) (lf 7527082325669036064814) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 882780299661443080) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 990899677409542212) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 138546786926608) (lf 14161191059) (lf 14161191059)) (node (lf 2072733) (lf 9298140907827865796680) (lf 2072733) (lf 2072733)) (node (lf 876647) (lf 8117450174931155845132) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 10268868744) (lf 7379517368183718068248) (lf 10268868744) (lf 10268868744)) (node (lf 5973286921) (lf 1004396185324437524) (lf 5973286921) (lf 5973286921)) (node (lf 136904835915977) (lf 765703199876530214) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 10847144912192706764806) (lf 7896134290838605381660) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449731143) (lf 1004418178912763974) (lf 7449731143) (lf 7449731143)) (node (lf 16309182643) (lf 97862440910898) (lf 16309182643) (lf 16309182643)) (lf 878297595049787416))))) (node (node (node (node (node (lf 548869) (lf 918841536568459288) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 9150548916650155622428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1099000917913403462) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316468) (lf 7748515314347014651954) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 110511187370117) (lf 1116999922454822970) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639475) (lf 9150548926545760272430) (lf 3825639475) (lf 3825639475)) (node (lf 9076798001593970114710) (lf 909801897425715208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 909835983628353606) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 837768490630152208) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 8043708269816829296716) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 7748524300655548481548) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 85232590957988797898440714) (lf 9150404799263056248856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 128106595147913) (lf 1004413777510744084) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 801731996895559718) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993))) (node (node (node (lf 1597579) (lf 918820090991370268) (lf 1597579) (lf 1597579)) (node (lf 7181033515) (lf 1135006070465789992) (lf 7181033515) (lf 7181033515)) (node (lf 7583932433) (lf 1044957723861254236) (lf 7583932433) (lf 7583932433)) (node (lf 16443547829) (lf 9003056040948131495986) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 1135019269370642508) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 8043699249423435006004) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765561280206010400794) (lf 8117234002149041668108) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 14093889000144529899582) (lf 120953527566424) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 99516339658901) (lf 927853678659469328) (lf 99516339658901) (lf 99516339658901)) (node (lf 125907840344261) (lf 9298122896727891165262) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 990868891083964428) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 86322065875085) (lf 9298077831044803428376) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455051) (lf 1004423674323501094) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389501035) (lf 882796793678037030) (lf 8389501035) (lf 8389501035)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 136352529055784) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 918844280247222312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698569875) (lf 7231790284410349322248) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1098989367538040888) (lf 2039929) (lf 2039929))) (node (node (lf 112160656171146) (lf 810731499300257808) (lf 112160656171146) (lf 112160656171146)) (node (lf 66524279136297) (lf 7527172402059630149686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 7305676342096147333132) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 5838921751) (lf 7526974227183351070744) (lf 5838921751) (lf 5838921751)) (node (lf 113812943986823) (lf 1004384089891045384) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 9002776801278559600660) (lf 6912794663) (lf 6912794663)) (lf 3440955)) (node (node (lf 1826971) (lf 900805692213231644) (lf 1826971) (lf 1826971)) (node (lf 59928551710789) (lf 1004410480989077554) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 945849385739550762) (lf 16040943823) (lf 16040943823)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 837768497676632116) (lf 13355835527) (lf 13355835527)) (node (lf 30240126951443) (lf 1135020364117164072) (lf 30240126951443) (lf 30240126951443)) (node (lf 1098999269451923604) (lf 7305712368694143107080) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712106216) (lf 7748542345840383574084) (lf 16712106216) (lf 16712106216))) (node (node (lf 1140957193) (lf 981870486713761808) (lf 1140957193) (lf 1140957193)) (node (lf 12550824091) (lf 7896134315027861192776) (lf 12550824091) (lf 12550824091)) (node (lf 1135028616763637916) (lf 909804095509299212) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3195157)) (node (node (lf 48929945329673) (lf 1134990677302902808) (lf 48929945329673) (lf 48929945329673)) (node (lf 4899528713) (lf 1004410478438940684) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642281) (lf 9002902902068126203924) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 827433) (lf 7896107269240841109532) (lf 827433) (lf 827433)) (node (lf 121509793849485) (lf 14966161464) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986896979) (lf 1044928579018358826) (lf 7986896979) (lf 7986896979)) (lf 112163272884240)))) (node (node (node (node (lf 9518817189505810874372) (lf 981891931351760920) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3825541159) (lf 819750793317302312) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998018190) (lf 1044957722653294666) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 7453376416366379712562) (lf 16712114419) (lf 16712114419))) (node (node (lf 900803497552822404) (lf 963880284506996808) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412501) (lf 9150404814656219037748) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 1098953083654438920) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020102025499227619436) (lf 1098987168514900038) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 29139004497941) (lf 963869282075574288) (lf 29139004497941) (lf 29139004497941)) (node (lf 680003) (lf 8043744298613848326220) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7748542315054057996300) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 14698127515) (lf 7527172385566955733016) (lf 14698127515) (lf 14698127515)) (node (lf 1044945627757707400) (lf 1004423673115541524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 9002812839971183280166) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162467))) (node (node (node (lf 1089541) (lf 98966985670696) (lf 1089541) (lf 1089541)) (node (lf 102816082649227) (lf 927841584031383592) (lf 102816082649227) (lf 102816082649227)) (node (lf 925713) (lf 1099005867393450088) (lf 925713) (lf 925713)) (node (lf 8121147447) (lf 107758045659192) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 1117005970372755534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 7896134304032744914996) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 6272640659568023879692) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 1098999263142969436) (lf 2023663) (lf 2023663))) (node (node (lf 12147957909) (lf 963883575726948368) (lf 12147957909) (lf 12147957909)) (node (lf 13758931077) (lf 9298239990318203011150) (lf 13758931077) (lf 13758931077)) (node (lf 7315693637) (lf 6272640663966070390804) (lf 7315693637) (lf 7315693637)) (lf 3375413)) (node (node (lf 14832345243) (lf 9150512885654113337368) (lf 14832345243) (lf 14832345243)) (node (lf 129207314768011) (lf 1004400584847409194) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389501005) (lf 1044926379995103270) (lf 8389501005) (lf 8389501005)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 878300895061114926) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 1080973869248479272) (lf 11745452175) (lf 11745452175)) (node (lf 14832787605) (lf 6272640657369000624136) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 127550328864824) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 918817891967762448) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119897) (lf 7600977392753112088630) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 8560054939110678544396) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 12282175639) (lf 9297861658262689251352) (lf 12282175639) (lf 12282175639)) (node (lf 8486466157489772093634) (lf 1004410478170505224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 7748434233061047418900) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 122056126677134) (lf 981870486713860124) (lf 122056126677134) (lf 122056126677134)) (node (lf 59928551710733) (lf 122607492595762) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 93465736577066) (lf 16040714415) (lf 16040714415)) (lf 3539325))) (node (node (node (lf 1122313) (lf 963877534721294388) (lf 1122313) (lf 1122313)) (node (lf 11289920813158069854226) (lf 1135024762163740712) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254355) (lf 882780298319167496) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332443) (lf 9002920942854914785348) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 109955994943504) (lf 5570207763) (lf 5570207763)) (node (lf 16845856923) (lf 9298086864632337252424) (lf 16845856923) (lf 16845856923)) (node (lf 761945) (lf 1044912086343680012) (lf 761945) (lf 761945)) (lf 3326231)) (node (node (lf 84628054252200188107210772) (lf 7527082313574408159256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5973286981) (lf 122604942458892) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205487820840) (lf 1044916484390453268) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277139)) (node (node (lf 30239724216359) (lf 9298059818845317169180) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713499443340) (lf 1004418178778546244) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846332147) (lf 1044928579286925354) (lf 16846332147) (lf 16846332147)) (lf 119859854393360)))) (node (node (node (node (lf 1335429) (lf 89620666974236) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 837768490630152232) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198289) (lf 1004423677276291154) (lf 5302198289) (lf 5302198289)) (node (lf 139104933028069) (lf 9002920932959310135346) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033271307) (lf 1117002669690388552) (lf 5033271307) (lf 5033271307)) (node (lf 7852171285) (lf 9150422829054728552500) (lf 7852171285) (lf 7852171285)) (node (lf 5973286937) (lf 6124985642184786214924) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 990902974870650954) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182836931262867980292) (lf 1135006070465789968) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1728707) (lf 8855419052257054507084) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9002920912068589207564) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 14698373275) (lf 8855337958876459368472) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1004396186532397094) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 945847186716295206) (lf 7315742763) (lf 7315742763)) (lf 3506535))) (node (node (node (lf 4630585349) (lf 109955995164712) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 1116992771199516712) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026183699) (lf 6272523563778688778248) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1098986069003108408) (lf 16712130775) (lf 16712130775))) (node (node (lf 5167521805) (lf 1135024766928781398) (lf 5167521805) (lf 5167521805)) (node (lf 135252212596902) (lf 9150548929844295155764) (lf 135252212596902) (lf 135252212596902)) (node (lf 138003542139035) (lf 7748380185467472363532) (lf 138003542139035) (lf 138003542139035)) (lf 8658067577)) (node (node (lf 6641530511650192507012) (lf 1135020364117164048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 56630687948871) (lf 9298239996915272777818) (lf 56630687948871) (lf 56630687948871)) (node (lf 827461) (lf 6567806583544469602324) (lf 827461) (lf 827461)) (lf 3506487)) (node (node (lf 14832345229) (lf 9298122867041077215256) (lf 14832345229) (lf 14832345229)) (node (lf 8634058123378647646346) (lf 1004413778987139114) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 9003056034351061729318) (lf 7584210991) (lf 7584210991)) (lf 3375481))) (node (node (node (lf 2617368583) (lf 927837191689322542) (lf 2617368583) (lf 2617368583)) (node (lf 16040452239) (lf 963882476215304232) (lf 16040452239) (lf 16040452239)) (node (lf 16443482309) (lf 8560036922513145774088) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950943288) (lf 120953527566392) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 1080947480969019408) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289750364184) (lf 9150548930943806783542) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14832853197) (lf 7305712370893166362636) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 12282159239) (lf 837753097467265048) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 1004423672310235144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 9002812830075578630164) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 2214797329) (lf 7527055294175667142684) (lf 2214797329) (lf 2214797329)) (node (lf 7315628109) (lf 1099000916571226162) (lf 7315628109) (lf 7315628109)) (node (lf 7584211049) (lf 882798991359115306) (lf 7584211049) (lf 7584211049)) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 1135014320561684532) (lf 40134926016521) (lf 40134926016521)) (node (lf 133602945179827) (lf 1117024657037197352) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788950) (lf 74774038904840) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599003) (lf 1044942872669519940) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 119852807553040) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 9298122893429356281928) (lf 2072763) (lf 2072763)) (node (lf 1585337443753328672) (lf 7453367388276404027404) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3473689)) (node (node (lf 84122707067016) (lf 8855247886883911794712) (lf 84122707067016) (lf 84122707067016)) (node (lf 48933166948361) (lf 122604942622732) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205353373736) (lf 1044916484659019796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359067)) (node (node (lf 10846928735012546469894) (lf 8855355975473992138780) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1695823) (lf 122608700719172) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 891810587452309554) (lf 16577880243) (lf 16577880243)) (lf 878287699444989976)))) (node (node (node (node (lf 1335431) (lf 810737553593761820) (lf 1335431) (lf 1335431)) (node (lf 7046766601) (lf 963869282075574312) (lf 7046766601) (lf 7046766601)) (node (lf 630857) (lf 122610311200856) (lf 630857) (lf 630857)) (node (lf 136905641205941) (lf 97863783350322) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403029131) (lf 963882483530252364) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 8855337974269622157364) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 7231790286609372577804) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000128732) (lf 1098989367538319434) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10268876947) (lf 981894675969933328) (lf 10268876947) (lf 10268876947)) (node (lf 97926681079912863791333380) (lf 9298239989218691383372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1044912086343942156) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 10477894764999764770828) (lf 7896125281440327368728) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 1004411579695415334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 91266713321510) (lf 16846250187) (lf 16846250187)) (lf 3309929))) (node (node (node (lf 172037) (lf 117658683621416) (lf 172037) (lf 172037)) (node (lf 892971) (lf 981886979388424232) (lf 892971) (lf 892971)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 111056580591672) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 1135039060579942512) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813353) (lf 9150666023434607001652) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 9002758782482003574796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056881)) (node (node (lf 5838675991) (lf 1117024657037197328) (lf 5838675991) (lf 5838675991)) (node (lf 98531217785703672605851654) (lf 122607492390962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155989721284) (lf 7748398204264028389396) (lf 134155989721284) (lf 134155989721284)) (lf 3309881)) (node (node (lf 221199) (lf 9150666008041444212760) (lf 221199) (lf 221199)) (node (lf 6241755211) (lf 1044957720505810986) (lf 6241755211) (lf 6241755211)) (node (lf 16175194347) (lf 801734198066298922) (lf 16175194347) (lf 16175194347)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1116988376039227438) (lf 10134560903) (lf 10134560903)) (node (lf 1974447) (lf 1135019264605519912) (lf 1974447) (lf 1974447)) (node (lf 134155184259268) (lf 7305676339897124077576) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905708437736) (lf 7453376426261984362564) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13892706439) (lf 810733698323546128) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909034) (lf 7600977402648716738632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733389981) (lf 801717706734059532) (lf 121510733389981) (lf 121510733389981)) (lf 3408145)) (node (node (lf 1253401) (lf 963853888912687128) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 1004393985764278284) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1098959680723943444) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 1400995) (lf 7527091322972686172188) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 122609640030264) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175186152) (lf 9002902914162754109482) (lf 16175186152) (lf 16175186152)) (lf 98966985670672))) (node (node (node (lf 79791760605869319544422404) (lf 1116999922186387510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929043885775664726162) (lf 9150395804158429397038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 8117450172732132589576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 9003002007648207601732) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 810743593928343568) (lf 12013723795) (lf 12013723795)) (node (lf 16980025501) (lf 9150666034429723279432) (lf 16980025501) (lf 16980025501)) (node (lf 942183) (lf 8560172032700990390284) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 1269787) (lf 7527091320773662916632) (lf 1269787) (lf 1269787)) (node (lf 7047028745) (lf 1004400583371014164) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 7231889380094826070054) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 10847144912193109417990) (lf 8855364982673246896156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 61028197556295) (lf 122608834773062) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 990889780730855474) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878300893584719896))))))
set_option maxRecDepth 524288 in
private def p30877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3834fa38aa216327d0c5c10b7e14827cfc14f05693e763c387b98f761ee27cdc5510b113e660308f97808e02227cac24d0469345e1e383e11a2d3e4e354869e9f230c2402081151ea60c827c7c317062211927c6c4eb1d963e0431f84849f17266403989229f130c542d185209f0f012c0494f859efe3e027c1c01d01113e06030820a9eff15642aa86b49efb1e7c36bc7810dad3dee0ee8551040d3de62d180ad04713dde35b86030d213dd629485729ee717342e485209ee311b424d4f6f9ede39dc1b68e609edf0de41b08e8c9edb3db40b5816719393db6675816519493dae1bc852906413da662d8d3902ce37227b3c6a90cc92c7e58b84cb163d3d9635c86909ec705442414f61807a0c8a7afc1c302ed0c8e29783228eb31e043ac4f5d838605ea7adc7810dd53d662ee86b49eaf07840a680ff0416144413f4f5585a2181a7a9c75b0ddb1d343764f518a1e14443424f4f8a0e14243424ecb8ab63b2a7a6c30907a614bc18f4f4b84de1cac3724f498ce61ad27a3c31309da13ac1ab4f4582ce0452395c7c10e553d0e10d82111b213d0629a85311d093cfe083844885570c141554f3d8d861d4a79dc037063d08260ee806d04aa082279cc0a307653cde0c7818b07653cd62178419124d1ca63e987289e671e1437fc7c90dfd3cc60a8817a9dd3126477446738cea19cc29040cb8b361742063c0c70026032a797c1dd04110ed605183b49d9707747654f2d8a7218642c44f1f830612aa206c4ed01c2103278ec0a3076d3c6e33d844509811e2e3c6878a9e2b012c07b802c9e27053c0bd4f0f8ce206141704f0d8d023c1e2df86b49dbf013c19847c38bfa041c13f471d851e03b408b46d38a5607aa365c54700b60d02363c7150d871f0c36945239ca21b0c291824319d61434285850717c208fc7838edf1e3a37246cc823705d608441278c71008a3c7c0e78ecd01111b0e3618e4f0a7638bc72883d30d86393c38c86cb0eb214ec717830900863c3a291c6c31c9e14ec71780430a72394c72885230a1a141c0f5823f1e0e3c4a361ce510d8e31c47868d9900a6151410f80350a1a141c11f8f071b923c6c11b8713048a1b0c38e81fa9e1b394476fc50d0a0e08fc7838edf1b913c2e218845e9e1319e435a4efb836e03223b7c7730fa61bc2363c6c71ca11ba61ea8cea86370c2418d46c79e0e3bec72985230a1a142c2838f091e1a1ba471780491ca200b478a8d5b007e3cb47858d990a8a3c6c38987170d861b1c3c787af1e5639343b7830d0b2a140a3b7ce3f07c61dba796c5e30bca39240838dfc9e571a2c3044f0b9ca23c2c78c476f8ede0eda785cf090a1a14147854f159df6394c7848f0d0dd238bc0248f151ca13c762868507047e3c7278ac2431e2a33aa794c24319d53c36286850b052e0a346ad8dfd008e03ec01646e98dd21c64365875900860c24291837106411ba637483bb00863c2429181eb1e1a372411e8ceb1e4b011406246e980860c247848efb1ca6148c3748045008e33ac6ad82971e061d64365871903d608f47868dc88dd3010c7848efb1ca6148c286850b005a3c8c3ab87590d8e1b2c37487191e52372478681eb052e3c92794c04301d608f46758f151ab6030414b8f278336045a792c28d1ab603ec6fe4f2386120c8a78ec2391b913c26784803b1e3a33aa790c0c1034e073a78fc05f00ba0bac0e747a38f6a1e8a784cf0900c23c6c6cc4f1d80be01740088be1018206ac0e74f1b9df6394c291850d0a0e394410981eb047e3c4e1468f131b913c267288f091e3308fc6e44f098a0e14340318e390a8601846cc87130d861c74028821303f6091411b4efb9ca23bec784853d1c5e010c72885230a1a141c121823f19d6372411b8239049a0b946cc8dfd042607ac1458d5b1e2f012c78ac1b101813c4e11c82e51bf93c36286850504263c3277dc7190d961d6429e8e2f00860c2429183d306451dbe3b787af1df618243458e4c9e23190c0ad82b89e1f148c19147658eca1f043a84f0d9b323c2e12682089e133944783c23f048637240508cea9e0b05cc0e74f038a6601041914f0181de045a77fc64302b6120a77ec1d5038213dc38487d30f053bee24e84ad1c923be618785e301de10f277bc1171deb1c5c779c7a50dd11de60e087790f921c2a778c65d0d693bbe02683309ddb04fc31681710cb63bae37c878d0f793ba6182813d0c5e0ab4773c65b0e661f4c3db4ee58cee1302049c0a101810246049801101213b8e18a85a3015a0ed2770c0a11dbf093411b40f9826e03de07c80f7039d10362e7840c9daf13b42e784109d8b078414f8ec4800f001c0018ed69dbb1794137472389da1032367c6cf0e453b6e3e087648ebb1b0c3ae4767800215140fd47278f821c9a3afc75f0ecd3b660a881ce8e831b3c3a0479b8d8e1dba362c6c50f351d7e362875e9daf16541cf471f8f861c7a169c2a705a53b563e0871c9da7001c002843a8dc31ea43704ed182aa05640164ecf82ae054c0164ecd829a052c0164ecb80da082a764c4e907461032763c0b501d109660ee825904653b1607d85f304fd3b0e4d2848d16253b060c5818f076d3afe75f8e4507c238b275fc3cf079238d275ec35f06f20dd46424ebb8ca605ac4d24eb9885e246a75bc42512413ad60328069039d0c76184831c9d6700d401f803b1865) (ReplayFast.packedGroup 6 0xfb2806c3470815402e7658392a01304a4803c14f02f140161a3840ea00713841fa500195560c820c4c189031600b27ffc1cf055e09727fec12902f13fee31d86b48bef17dc35a4ff98ae63fde36287149fd3060433682e29db313ac76c4125824a046c0164fd9844a0b8a7ebc32507293336094817c957f063c7f44abd817e04c40dc4aab8e361d6a550cecf05752a5e34184c494ff10fc2624a258096030a4eec7770df9245637f870a848f1c1c3e741a5834a0bf41234875999a090c6f448739fb20922123c9dd034a2afc555887510e62454215841b15422acc2e185df0b0215ec3398247098e13347fb8fd71579091e0ea8abf034a289417b825f152e29fc05a8181019e08940d186fd0e061ca43708247042203a2555caab084a24527fbc4c71ec3184c34f4ded864a0e326c0c1850955318e2718fda95870c941f74a8f829e0aea36ec55112f1069655f8ac3122a1094215841b15562a84559825f034a0bd436e84c709962af419286df87460faa36eca7f152e08942158aa1084a2aac51284e30dba1b7c6e58c63043a083c6f68d810af625e60308f2e8dbf08cc7bc80bd07e11b76073821b19da372c05e8232834b245455f825f14fe033c20d8ab3084a2aac0ed8ac313ba0c0426a80b512f2069403787a90dbe1bfc0d1817f03062af43418fe8834b02d453f80cf144a06943d48c730dba083c3948247047e32420d2ca7f060e06945124979957e24544ee80b51586135412f8a7f019e109455581db12f201bc5474979957e24544ee80b51586135412f8a7f019e0c1c2128aab03b628944bc8a8f8f521b7c37f8f61034525e656189dd09aa076c0d2c073043608444bc817d02f6042c54781a50e0a1cda7fac5511e5d3fce09f81709fe3156c1aa4fef8306133c7f6c66b09553fae3a687cc9fd30e8c2614fe7825206e27f2c3a7015d3f8e1d1840c957f2afc21789149fc33b340bd4fdf8686102a7eec343081e1abc2424fdb864a0fd27ecc6a305c53f5e7d0832507d6177c1d4857b0a413f5679981a29fa706040d14fd1814603227e7c6ff0de516f6384808c849716f41254fcd8aa23e027e5c79b0ead3e5633584a89f1b07240bd4f8589ee1a4c7b5c7930f091c2602e805f039d1b2636487089ec3060c26b8abc9eaf07043c74f458b86103a79dc04501823cae00d80889e4314cc7de4f07889e3bfa776c0bd00593ba62e185de9dc30d0c2424ec78cd63c7a3ebc6bb0fab135427b47d3820e17f414047d180963c823e4c1dd1f191f1e0ee8f848f83124c77647bb80663d123dac52d1e551ebe1648ee88f53074c76347a787c23d823d2c0371ed519d633a8f068f2f07747ca478d829e3d5a191c30906451e061848f3a8e3b010438e477d83be3b82124c30704910cee185833a86830c2c1a042ad860a0ab2125c3070495091e1838246873f0c341cf42a9860a0aa216fc30305bd0c7e184831e8e9f010418e443b861e10ea19ec30b06790cfe185833e88730c3c21c46fb8e9e1bea3a5c74f0e951ce63a787388e4b1d3c39241c18f1a0702382c78d0e091d363c6877c8dc71e3437146f98f1a1be20c3c74d030d05263a68148801f1d34007471b8e9a1c6a36dc74d0db51b663a686d88d931e0436447958f521e9a398c7bb0e611e4e3e487c68e8b1f243a247118fa61c42366c7d30d991dde3e987768ee71f4c3b947438fa61d0a399c7d30e651e463d287ae8eeb1e943ba473d8f4a1cf23b4c7b50ed11c363e0870c8d831f04360476b8f821daa353c7d70d4d1e3e3ea86a68e231f4435345498f2e1522281c7930a051c3e3c885028e1b1e3c28147098f2a140a0e0c70f03811bee38881c08ddf1c340e046cd8e1207020c3c6fb030d05263778148801f1b3400746c98d92003a360c6c1001d0b8618182e085c70c0c17143a1861a0e8221ec30f08793ed60ef8fb49dcb13a47724f8183ba3e027b1c4eb1ec53e260ef8f889e6f0c5479b4f39862a3ce279fc5fd1e7d3c7618a8f1c9e070c247814f0f86063c3a1dac31507691b2e18586ca9dbf0c4476f4eef86223bba78dc4e91e35104627684108467077c119423783be08da11ac1df04690cc61888330897b13a425e43b9862a0ee21d9c31507650ec618a83b0881713b4205440989da1022207c4ed081d082e0ee820a840f0774103420d83ba083211cc1df04710966052825884f7078413d427f83c209fa224c317089108160ee820486ab0c4c1aa448789d6121a242c4eb0909120e275848285070784141427d83c209f2140c1e1050108ee0ef823a86af0c4c1ab435386260d4a1a7c313069d0d461898350876f0c541db447f89d611fa240c4eb0901131627484c4898313a426044bf89d212fa261c4e909853b0618a8ec09f5b0c4c7d64f7983be3de277fc4eb1dfd1f0e0f087c29f93011c7c18136956f14e431446f58f761bd2547c139029e05445478ab70c620ab2104c55b04111c2e38581c09f8f3d4c1904fc581de3e42375c7810dd604527e1c5390b123f0628886289f1b05447c681768e6b1eec39a4fbf80ca073a7dccfb90c0d3ef63038fbb86423ee63ac87b09f6f03b47c84fb5849e029411b4fb39eb61ec27d8c5590aa219827d7c06100da0e427d6c06d0ab60d5a06ec0dd01b200b2190c30906413eae28980211e5d3ea631c8fa7829e0ae279ac4231e693e960c081a08e0f)) (q (ReplayFast.packedGroup 6 0x1acc20c85df1381034e06980d50d81460e24589aea30313a48b186b11842197c8b8517f984e13bc610517d8d1630b28bdc133129125d62748974a2f313ac274915aa2ef1ab434f5175899a26828b9c3df1e4545c624589baa2df084484f49499292133426a89bca2db11b4601516b8d5a45a6312869ea2cf3d4c0885163a2c624e28b2c4e909da3ce45ba83e1185924be27584ed22ca24a4209892ea2cb13ac276841b084a2c1249cc4eb09da24e420c842f125d24e627584ed1646106c49c51638d66177a8b0c0fd0891457e27584e901d603bc0768b6d16c617f4224515d96da2d8c8adc3171e7d456614b81eaa2af2da47d68b5ea2ab018c1a8508b8d761a522f4c5e90cda09c27f8c49909a219647ce84f693ff01b47f8494f93fe422c4f24949929e25228a9d01d0ae145461ba8529229f194c10b8572a1db1264876514d85ba08e28a5c05b03f545261268f2ea23f025c1e6911e98cb08f463251478a9e0d4a8a2c2e51ef1450e35785dea28310ec0058340a27f19dc25e513d8c9615b289dc50f1e5d44e62d183b6a26f0b941405131812e165489851358a860db402a833ea0ab151482a513386fe17642b85131879e0e7a897c6ed022942063219080a25b0d3c1ab8063072930ee01d8035187544ae7e58f22a1bf1c7c38a41f183e207cc364409981ea17ac21e405787ce437a007c09900ae003a781c7591e0544a600a80230189449e00d80c4a24b3f2c21d5123802a008c06451218c9a181a88fc49f074110761bf854300aa15c403e841d067d44760118282a237150c2ec83650ae13df603e8f7d0ae144662a185708ebf1d7c1cf511781de045288ac1eb15560c7a889c1b10191444614981eaa21f1d743a88320a21b1b6403f50e7846a439c119510b827e41dc884ceeb02dd441e0768114a20b015403f5103807e059410d86c69fef3fdc2b751018086400680081eaa1ff168c056823aa1fb3fdc2b850fba1ee04144cf50f98b320e7a87bc46b09163b0a87ac0ef0bc610ea875c527051e43aa879c34121e310ec3cd87609ff314ac7fc86d2a1df13244dd50ed9276123446c4ef581da0a2c77a50eb8bca4362874c03f0522059477a50e78a1e006c10650e58036030a871c21b21c305ac03f50df895a3c7286ec06306a9436e04d8599074143663258606a1af1cdc37c816ea1ab041c2fe8282a1a70e24868c04906613ece7d981149eab3d5408a50cf822a3ecc30350cd8be609f2865c3770641432605082329deb045477a86d2a18f00fc08a8ef503d543161af85431ee9430e021908ea183153c1aa50bf8bd603d421d50bd82d204524bac975099625ea85dc7910c0d42e630387910e2d42de2f28606a16b04bc0bc50b380c2081223bc49308ed42c6181866d0e2142be857842f08322472857c92108362baa2fbc5fb0bed42b63368692a15714f477750a98c26188c7b950a78f36140a852c0a7013a0fba851c3751ee9428601a821b0a6a0a4c363c07f0d8e07aa84fc053006e01fc79e831c871f18b409f86bd03b205bc37886f90ee61ef423c865b0666157c1c7509d832e1a0c260509b8c32198a7b5c6bb1ed542660c0866d05c1425e3188147055942561128fe8a12713540d14477827e18b423b509192ce16a44b1508f8a6e0c82814c18120523fa278ac0a103be3c52846cc7702ce3572835d06b0852106457649ff885210544ff508b883227aa844c4950932122c23f8992a10f07540c184cd1fab3f5427b505b83aa416a842c2c9027a18bc156507da0fa39643278eb0a0fb192c3298e5ca0f341e483e4b359ef2077c26280a9032608e428c802c96072cd4842848b15f6132c581508593ce135457b4b35892a122459884cb166941e624b9078a10712244af508182b6121a4a7c4cb129d41fe0ec8170a0fb41ec57a8499132541ee245848d133141e624a8489136941de3168658820b12647614101820a04040e750759d3234841e48e789417134426984c9141541ce21f847ea0e341c426884d5128d41c64d384d3129d24d621284131269401606f85c3200941be0c783a9098541b627180bf065e0fd2835caff082a2cb2834c6bf0b5219ac2658692a0cf0a2c69c5065a0ca24fc20d8b2ca0cb10bc20c89349fcb173c070840e8317062c06d8fe4a06b051c81a5063817a0e9c1f642e3830a1d0c1714d818ce23602830d061126a105449150618856106c576505f8826109420f891ca0bb417449f842312594176212842f1639416e0c08671099a0b8c814d0290345164619284e10dbd163e2c785050b21416608f812d0059415e02280c0a0ab014c0fe5053888e1182828c5a10471413e3358692a09b0a5414782aaa0971be439b5049a0520682823c047011541160a982b4a0870ad431e8280a0830994787503f84ca0b8281ec0fb04f540ee0ad8484a07305442424f6b89ee3dac34843ab875610fc35484c0a06f0c5c18a84be9ddb138c0e1814d02963f9c55e8eeca06b18c415543ab887e12fc24183ab1da140ce00e8136a0633f3c0cf502f828e18c47ab502d89860714391502b848e068a814c7050e91409e02580c0a0470b8c81184aaa04b0c0c3a186cd05c204e413182b8a0471d343a45021838a130a80fc43f1dfd40763628752a037011c384802ca0331b8407450178e12022280acf6b09ed404e2ab8354a02310c4232500f864a) (ReplayFast.packedGroup 6 0x30446148c2318362fdc1e4849f161e122c3328b18823f17cc89b400f802a3e0a001cc21001e000c2778c2708b62e440b48be4820b0f9c79c40d580b6151c19f400f81aa2fd400783bb22ca0ef460740d5801e03545ba83db1859035600783bb000613ac35884e909da3ce460783bf184e112c08f8c210cbe035460c8b5907324634601846d0d91003e6108435001e2fd400186b10cbe04141f486fa886b30bc0078bf516ea10d461086b10cbe03542f48c0f000604141f186fb89de309a082c15f09d604122f4d18d1806000c2f48c270896306423683f909d613b4364c499164917a604b918d18060c2c02483110006057c27584e9093e306479f845317a62e4414780ed0072067408b86e50d82014404444358d62308432f8b5916ea000c0af84eb01ce43b208fc00308b230840b38b90801f010c18c800f0862047c0858464866f076435e84f71f3a196a08fc11f00061264610411f972230bc00785e30a663c8c3ab87910ea21dac00186050c0e45f46138c2d036a308408f80eb091a10ea08fc2850006057c09b804b04862dd2007c0d5185e14cc79187570f221d44395875b00062d1427584e918320c5c79f8bd30bca003c5c8844f1842309c08f917d0c09047e24c8002801f1794376853306120a3c38e80ed0c12181c0e881830bd209c413784cf095204f43bd877f0e6a1d2c37d9085001e3fa206ac00309d61ac42748c210cbe12642468b30800f0b443e040038d92303c6168595000e2fd41e38337184e035460c849f0006047c61785e3087a003400283a10eca0c8a08fc0d518320cdc61386c9181e127c0038bf5185a000c04c8bd3023e2e4414f843480070f1c2ca876d0f361da43ab83a100060c8a21ac11f1722001c5fa8337184e035460c86c9181e127c61683c70b2a010c19187511db61dac1d0809901362f4c5df85f301f644da08fc00717ea035460c86c9181e30b41e3804101de0c8c3ad86ed022a0a445f240d5985a1b24607800717ea0f1c27584e9062e3cfc5e980d517220104076917f0645035627584e9062e3cfc5e98337184e30b40038bf50a5e1b2460783c701aa047c22a8449185e30842f0868b23160c6c3ab8791051a182219bc3371832113c21a8b90866f1b2460787b50ea230b40038bf50a5e16541869163066e2e4422d8c2f0bc61c342a0916c866f0cdc00680030f6a1d6c37681110336042c3648c0f01362efc04b8b7501aa072c0bb8433808a024a19bc7b50ea23b6c61686c9181e001c5fa83c70b2a0e842198b91086a0cdc60c4435800e2fd402087b50eb61bb427584e9062e3cfc2268bd3232230ba219c6c9181e30b42ca800717ea0f1c3da87511db60e84297830d01aa458c358812f089e116c60c8c210cbe30bc21a843308da2acc60180370e1a2d642a08b3980c63d1a3dacc2d000e2fd429786c9181e0f1c59c4337985a001c5fa852f0d92303c1e39163086a10cc19b8b590f6a1d4459cc31b231630823dacc2d000e2fd429786c9181e0f1c2ca830d1db60e7c1fc8c0300c63d1c2a0870c866f30b40038bf50a5e1b2460783c70b2a0c3427584ed006e0dcc3c087511db60e7c1fc8c031f5a2ea402986c0800f001c60c918f185e30b43648c0f22c61ab435884e91842197c19b8459184e1a7c24f868b09162ce219bc007183203548b181cb184205dc236918d1805001e616918f185e14b418886c9181e165418680d522c6072c27584e91e7e114c5e98b910bca03b4147844b184e05dc1e587b5231a1eac3d88c031db61c347ad8337000e04528c6c4eb09da46328c5d18b06ba300a8cac9d9099a2a9a8c9d17908bd4646076828f0229463e06a9163039613ac276845108ba3064610817708da300c8c6c063070a0d428c0c3c91e452ace276916308da300c3b585e30d92303c186843d0d8201447a385410e1a2f941cd864f05262aca364c4eb09d213b44d58bbf0d9230648c08b9101fa112428b83b901462dd41208c2ca31313ac27484ed07660ec401191858a2e11228c0cc2d23022dd44d59188a25f44bc3ad518189d613a418a86c918323cfc5e980ed09da3ce461683bb07ca2fd429780411e4645fe3ad86ed05160452364d16309d213b43648b751e72028c1f283b90a1e45b627584ed184244b48b649ab89d213b44a7c0ad0b460ee2364c243185912ae2f9828088df177c4a740d581aa3082201c01b018103568c2917f22c613ac27680d50622116422b844b07d20f8c1928b91185e460460c8b75185a303c8c6830f086a11b401c80970b2a14b4601834f06a2150402886c881ab46148bf84e3077603542639163168a1ac45fa89ab185e460432f85330cd6460c35d848b09122534409831b030607543ab8791231a181c8c78c1908ca11c4237810b03421bf43bb86cd0e22100c255518f89d613a479f844f17a60a3c5c8518d89d613a421985e518323cfc5e949ab97ea46148bf83bb22c6116c2268b91183211b4601918b0e9e26ac3a8518b89d613b41ac837706a2018c5ac49aba30a45fc27584e909da26ac60783e7225a30b45ba850f077202b48c4c241177d26ae27684eb17ea0c248b186b309d2177c8968c2d0a8214bc2ca870d086626ac20c89b8a2e313a48c1839922e1460e276918281ab03548c2c6b30bbe46148c3c4130832268a8c2c4ed1363267421189ac81ab45fc27084ed1362))) (q (q (ReplayFast.packedGroup 6 0x3e0c79f89b597923eb45cc40398396042c0bc85430a8a2dd461681690d62157c332865309d626d4244899909d226ec27c84ff09da3e441ef832521ee45c426484a50df63ce422b8c190eda00e47d990d89f0713ac2768ba31f5a2ff27abc045011d3c2e27c84ff22413b0e27584ed16a23eb45a44c2f852630b627584ed17b63eb45cd4c1989d613b48ab4c038426087c5a44bf5814208da3b4c76917fd2e4e27584ed22a92cde0e586b105763b12363c0530d8d2ca62758aed891612644b9470f972630640018aed1806000c2958b3716522e545fa830d0e1e1b142ec856d0c962e2a601c00315da300a613c4e909da028c1dc4b378b2a165c5c389ab16f92bb659b8b8315da2e2a601c00318062e0c22b8b8f09de2e2a610c4e909da0f9479c4c03980630665c389ab047e2df2601c52b1652010c1e3831f0ea61b142ec8c030ae1303e17e80c0980708745c04bf589d613a42f185e51712456c5bf4be587f22baa5e9c36906be2fc25b5cb6113562daa5e0c27f05e12b66608849f1835283656c8a0c977f15142a18b74972340747ba4b5986ea428c80e831e968b178c303403180622d064d587a2940313ac27685450a86280259bcb4106be2e1256cc4cd166d1e8e121823d17811d5607d81368db70fe406a45b1a03a0c8221bc3790f0107ee2a28053043207ea133c529086d02ee1fc846d135100c61338031048600ec22d845900062fdc295823d01761d6c38d85b117ce000c3588c310cc2193414981a48b63072c35882850da60874109821f17622e6c5a6829b00c2093415c8204886f0dc418f40bb87aa3c8a04bc3751f7900c61338003170e00c404b8b830a5200f41e4835f063e1d4476d83f922622e4a04bc0030d62025c22b8b951716197c325844b073211b45c4409786d22e2a018cb8704ce000c5c28ad901762e0c5c984ed09d63eb45bd918d168e014c10c803108962e2404b830d165214942ca84370f3244ca21bc6c1086e1c3205dc003170e0f2401e85291e4602ec3438b930eaa1e8c1e485290b2a17642d8443587de139a05dcb87086a099c5c38003079200f42948f230ea23b6c04b839f0eb61b6c18c80b109d20fbc05d84e6968313ac276835906f20d440318b4695b32e1400181cb09d61ac42748b8b15b22e0c8c6817708ae2e5432f864b166212344dd4ad980062e2c04b8529007a0f241ba831f0ea23b6c1d084358b2a2e4a133c0b1038e10d41338b8f170e06e456c8468965313ac27685450a862dec7d68b8495b30f345ca80030d622e2c32f864b15b22bb44f6832516892bb61c08369168e46345c249ed899a27b256cc4eb09d22cc458c8489064a2bea3b4c4e909da0d941fc8ae884cf10d43b4826709e62b641e6845300061ac432f8aed08a613ac594849f168213c41928ec302522d1626689f896830e041b48b53231a2ff2594c4eb09d22c645988325091213c2576c3cd09d213b460a849f16322ca4192841515f52b6621a80030c0b18145a28c2489fb192c60544f389de302a278c4eb09d22bec57a907b099a04a44f644a589d613b42a2854317423eb45fd44a38a0213f48a04401801610ea05dc19b083602ea1efc4eb09da15142a1839b973a3eb45f542678ed210d400184eb0d6213b432f83df17da2fe45f8864b04ce10045ce84a3093e0e6c5f7835906d22c4c5f58511069d128e5ce81cb09d61ac427488bb08be3cfc5e382bd15b20a9c5ec439b8a8a192c293830d093e2fbc589839b0bc21c3c3628473842615ca200cbf917e2192c293830d09d613a42768fad17d6150c200849f17de0c5c79f8b13178e0e6c2f0870d0f560a343034401839613ac35884e91176117c79f8b130a220ae47c043ff89d613a427683fe84cf000c5fc8bf10c96025c1868b410d62197c27584e909da2d3c018838104ce2e747d68beb07220ffe5768afb15ea10041ff84f309e21294251847508e63d5a133cbf107022fe4325852709d613a42a2821900a615cc3cc879d1daa1b043c8905508be0c5c79f8b13178e1784133860687bf1ac421a865f0ed2000c5ac83df0c0b19343258be087bf18141ef4b7589d613b45d28fad17fd2d660018b590a8a150c3b64b5980063094358865f07be2d163298be89567018404746058a5213fc2a285430eda00f427584ed22e61d5c3c886050d1628065d58fad18091db627584ed175a3eb460343df87be00f42948309016213a43b68c13184a45cc3a88edb15661c341cd83ed16310e6e27584ed07362c94266848d140204a48c14b1389d613a48b04ab389d613a428085e1223e458460e476d807a14a48b987570f221db422f47b581f60a023b6c52909d613a418b8f3f01fa11242f086050c0e1a2c1468bd48ed310d400184eb09d2303461585270ed21db45f987b5182e0c5c79f8bd1183e17941ba864b051a3ef23dacc0d086a000c61587691e161db60018c2b0a4e1ac42298c170cbe307c325876d07020da43bdcb57231a30023b6c6fb09d613b41cc846d18023eb48c68ba716ae014c10c85730f3e1b5c246807e873313ac27484ed16622bd4592832507322c4a3b4c6fb0002001401e803117e62d5c229918d182e307c60085e308da0da487946fb89d613b42a28543174e3eb46004435886a17a61218b928133127c04c429f8be603ec14f8280886b115422e824301620fcc27586b109d2) (ReplayFast.packedGroup 6 0x118427584e9062e3cfc20e8b55179e0a2c1ef441d82d2059c5a6439d86720e742268c1f02ce2d5a1cec3390216072c0bb81090666157c1c88b3917a614a402083210ea61b143ad86d90ea21d741ce875d008214a40848b55043e10721cec33300721ac4844848d0ada106419d43398216072c0bb81090666157c1c88b3917a614a402083210eb61b64376875109d61ac427484ed132626544c88339167a2d7c1ce80ef182a199483d439d86720c2c08880d30d8207540c1839d094e2d245aa44a788ea11b45a18779094d2d7e08581cb02ee13b44c8804106421d6c36c844d16ae2d2620d807a967b042c27584e9098e133423081110be203ac2244b3982122f4c19981cb09d613a42af8bf1167a042c59c8b4f072205dc0b38993132a11b483d8bef0c3211344cd84cb17e52ce659c824317ed2ce604580611672023408483330abe0e2a59ecbf10abe1c3c22d84ef17e52cde2f9862895eb00fc77b81ea93cb08fc5b047b3849a0b944bc850f04691e3e14881ea8ca3057c251c0450945179e3868593184d13c635e908689470184044446f849a08ca21cc7530d8a446a045c08b17490ffe34384e687fb1acc276832508dd0e664f8832513c9022e084855f06d20e640458b9d07fe13ac27680310e1e2d7c2298c2117462e8423683f915cd022e1cc810906d200e4358855f0a52010c045870f07fa2e8c2278455174e197c3d984f087fb0c2c23683210ea21d743b584a30e1a178c2f58bad166e2e62045c0430a520e640848369167a0c2c01c84eb09da0c843a8875b0eae1d4c3ae876b0dda1e443ba86c501162e9c7a38af5174611b421d843915ce0d042f3866f01a601645a481c186d204447b88651030607540e083fd0f1d2bd627584e9062e3cfc2268af49e8f13ac27480ef01da2e8c8ad8b9896930e640848369007213ac27684990ada123420c8ae68117010c08483690a520c843ad86ed0ea21d740858399007213ac0e384e9098e3d1c578834109921334005805100aa2b844f38111169206e405f815f01153d1e08483690a5213ac274846d17460c5c79f8b9901da1234617c28b1f210e6608483330abe0e641c54c1980462fee00a80c095eb2e648758bac87332bd45d0810906d21ac42af84ef174e115c32f87b3089630641cc4af582120c2c19980390abe26ac5cb8af516be00c45fd8bab0a4a165c1c5845708962eb45d180ef08da178c853843a95eb30841c543ff82120da408584eb038e1ac4274855f15ea2e9c1ff8ba118422d7c0dc819d13ce27a424584cb13da27bc30c865e95eb04241b484eb0d62157c22b865f0f662bd42258c1988da2e8a1ffc109167a2e9c1ff8c1917590ffe1b486b10abe1804325865f07fd306622b8bfb89de2e9a59cc04500922d9a3d9cbad0c962e92187c325018904260848ec3043e14ac27584e90abe3d1c387830f1f060c5c79f845508a61ecc3b68b7507360a347ce430f8abe3d1c0188c1902123b0c01a852b00720c3c7de876d0bc63ecc5cf8b390e1a1c4c61783de9673164c6138b3917f53ece27584ed1f5a3ef43b685e3061e157c7a38031183214ac01c8bab20021c343cc8fb2a003164c2ca8c2717413ef61878f470abe1c3c7de845d07353ef60848ec3043e14ac01c84eb09da1e943a986c51f663eb48998c049f670424761821f0a5600e48998baa873713ac276839a9e8f2dd40848ec3070230b410f852b052243a400591028f4f43f40f5410982122e7c7a38c190f4e143c3be89b49e8f04241218c04821313b42758fad231a2e742af8f470e1e2e4c1ac852900820c843ad86ed00c61e9c289851109d2042479f84490f660054075828b022a057c04441099e8e13b42758fad00c61e9c28a85130a1e042460c8243175504260848b97047e2eaa084c0450396071c050802d04720b940844f4789da13ac7d6855f021600c460c8bab047e2e5c785c0a11e2d2ce62cc877d176926d65da823f18091e9e6168b390072157c295821d0f4e3c2c149870f0eda117422d8beb1802301402183dd16ea194c5ac47a7936a1ecc6168b390d62157c3d38beb1e8e1c3c22e876d0cc2193414d81a48f4f26d43d98c2d043a14ac8bc8f83061e2ce402181eb0e321d647d98c190f4e30127d9c0430a562ce427484ed1e460eec79c83bd17f53d1e4da87b322f23e0c616803f043a14ac0f587191eb62dd4500c0ef217926d659c8b9f00c2072c35882630572082a37dc72b0e1a09c42c9914c894b011404640398a8a150c4da855f0a8215142a186fb1d862ce401c870f185a12943b6829f05ca280411f8bb4807315142a180391e170a446164bbf8892119237dc5450a861bec4dac7b3185a0a1c01c46fb977e0e040378039050a150c2a28541039613ac35884e909da157c616817b0cca05ac252865313321db42f989b51f5a0e4419289a508ae43bc37d49b583961ac45cf82bb1e8e007413f47b389d613b44da44a5852600e21efc21f03d5025e01f8114807315142a180971f0630b42af8039043a1c3c0188c1916ea13e427f8f9d07be3084252845d0eda3c2c3d587b30ed61c6c0f58005087a127c22c86fa9f3b010c1ba9000812f157c01c870f0a8a150c6168b750ca613e427f845508a61db41ef8043012d00e62a28543185a2dd432986b10abe19940e584eb09d213b4085816902f2204c01c80ef01da)) (q (ReplayFast.packedGroup 6 0x18542ff51e7890611fc0ac8352a3cb0c5c189847ea3c7078418b85fd0a4147860d680c884ef09dc15c51df84ee3e9a8eec5fd08c9476e7688484a3b3110423f46a181c6073a32cc7870f0a1ee43c986590d423dda8ebc0a5046d42b633581830d22425612381a08e8b42540c0870b8e8a1c2a80ad01521590aae39a82aa9fe31adc268849903b23dac3508ff09f9f13440ec908a9207104c481416d9f9e05b2884d1090cb147561728234950b106c2128a84a3a7008c00e80e2857b056c15e5089884a42228e8c1d10d6e135424c908ba02a422a8e7c6af0cbd3cce79984f6a39b123453651cb85e60a0c15151c980c6102a3b7c2f705f60a020b8c76f02e1471e09e8fb2a06307547e94b2d965a104c58e4f6f821e3dba23cc62d08f13dbe0e8903102dd0ab615686f09d7b3dbc75e51c580863c8a8e1c62f0592196a8e0c6270a7d3afe75f8cf119c60f1c67351bf898e0faa8dec0ef087546ee24c86bd237305c47758658a36f056c15d51b5808607aa8a5c54722953b9e7739096855b1ccc1565181820646028d9c1832056413a8d8d183098546be17282a2a35b113477f51ab837a068266fc28d19bd46a68c7806d0b9e3cfa7bacf75203b407418d51a7937e12345994ab19562106c48951a591f2106447951a380d2082a8b2c09f22c946860db83eaa33f0fac062519d96720bd4049519b92b2043c4e3519985ea415a8cbc48d15e546460cb82f0a31f01b4797518b8b5216ac52f49339266104c4954ebd99163af463e5183832e063c180518185ce0a028bfc4d7087e117a8bec6f50e6a1ee47d9816f051e19628b9c49909e145c6226847ea2db1adc3018658880700442015165835603023c0c3c70f0145260259148a2c71d443ae8340a2c30bac11c5157836e11a28a9c1b7018d454627084e5018d45363268eaaa29306c409b8023018145060808448a26700dc8995137870e018c8a3513380fa44c679e8780876b0f9c1da512581420312890ce851d3e0f24696511f81fe09fa88dca5b0b5e29e2885c5e51e41440e0318352a1ef3de41f750f3a2a60c7a877c01b046d2d662948b58a1d7124c88550e98a4e448286cc0412301434e29291329deb00fc77a50c58522440a849c1d5212530be2158c2e901b0754406466f899a19ba1efc52b07bd1e3e01f878ea17b00f48c050af8a8a4542853c52522352af62718abca0df14dc18d4c3b808630ea26fc4df20dd2afe26f8abe8f4b0c243d24ba981162ea221bc529086d428e02683e51fa1422620d8a54a10b12b41db507b874e036c205503b8c8640ea82ac54b0a9a1ad2800c55122913efe29d90d29f7b14ec777493189b624c27d9c62f055524c621f84c0923f24c448f841b15d13e767a390ae8983063c2604931885610544984f839f060dcc1b38e609f0732141ad8c7c9e8f10ac214841512653cfe2a98352924f019c0e7441f883e10ac20a89269def10ac214841f125530be212842f15c52d7e7bf820b029a3efa59fc5f70501203626684f69017202c406852091671234459429984ca0a6259ec5c70a412ce60508238961f1aac34f4a058c42199a4fec9fd08322812337c1830cdd2bc60ea81a08cdf07540d143fd87820fe458443cd982626ac5e140d389d227a426a8afc80b3071c274855f00b21144069866f16de3054018810b08ae06e460f819d07fa0f3460589ab1776090461143cd893e0f344fa43fd8abe00c460f819d0abe0ff2337c05908ae034c3378a0396e61da61218c288cdf04241b480d300b2071c263866f08da1da422e81b913cf279c27584e909a6133458749e789d613a44f984c914051da623684c709d6071c4f3876908ba06e24f3c46d09d613a419284cd15e11da619289e68cdf034c02c8451094f2db41218c1a81a70164228810908ae129c06946498996269a253cc210d6613ac276855f0bbe13bc60b8c0d185217641fc846d1645034e02c8457183e30846058451182a127c084833301a6308460583250ed1034e27484ed07f20efc58340598abe0164387845502122ce4199838b01a6042221cc46d0bd603d489243398ed610ea0e0c46d217d04361728bba81a71ac42af86650a522f4c0698c2317c2010c10e84391e99034e35984ed0abe177c069865320d5034e359855f0bbe13ac5ef8be708da17645794059967214a40848bd30666157c02083210eb61bb438d84a7185e0e2c02c917901a603bc59e810d0da608745ef40d38a52010419087530d8a042c08483331f22034c0f190c481a745e40e586b116bd016608483330abe30bc1c584a706722ce45e9852900820c843ab87750eb61bb43a880d31f22034c045806102120a2c02c40d381d6264c5a44059967e1dac3ae830b007213ac2748ef7179a11b47b8833b06822bc421d864901a6016433781c09def264c00a808c985f129c59c852902122f4c6178b43179d30be2538b3902122f4c2949179182a03bc7c8829117c12d7e0bc9088969303bc0768bcc968703b46174b3d82320444075899305222f7a352c4a90d4a1b324c9c4eb09d21de62f88448894f2ce40848bd30a52010419087530d8a129c3bc80390ada15c41688be08ef3129c2ec8c22894f123459c810917a614a402083210ea61b143a8875d00720cec24c84190ad90e76263846086732ce40848bd30a520104190875b0e36042c19c839d098e) (ReplayFast.packedGroup 6 0x17bc2f884c0a5d3153c86e52e78c6e3b821d7c43f23b241cc24086a90c7e070c7688521075e1312908c3a924214b962e19202a5c7120423f81c90d5e103a243c40908161abc0e48486a043102420586ab20412a5e0cb8a969657089459552e18cf619fc29052df8b861c8a96ec54d0c76148296dc24d231d4b6614a90e8a5af06dc85152d581463c92969c063070a023a968c049070a4a42888c21d22214b3e05180c4a59b3f2c18d52cb848a0982964c06120014b1e051802ca58b028401652c3813a028c39152c1843a1e3a95fc0fd0059417e31b8f6295bf17ac13743a18b2a0e8248dc91b20be106c56f50ffa41a43fc39152bd8c1a185c59e52bb8c721ad2003c1d700e6001a89cc0ad22714ade03692b6a57315fc2bc85209d6b3ad410652b78ab60d4a95ac07900ee231a242c63f090941461769050a567143c283858ca09317dc13e4b2b830241247f4433595fa0cd459545f58bf217d435a52b18aa2082a957c5ef0bda1ad2956c1d3016a068a8fcc67b23f14aae2c285de8497035c1254be197c2073a954c6350c661482953c6370cbd4a9631b83431dc2072420752a38b0a199223cc13f092611e2339c57d0b0619ca950c3431fc94a7e6fe828d1ca5020e31b84848103020c0008080a53b155c35a529b83ba09723bccf7904b90d46234877908c1019e0338350a5334a4c2045297811a0174031840ea52b0d3c949c35500ce1c8a948c063011946ce0e980b523654a3e35585dea19715ec2c08672823315fc2bc867280b301640014113823200140894e3b8a9e0e1c2c54e2b9c5638cc1ad8e3a806700cc86551fd8c7647f213bc63d04ed471e16491c6a3b318ec8ec43df806a0f7a8efc63d23bd46de32191b6a31f156c8c744df8cfe137a1c7c48b071d0eae81b83aaa35315548d4524f825e11a290ed21d249d4a3672782131b314a2657c84cd13d5345610e820f1b5d339e1ed83c119cd2c769448b1c99ef34541e98cf6a5174a2c1e983db19c54a2e71a83d519e113de35e84f69c5b0f0471652898932268a6d0c2131b414a1e6cd82131ca922ce00a801d011d204694388b310214a1e24c848b10154a160228fd0a507152c29d858a9fa30f9c7e84cf787820f6c67b4cc5848608fc6624c41988234a268acd1507860f547364d159a020ef468a5281868640ea93fc06124d9445629b8043222907fe02d81fe9f7714cc0208fbb0c15412e939836f06fa31ba6f7cc651bdd37a62028de8a06b04f40b7904b206947368e689650916257a8e6c499239949f611f8dcca4f749ec10d820f18b149ee63b82111b3d49e6678823d1b9d49de645821318a530de1218c369bd337a411e8d20a4eb0f6c1e08d10a4e731c41bf8e4ea4e3482c4cb510b8c96442a87cc09b21f149be10d82111b4136763fc848d107d315e2958eb098a33674628821d041e315a628cc5118e9367610d821f04223672936c5551e5d49ae2aa82551e5d31461098c50a4d3084c7fc52678bc63c82932cd9f047e35f2931c5e30c111d963b2839ea4c331c41088d98a49f29442458a4aa43b125490e4ae5a49e2b926f7ca5109322562632c495092e259261bc23f186d310611e8dee90eb31946204405847e21d2065c4050195497e0208f20a4bb14c40f5525b8a5e3d0292cc23f18b5495e11f8dc2a4ab33c41e18e44a4a7090c72c4e2b86e20d94715510985924422562c183099a2bc2446c3f911191e560c181811589176e3ca85daa4a3186c331524f8932263a926c31306220e32925c10708c942563368181212912a63358183099e12a284ad0950d2548ce9198b2c8e631cc414c5249838607240578ecc8e970c0c31782c304ca1a9c39c874b037b3ecc0de82e0a48f136434f5245921a1054484524380b607f23eac6b709321f52920c493021605ba91fc6ed0f41246e82f841f123548f620a8936977f135c5df51eb8d5e47ac59e50ed82be43b291dc0fd08bd3d863558f60a2330d7c88c523980763292905c4292415405626a9014912f225c24b8810a37707648dd51a7a34e126424589b2a46f154c1ab52358be609fa919c42308322c2a918c443090548be917837f06ca3212917cc8b06ce3a3254ecaa309962a72916c4e708961312915d03b20f148a635f91aaa44b154c1a751db827e04f45644899a3ca476a447c899092a122c4474899916a122444c4b0f8c462c3a844c09f013a073a479d089244a23ca913c04d0181489620988f0a4471054479522182060b9c13d521f8b3a08da90ec48914d9486e05481cea4334864599848915fd486624a848b15e5485e1498eaaa42b118423485f10c51185618b831108bd09e613c8614a1cb0044872521386f230f2908c4d70979480633584cf03064802907c4d109962a9a32cc6030d7a196277ec4cd03063bf245ec317213a22f2799c4d51e66424a906c59d0469482e20c8990a413122c4c1517d827a18bc8be5207a25a0e2a902c1ef212d480e2a5858aa4030684123c2471eed442609e862f221147fe15c82b702ae3cba8fec441090547ce35b81d523e547ee1928468a3f311141d184bca3ef012c09b51f583ba078415b51ab83a213dc3c387850dea1bfc8d5816ea3e7135430186598cb213da8f8d0b10cda1f1434851ef8a9616228f6d099030241228f5c34323b12cf62e58b3ca3d3394471783e119d5185635586af0882)))) (q (q (q (ReplayFast.packedGroup 6 0x41d629b91b49d1b375c11f8e788e5b18e415b471f854e03d4396871f248539a609784649b5f0d6c1b88e8c90d714dc85e40d181a236bc435930d109d321683a8c851cd20f3c67d4f33862a0c5c2738a9706013bf635d8efc9b5f033c3f04c85878e3212688c1651ac1321e35d8f32990b0f84688483986220c4c7c18838913b0c4418a83ee911b08446d74839a49a20e444e8c71111a0874645488d862a321c1898c85249a142c289858b2636223244ed24d113a20e418983151c7e38e49308fab261a223244ec21b1071215634e84608b6f116c1f945b58b6e16d442a930d113944c6898807ea63f1aa433152438a8e490a98ec58507154c6e1898315261522b627083ea8fe7066c21ac311062a10d23f5c25f0fd64c3445647eb84be1fcc98684190fd54c5e28e850b06220c5c230931708bd4c66015831100320c5c230845f0c4204da456c41b085e22b289fc315062e44fa98bc1330c514c5618983172627054424053118c6e4792987c6190c291d2e18883130e960e2a986c5cf06260c540708410a617170c2045309831e40da76bc0e11dad49ae25587d302063b920abc63905720adc0e5815724d61ad283bc18103aa1af4245880d0f0e1e0c3c287b90e861bfc78781a105120a3c83b41af802a004c0d78198a60f254c24b8a18a60b125424c896c8aaf155c32190dc9fab060426980b91fa94c0e2ab863721b90eae26b83aaa0ff126409e82c920fd1a8684486a0a60335cc1468d50a5ff18e484d52fda47e258a97dc61f0a7d1bee20686fa94c7106c53152c5820e3bfa95fc44308c14a6e14890fea46318dc91846178d5e1992306c60d0c2e148293ac425122545368a68ea8a47f29dc1678a22a437256c24c8a5ca33f155c31b8356a30f077c0318313008a4b128b6c1b123ed32d61ed8cb4a2770d5c28783b8a26b12b4273510589ce12b423251018932258a481ca85120543fe29b9100a1df106c4d64171892604fc0b88478a19f170c91b50bb8c6e1992845c637090542167d6838c9ff74bd49534fc7829e468a5c8cfc702250af632182bc886f0de45c88436974f39745d38cf29f6705ac882421580a60852793c45b1a951bee37d8fac842b08548704e9d8afe4aa274cc0ad0b4608da693c75d2269342631c8a8e8d2b180c34a4d018466036c87f4c2b8a2214242c64c299a120d6c67d4c1f89d63fea60bc5f705053036234908508c930062f180ef219d064e0c98447097d2fce1298f2e97c70b9c1414bd1808e4afa5dec24d22761df24d8d1871361081610382050a1e43ba5d3c2411ba12e3e11980a524352dce31c866496772cec69683d31a052d5e5ab81a505a2286a5abc2cb059e2972403c807100a00b256fc3d907ae340207ac0f515bd2cee1ea83db1d09280e357927f057514961e985248f770f6c1e98cfa8f030f0c74e477ba4ea34841e18e988ed316ac2d78b3a8ecb143c28385888e97144c28585888e67145428685888e5f077c94d46fb9dfe3b2a372d03b231e46da347c2750569195e29d854f070616322eaccc51bb608f468045418a8a15c2292c3d507a2349a237c4eb09da0e0c977443d9626117a154c3f906c611b4573411f94060aa42a08b57087a14942ea846f07d6047c10d8be28a4b0144029805920022e9a08fc46f17e617546068c29078e149488a82850a6e15045ab87810eb61b6421e8043055201fc0af914922522e3c145811f17a117564d5843c8a831da45b98c29008a11bc11f8bbd135602848cf452588de2fcc276837106b60dcc0018c01226e2d5a237c46f183e0df41b1877a88df0aa427584ed185214c4121823f16e62ef4050846f16ae14946008fad174e014c22e8b8f218a2f8a292c2a91852090c5b9823f177a02842378c21181a0fe4292845d171d14965ab8451182e307c08581cb09d613b40b3846d02ee26a2237cc21181a114460b84eb09da46347928c01183e0fe4236832515cd0aa6154843d8a4a2ef2186c3bd0eca41ba154ca031856195c14b82a913563034186843d0a6a028434785d517a21b9439586fb04e2150439782dd08de2e9a372c0a1052e00fc29a86e50e2607ac3a587330efa2e9a3a5c535052e00fc38981eb0dca0284154850f0e662e9c126897916ae1eec60f4733807e0aa41088b571e4e415a2eac0a1052e00fc4d58c0d061a10f429a917905ca305c11c82330b26143c1268ba70e5e1c3437287131e0207ac0cd82110ba91cbe27584ed0072151c0018c0107060d3a347c65702162fcc3478bd122f2119a347c65718560a5c01f82a91356303429a8c29078e0c8c3a8875b0e561bb438d8edd012e07ac1628be28caf30ac5c7843d0a6a30a41218b73014206c482b8b5717c600d4149821b24ba307c38b864f2175175682b8b568a4b08fc61442a981de03b4154443d8bca178c154cbd122f2305a14cc6bb211506f62f1843c8283258c4e8810f1445044616182650cda1adc30181bd0f8a1a3c0888747047e0b7a088c6030cda1adc13282c3037a1f1434786910c5e1edc32b85250e5e0a648b6803f0e6a0aa48e38fb3042615140a0874b0baa135424a8111247e15c20dec7330e8606f2398c7310e8d4be68c780e1256d4bde31b847ea5eb18743078520a5e7173435a4fd583aa3f52978c29d1e214bbe2a7834ea58f011496352ed887e12fa815d02b0d214bae1a192e28be3) (ReplayFast.packedGroup 6 0x9e0028311062e117c1e3848d004e4c6430c9309102a11d426586bb0cd618043f587fd05ea1a441718800878f001418b831108be180428e850b0a32144c4058499116a4c6430c9309116e22c426586bb0cd61fac42d82f50d222214171c7c5044a0b8a013c48b091a204a002c3c7000a009c00c80c0878f06dc002423b8fda106c45440d1838605e2002c23b01a20012106c311062e0832010c37b1cc5001644e823b000a098c0158021004e0064245848d09122294403888b1f5221ec31883c70c32199c2c288a3085e1f9a1e3c31106260f1c98e88a2878f229c35d82631f5221ec18284c70b6a0f1c45084e70cd604a43888f8f0f8a18042d4868c878f131c1888315062e2a5c441826523e221a43008e6881a30c44189831707920f1c06883cf082233e21e4c313062e10d43f083c91a3611b4685441188da33d2068c31106260c5418b80d0878f0f841e38410886b0c4418983171ce611b4732441186260c5418b8d0508da343a11dc23b26224c542088435005600840138019098a1a9440344c5898a126427187f6898b138c41544358626479418a83170902070c35484c5033610d498a802b0042009c00c87f309c2201a3f9d31109c21a9624c88a4882308ec18991e50d5e0c5418b84810392104498a93110d4a126420988ae8d4b104c404423b800a1474285823b0d4a1fcc41481b51f1e0be431447f38fe6135c44f84250fd91a96002823b116e131c28e850b0a320c4428983150ffe202c0ec880f0d4a21bc7c78601108220a42718cf7113d21060ec86bb098e0c5418b810f215a22c454b84d7110a227c0c0866d212a0f6c815480f8fd6216c188831705e60be43108885105211940858b2a8fff08ec18883170ffe083443747ff84c63ea443e8315062e09944428a9705ea10d211dc0270a321a743f582fb05ee21bc11d828d050e2e9a3f0c313062a0c5c74a846d1d0d08363108e6881a3399c2368e5e800b0c4418b8005050a034498893150d4a083434e8464841b14742858311062e18a423241a18c72198a068c005050a147428580d10c8e06847c7869d0c510686002845b01a2008428987eb0fc2083428e8285005609fc1888313062a0c5c0d0864f1b0e37d46698df91bee37ec02d854706ba21ac236916283431474142802b04fe380c0d082c310f91f861428019036a00ac09b845b0a3a1ffc140876f0fc20b9445b8603174e0b3442047ff8fd63eac7cf4475891a203a068c005050a14740158315062e11d4068827f05022a5c3f088b525fe10d23f0c51d050a00ac14082e506261ffc22d87e1109e08f467282911941213e6e282911a791f8623687e1062e0a44651823d1a7d1ffe28e828500560a0417283170ffe213c2368d1d047a378a427c3131a1a08f46ef47ff86261ffc1498ce5047a37123ffc46d05261f8618b8ce9047a371a068c00506260c5c06887e108b6068414987fe83430c4c18b8e1b08da3852068c00508ea213c22d80d103420a4c66941a190520c4418a80b9034103460688ce0909f3e3c34e88b70c0220a414284c703aa1aec42784d7116219ac0c180d12055213e34e8f3288eb11d40028285098e147428585190a2606d426d84e51f1e180442787e1116e202c45886bb200e19ac43e86910f8a1d0c82082f51109213e28e802b05ea0a023f0c313062e1f8414887ff9bee11b46fd4475800a0a1428e850b02be1a947c786010d3a18a424684748fc30c4c18b8d4f08da3532352c02b0032493223ac005050a131c28e802b062a0c5c23a827f05024bfc54b88b711620bd4414810f03a2123e35d90ac88eb001418884751bea38341488f2688eb001423a8829036a138c44f83d519a60a4464d447582be0a1401580190336043c09b8d4905962102068c24301a106861f7889e81a33804714829108b63552002c4c70ffe38640da80d103420a6c002833999c2023e1218e28800b1ffc70c81b5098e03440d0808f0a32144c097850b0a3a202c24c829b0622335424b853319b2178c3038f210f56001419c408f9c321ffc0da84c701a20684097829b02164c440478475105612643fb4475a6220c4c18b9081091e4364010851305e60bec3f5820d08ea193c6c7820f21fd123e98883111bea383432782f305f611d640988c1110e07448f6408f86c60d64189812f00420c4400c8e0506ee023c63341a18056006409b931510dd034628e802b062a0c5c247829b10420a0454b8871109e060c08587e103a603440d086fd08ea1b3423886a4909f0c1c3f5884e8d4b0c4c18b80b51a0d11d63bb846d08ea1a92247c48f1c0e0c4c66c846d1bee3854021864f24cd123e7038313062a0c5c247835d1c1e384466b8e150a6e178c7dc90bc9c0f0c4418983171c0e11b47024e199f1e1ffe28e802b0a161a7422d912b0c52386413f828105ca4c84988886f08da0c4c9918ce5194205a480387fea6470c4c11e82431bb94c8618b9321199608fc68d5321862e08f41218de0a2570a7470cc3111c32335666a82431c15386666c8e1922564c3664d82431aa944ae077835d0a6e3e440b490d999a6090c7004e1986220c4c18a8e0f1c0a353466b8df7008614dc86c8f531401336618b8cd9048638621e2c1c70d6902660218537078a44ac04c524d836a04da41cc7eb004e146411b883906220c546f48f252342415a8dac7d102f1)) (q (ReplayFast.packedGroup 6 0x201e0028ecc90030014768402d800a00b2290c0050a411ffe0f187fd95da06923fdc5f9095e11223fbc0051de2168497a47e3852a1e447798f548fbf18dc349c6210cc5079e34987fb005200940ef801705e60be435380c103ce07bc3f188791046089405a820f1985079e01280170d260be406081dd03be079c380c23f048632ba349c7fb005209140f0802503ba077c00b8f9f04c21ff40f787010d260bd406081e30fbe207c05a8caf047e32f2380c02903de007c0ee81df002e0b7411281e30e0235f43fb82c7011a16140d247fd83c62192380c02903ba077c0f781e30e02360c10e8d7c8ff7007c00b80890fef07740ef927b047e1fdc108821b24c91fde0ee81df18b6083c62741e783be079c0ee81df0feb361411e8cbc8fe7161485d47ef9966084c67747cf83aa1f3a3f6c1d5190d1fae33b92468fd314ac888441f883e246a3f3c10317c51f8629592c08d1f054c34747dd89ae47e23ecc0a120a103760028245005203723eacbbf08d11f3e35d90148e97133c8564747858645f239cc6bb1f9d1cd60e887d48e5f08fc63047018052089443346f38706102215ec1e103ba04f409f8831057a20fa366d2cb00511a9e0f081dd1f3d1a9611288328d27078c433451b9a2a4a321fdc7f91f3e20c21e7c1e103ba0af428f850d0a3614547cf872d102109ae0a880828457186433340298052097c135802903ca10bc115426d864a0e2a135c02903ca1fc420d88aa845710643f442299b3e084c72c41f19966084461c41e7841e49e20f2c0e10b9e1cba0cbc4c71fb505b6271813323f5051e2c28ee8805320b40f287fb0052214409e8197028e214c0ee82c503ce078c42682fb05f2218c40d862107f649bc08584d502d9079e01481e710a100a60f287fb03c2077415e8859027e051c429802903be005c39682b710be18ac24981f110c60bf417d881b026e21340c0810f059e3dbc11e8d3883e307943fd885f092604fc35b81e50ff6065c3ee882d03ae01cc16891b883cb07840ee81e51f3e21420f2c197028e214c01281dd002e07c41e7884d05f60be4431881b045242643ee80c1016a20b40f282a70c4232fa114c14710a60f3c42682f91036060417d88630e921c143ee80b5212507c641681e790be0b1c0f2c14710a61f640f0802503ba077c00b87dd03c6213417c881b018202d46598cc319a608ac114826d04d6079c0f281f0832f1a4c0cb82f91035065e0cb886305f61a4e42683cf83c620b20cbc19b03c2007c01281dd002e065c1e787fb0e5a214441687dd0182022416280b500e630e21fdc1e103ba1cb41518851109a0b04132810f1a910f3e3438601028e066c18081e10345065e30081e110be180c42681970ff6068e09782a2832f135441681d110be1adc0a3885303c2077416881a3032e214415e8859054604fc9204197828e214c42f86b703a2068c0cb907e834719b40c086f10de61d0c37f87931fd2068c120869282db07440b68fa4832f01cc3ee414785e6213417b886305ea206c0cb885d07f61804301885f028e0f3a1fdc2f710c61aec17a881b03aa065c42e866b099e060c81580b50fb9051e39c870703c20774396866310a218ac31b82f310b22134562814720990f3e0cb885d0cd61aec26687cf0efe1a447638601079e217c7bb82f310990f3e1cb81e103ba077c98f872d0cc60bc4428862b0d5e071418286a70e460fec42b4197832e0f3a346c3a3205919ce2e4825c8cb318dc318d03902a23cc40bc80472521185624c86588b6b23ec24588f48aaf11742298ea48a3b001430c86a90ce6197a28cc9770b5225ea289c1b301462892285c9ff0aae2a3a239c5450a5611ca262c04101de459c190448f8092023223acf8308230dbc2084435800a19f434092b888230df41b18c7a879f07840ef868305e10f2678c8e50862f01cc18ad25918ed0c4e31c82ba833f1b3437e819e8623033c48a92ac85c700dc89842e1a242345c73783cf1a050aae0f181a484771394230420d899a41da015c6bd1019009e61b887480330b2c16881a4800b20e4015831100320c5c0028027262a117c230820d054204da106c005004e4c4417e9316804f08ec1718027000a14742858311062e122c106882b08be1184085812f034a18a489f88bb158a1c0439a87eb10c2147401588471f560aac43f814f0ede0ad2155c2bf240908361718027000a14740158311062a0c5c155820d103220843f5881d1f563424412827f057e07bc6cd8d871b2a365c04c8d90855708ec244800506220c5c15582e108be1184300810b078e226c1558005062e0c4422f860108c2042c1e382e106260f2498e88be879310bc3fa43c7899a075424742e1800a4c3a155c2e3000a0f1c17082ab0d76186445e8300878f001430a42ab85c2186415542e1841a009a155c23b004e00141888315062e11841e48a97206e12f41e3829f02fe19a426a8fa910ee22244408265028e18c442582e1057e0aac3a343c984761224448831106260e2c2c288b9085e1fba1e3c10b0c020c5418b8a97206e12f414f817f0cd23ea457886fd0e0a1d0c3e6869110ee222481f888084770b8c013800506220c5418b882908be1184300810b025e21bc0ea823b0c3222dc26a86bb215a22c454b8885053e47b47d4826510f908ee447874b263608ea171c027000a0c4418b812908c1) (ReplayFast.packedGroup 6 0xa441438b8516fe456c23083e506c613ca02dc8e711562ffc5d289cf18462e2c148803f041e016c18584eb09d214c492e87130e323b547ad9243054e2f3c8ad8c1501de2bd408a86c10336067443f809520ae2dba4e7c10b11ce2e944558bff0d62072c15d83030776083c4e78c25052614d4444833517e1249e22a845d1d8a249a349c6b10d25279e0e681cb038e2f844e7c45d1d8a246a4d0cec511d31ac40e582bb06060eec4938beb11d22f22493c4eb06ba2e745e38bef054e0a1c2368a8a92370c0c1dd8bf1179e23a629b8287111121fe0e681cb038e21fa473c55103da23a448d836711cd246e26381cb09d61ac427480611f020ae4046915b0092011c23048e9917a3e8c35886630c42426c0e681cb038e13a40698a9d11d213bc5f0891585222e2a474c303038e2af445e8fa311d204a455948bd8a7222f2474c1ed11ce0d9c18184c70d62198c84d845d01a606c41fa436786c60d9c5aa48e789de2dd2460d15b17f922fe12f8978917b131c284853b087922ee2a8858a917300e489e48b789d613a4276801b003a22d68c283b89163143c4bc48af86c62faa455c4eb09da4bba440c37f06ca2202202c405184522a604a802c910322045aa438197a613ac2768bf117d60e048aa8b4e914f27b457d48a58996273a451c041172122861458888913f306c44e8c04822f010408b8f530639227623686ca8fff1ffc8e6489b898e10f42f08303077630943f88bf081a7034c26684cb13dd20ce12e826089e720cc1fc84f2906713a42768ae909de20ca19ac33509de308a19ac6ad098e1a7c19a84ef18490cd6181832509d213b434584ef1716114c44d8335077f20cc61083be91370c0c19284eb09da2c9c20a8af691270c0c263846f07d5224627584e91796456c604488f8932181a445c4eb09d22f548ad8c1a911347145559074910f131c231488586ca2f92441c8e90996239a440cb9317fd21fe5f08b5502ca2e2a437d0750a6e2aac8e2486b83da300a418cbcb07f22f2240bc03f24d11fc62998fb923891c2e5e6846d179113d610d807e877f0efc5a0824315b10efe5bb8b6d047e127c5b54303877e131c35684e90fe220c443589e710fe220440b830313ea043c34f81d90c02186458c84f5059e43aa181c3bf1062220440b84cd10dd035e18180d70e163f62440c83110d6131c8b5487fa2ea251a43ec4551067302c24f8c14906320c41df84e905fa21e2418c2f905fa078c41847f18fe220ca43dc045224e02323f8c4c7038e04a47f387f1098e1acc0e584eb09d205dc89483511f7e177a43cca5f0996296243bc01b011920ce41983bf098e21ac3569169102e21be0f189c8906713a41df84cd033620cc26386ad22d2205c0f18a588fe321bc3f84875898e45da438cbf1179e305404c8c0a90df0efc27484ed10de106458384cb05fa2c32437c3bf09d20bf458f46498c922682435c3bf09d21fe641989fb099627d23f8c3bf09d21fe43f84833899a135458d4831877e13a49078aac902f0efc27491948ff310644fb84cd162d1fc61df84e909da2c1c26689f0887b10f423447db80a6015408447cb8022449a3a2c5e30bca2fbc388d179178d0efe38883d7077e3042388c4e909da3ce41eb83d916ed1b3627086191f251b2630886628baf1aec7b287cb0f8a1ee438885d70ca91a9e696823d1be5187e02290168c23187c30885208d4b1a944d7848b13511a9624686c88c77036c06f88188a3f03ec8b645158c76055424043fb87ce454a00bc1e7002d0af621f8354802f147c42482bd07f620bc28a83fb105e1a9c41887db0052078401281dd03be005c0cd80b501820bcc4198225198232bc1538cc28a3f0fec17d882e857b1fe41fd882f057a145617c8816857b1f6c0eb82bd0052033c1fd882f060e0bcc3a2883287f71a940f381e103ba0fec16782c1108a1cb441843fb8d9a1a940f3851507f60b0c422851f0ccd1a9643581e70a2a00a417a86a50fe121ae01280170182079c28a81e10fb6205c05a886999e60a34669483d852e352241dc6370cc50fee0f081dd07f51fc60f081df1b760a346e847e59fce04a406845158d9a145441e81e71dd2147e2c288688a2b079c142851f0a1a18a434e85150fb6109441d4515804a005c28a87e5064a303c1fa47e58fca224c21587f08a2b20f42e185df0a2a0c9443583f48fcb10bc21487e490d31f6c2158834907b20f420d886890d7009400b8c0e907b079c41e486983ce1f6a433c80702ed2196035892690c7160c2be852090c3133c8d9485f901e06e242ec1890371216e0f68f7f0aa20162398c7312081216606f802c90af132c5264853a31e103495b463b88fe40ec31d827e8f63000400581148a2b1454286858c8aef32341b98e788aeb15fc21a884103310ed684e83b5152d1086299860724be1ec42108f0289f315dc27c85748c1b154c94e4005800a1832428c0051d39213e0028ffa909b00145e8484b800a4bd2423c005258d210600292e0875f00141d7483f800a4b720c4c00503110466002811890730014954482d800a2a82415c005257920a600290ca904b001495c4823800a3f82410c0052491207e00291ea903b001459e481b800a42a2092c005024920660029058902b001478a4813800a3dca408c0051dd9203e002901a901b00147d0480b800a3d22404c0051d9d))) (q (q (ReplayFast.packedGroup 6 0x228204bc05b060607340e584eb038e1ac404b809902160e74192866502f213ce83c8be0873b025c02d800309e6016410980991dea2f1408584e909d6456c1ce4099812e1ac40e5805b09e601640f682bb000614ac01c830307761c3c018845d08aa3b145b28bd917be2f1418491c5013217ac3a885e717b9025e35881cb00b613cc02c81ed0576000c109803906060eec04b870f033a1174762891b0ca6147c0d28287178e010c5ac451f89e613a4312812f22f5025e35881cb00b613cc02c81ed0576000c109852b0f1e0a44863871901d63d6c4c98b490be6025a279c05b000614ac18183bb098e0a3c27a821d09e6042c1488ef508ce222438844f389ea0a3c02d84c709d613a4387851f05260a1c2798bd68a3f016c00184f5043a0a3c35886610a560c0c1dd84e911122fe432681a5025e04cc4a684cd137513d6147805b000614ac18183bb17b22fa48e287570f2213d45e2828d0bca181430344f5898e464a279d15b08bd0cd614d851e851f0c0c192805b0d6613b42ef8f9c83830a3c7db419d80b61ac4332410d8e5603d204bc09701d62d2414e827e80b70c0c1dd81cb09d61ac4276805b06b20c9419a810d033a07047d69137032e0aec02884f309ea11543688721008641bc3a8872b0ec22d4c5a5870b1d851d8610d90e113cd1c865f8839b169e083c0b5803500fd1b4636886d90e561d6c837839b178e2fbc385c2a7050e03d2349c133204d13d60e08197098e0c0c02d832508be22dc44944f3898e13ac27484f28383067408683350606016c19283590776131c0e584eb0d6213a45ff8beb0382014427a915b08be3b1415d804320de01843ad8b510db2438a27ac10d0606016c1928beb066a0d641dd81cb0d620ae427a41c1821a0cd40e08693050e2f22349c1c1050a0434181805b064a2fac349819d06b222f41dd84c7039613ac35884e903c2456c22f8ec5053e17cc15d82dd20de15443a885210e4e0b942c98bb50e1605ec28f823d16d11c2e2a880471e5e00b4122809504590706086830300b60c945f58693033a0cd41ac88bd0776131c0e584eb0d6213a40e08bc903c2456c22f8ec5053e17cc15d82dd20de44542a88751043614843938f2f16a240042c98245008e2ed4454822c83830434181805b064a2fac19a83590776072c358826305720702349c19d021a0cd4181805b064a0d641dd81cb0d62007407d819705722fac27acbc9050e070688a820f04362e7c7e68b50833b043419a830300b60c941ac83bb098e13ac274835108c203ac00e9179032e2fac5c28bc905121b045ff419789d613b40ce410d866a0c0c02d8325098e072c27586b109d204348bc82b9032e05e41a8801d038213d45c18bc702d20a2434982a725622e7227ac1c109d60c0c02d8325098e13a40cb835101d604348bc833506b20eec27a8b7f05221b0227ac335050e13d2349c4eb12d61a4c90489868d8305a4020912f0e9d13d60e084eb0606016c19284c709d2065c1a880eb03961ac4086917905720cd41ac83bb0a6e4454107821b08722dec7e68b46887305a47c841c189d60c0c02d8325098e13a40cb8351003a03ac00a81cb02f204348bc833506b20eec5f88bcf17160a24020831d0eb61bb408a808910fd065e0cb830300b60c948df4197821a2c4c28b8c270606065c02d410d8606016c1928359077607045f8906f0ea23b6c08689ab177608fc611410d898e117c2308303077621c4605887d053e436c08641c1917a016c2638303064a118422f83350d8210e40ee855103961ac40e082b90be6148407d8333071a07741818325098e0184023802d075a0faa0e0c05b098e0c0c192846108be0cd4360843906b23b147e68303077607045f78bcd16a60a1c10d9114838313d45e38b4f038205ac02a821b006a44343b844f586060eec021906f0ea21d6c3b586d903822d2c0b5805509e910e6181832506b20eec0e586b105762e8c5ce8ec520de10e45cc46c1898e0c0c192845f08c20ccc1ac83bb03961ac40f682bb1d8a1d8436586c1113a1c2c5f782a7041e490c3908759063614bc60d46c1898e0c0c192846108be1ac40e581ed05763b141ac83bb17e22f3c153887506361d4476a86c090eb0c0c192887517e11d86263845f08c20c0c1dd875d0ea21d845f8831b10eb14bc61147618eba1d443b0879b0d62072c0f682bb1d8a0ccc18183bb10ea1c2c5e38bcd06360c7427d8ed290eb1d8c36782a70d83083c92144f3a2b63b1422f433580b60c0c19291bf135606e65d8823f17cd06762a7835680b7016c069c1c7039a072c2778be080b71ac40e588e70576016c0ce84f301a606e43318621124d06e602d84f301a6067408586b10396239c15d84c709d641e4097892718560cd421e40d39156239c02d819d03721ac40e58303098e13ac069909b20f204b4094817b10ea117404683f50036409a069c4e901a604a44ca84cb133513ce0ce805b0d62072c47382bb115613a45cf820f0d82198c31084f31d8a2f24143909b15391b06275921c89e71ac40e582bb0cc6188422a845d134106e635881cb057613ac0af90790cc6426c310845508ba3b140dc892711d2083c5cf41b989d613a454e82c1091a2b220cec05b039605e40ce816902d602445a3419d80b622ac26381c70d6213ac0e5817920f2426c274894903720c0c331862112ea) (ReplayFast.packedGroup 6 0x178c147405586b2002c0e584eb0d6205ec5aa907906061992005c21500aa1ac403d808b0cc6072c0bd821b006613ac0b5837d20f243fc005832517f10156358807b0116198c0e5817b043600cc02d811f09d613b410a816b06fa43ec87f800b17f211641ce84131351002e03d821b006643fc02d811f0a6a42841a0800b0fb601548638003073611bc22c8b84842b022c03d821b006a00cc02d811f184a0d9c29a90ff03d62fc438c84591eb60c6c5c587b12141022e045805b023e0d9c22b807b043600cc87f8bf10117016c08f844d00f6086c01a803306fa022c22b90ff00662fbc10a8b830daa3bcc5004215842a3ecc1cd438186f20e02082c05b023e13a42768104877f2dbc1218c2286cf0d641b3888100050d9e1ac88ab06ce2ffa181c359077d0a3e5a78043060505de300817704ee2d3c0218b4708ca10c414785e50382126418142778a6a00cc02d811f08b2112c5a38b53007e178c0778277087611b45a88ec308de000c01c864b10d63fe213bc0ef0bc600cc3b8876b0dda1eac447811482ef016c08f81cb09d61ac41ac8277169e11640bb90790cbe0efe455836316a109de18c835d04ed0e76019805b023e112c22b8c1d172a03bc236803502ce04543b686e70d8601fa1b5c5090b110cee01a8ff8839b0fa47de41c7891a2a6a0bac48b034901ee0e681cb09d6071c3588b4d0676042c0ba807b06b22f8483c836b0cca22ac5ed407b83960cec5a681cd038e01ec20e8be08703087c87f407b806a00cc1c08bd900f61b54779839d222e2f7a1cec05b0896047a03dc03500b6047c0e681cb038e01fc616805500f62f840738b6507d224bc225846d17bd0e06019805b023e14dc7e28bdf089a45e45f481c117890cee19d8b80868300d410886c68677072c0bd805b023e2d3401984eb09da116c22c833b17b20d6487f8211210a2e6a0e0c53303810cee0e681cb09d6071c358866309e50c6e0b5887e860700cc5a78f2116b50b768bc8bae851f13ac2748b4b22b62d4a13bc3590496000c4558b5106ee2faa116c035045a423a125c35906ea0e02116cf3d00fd06e602d8457023d067622d8b468133016c08f845717e101fe01a8053042201fa04bd17917ad00ce04b8be7012e00cc11f8bb08067025c0198be9052e2e0404c8bc5050a072c35882e5207a1ed415d85170f2d00ce04b8099178a0a140e586b10be600cc02c81ed057609f417281b88067025c04c8bc5050a016c08f853900661a7459b4033812e13a42758099178a456c5ef808b1702071c0e681cb17c205e4077828500b6047c35686b109da191c22b909b17b20104019913717b611b41ae908f0ea21d5c393875d0ed61dd444e843b1ee22e6c28084ff021e216c1a0833b12f20024122819d095622cc95189fd082610642718b10833b0b74172822d176100ce29b805b023e13a45a6841d06ee00cc262875703361dd42738f71077645bc6164099851602620cbc8d30916236204cc09701322e02069c0112065026602d811f08b6025c1468be8812f034c48a80990116016c08f8099089a067404b820f052213ac27681971f5a2e242368b84833b025c16581cb09d613b406981791352106c46940d38116026604b82cd057e072c27586b109d213b4069810b0cc602640ce8b2516622b5c50382bb158a07b437e872904962a1c12f893b085e2cca0cec0d3012e016c08f828f089e0a4c1078c1d08da1db204cc05b036a047a04bc19d01a609dc02d811f01320a4c5d6876d051e11645fc853700860d74190875b0db23ecc5ad80970f662f0a13bc28705262f5a0cec29109d613b435881cb033a0aec7d6805b023e113430084e904ee116c5c58b89170a11b45378a6114d20f1c4e6841309c6295a13bc05b0d3a047a0cec09900b2016c08f844d039613ac276808b02f2065c7d68fcd05222e2c5c48b85168e11b40b5895e832f0a445bd4099850a016c08f81cb0d6207b415d809901a6113414882870e1e2e2c5c48b7f0be609fc22b801d1706065c29b8043170a0d74887889c81a70a441498b9481331ac40e581ed0576022c143828505262f5c81e82e51786025e11f8c308117016c22d811e80b7072c27586b100b6025c04c819d011601640f682bb04ee034c16082cb059e2b5c24689e684ef0264045845d00b601640018303077609dc5ec852b0426222213bc6b10396016c045805903da0aec04c819d0006085c4f3865305420692045c19d012e057c18184c709d6022c27a827708be0c9483c828f8526309213bc05b0132022c27a8287050a042c018809702be45e407e916d16c5022e02d80030c0a0c0c1dd84c701160a3c5f48bd9087a17843f8408b8132067402d80030c0a0694099852b012e057c01c84c7039613ac1ce843d113614442f0827720f20d6418d914f01163ebc105431b80b6000c295830307761e7c3ce87590f220c6c8748bf8873b067402d809702be000c18184eb09d20c9483c8881114d026604b815f00b6000c18184c70e1e02640b4839d110e45e42348c2510fe47ec5e7832f052a03b42f292d90f561cac13782a71566022a1cec09700b61c3c04c81690d62072c02c81ed0576000c10b803906060eec274852b0f1e0a4438a88890d8a2fc4192845111020efc2b982c91595026602d870f00060c0c1dd84c7051e2f64294846108d245e402c8bc50426)) (q (ReplayFast.packedGroup 6 0x2dec9648b7c80732ddc02a80430a6e016c08f800d16ba113c5b68319006613a41e983230eae08fc3c88b6108b606d44d58b7907de0ffc931400d801a26ac08287a313ca2dda006c055001a0f4c1de8c10801b0154006828f008200cc18e875b0dda00e46058a0117b900e6019805500820034147831d0eb61bb4276800b007244dc0848a0117b601540068041051e0c743a8876b1db61d7423683f903a246f2084c05500820a3c18e87511db61d7401c84ed001644dc5ff83f90db643e45d292c91775025e23683f90679003608484ed001600e489b828f00aa0104019805b023e045c0f9852f1e9a1d4476d81b9012e11345fe8c0907f216541cf800d063610e45ef409783720154020828f03e63d343a88109022e304c60e81c1012d06e60f98109072e0414133810503e6016c08f844d037107ce084805b023e30c42268c1a838303b408484ed001600e489b8c0707f20a3c019875d0e563b6c36d81d1175a070413741d18a0213fc18641c1854a3f3208bc05500b6047c1e983bd06ce30c42268c08821301540e0810907a60ef41b3811711210706300827682130424445811780aa14cc147804106421d5c3c8875b0dda1d4439580330bca0704076871d04e2497c30484990f9d042602a8533051e010419087511db613b40058039226e13ac274824305ba04242cb811703a204148ae41d189d613a444890f910620fe4460411780aa14cc147804106421d5c3c887510e5600e42af8215061200cc2f281c101da3b7492f86090e1a1adc0f987ae8213090c02a8533051e010419087570f221d6c37687510e5600cc02d81090bca0704076871d04e218240e8902882130b7402a8533051e010419087570f221d4476d875d09da002c01c9137006604244d588910b2a045c30484ff06060fe4186c39f00120cfa08bc2dd04860154147803300b6047c186819b036e457c08b430d8d0e042402d811f09d2139c0058055063226ac21983ee85bb0154299828f00820c843ab87910eb61bb43a8876b0072157c10a800b00de00cc07785e31e02498c7e287e3237a497c0e886890f81042616e8bb8807308540018213021204141cb8059007230c4133cb7904820f3201cc00300b2042408289ab04ee00e432584048073015402080030736099c3a986c50a5200e414780330ada10842ec85e51115042602a804100060e6c13387530d8a14a401c828f021230442ec856d073a0164186439d8006084c10a430d89fa304a084c003042a0c341098108861b0e7402a804100060e6c13387530d8a1d443ae8039042a0a3c01985d90ace11cc084805907f230c419f842100121404186439d8d66177c02a804100060e6c133875b0dda1d443ae8039051e0c64005803309da1b6c1fc8ba9067e2c243d8865107dd0e6e02a83d3077a30441b3c05507aa0f4c0828b768637016c08f8c25089a3052181c0550c020a3c0198bff04ee2ff48bc8bc90bca070424c925e851f015400584eb09da0a3a10ac055001613ac2768215051f0d641ad836f22aa2ffa10ac21500a909de02a810b06324042125c0550066084c87f41cb86320e2a0cec93500f72c2c20d892c80ab01ec02d811f033a0fa41df807b00b6047c00581cb09d6092c1c4845900aa05e483c405580aa1ac4331424b8496067403d80550d661ac427680030bbe197c325832520d5092e125807b00b6047c0ce83e30016463402a86b309d613b46038c3118260d8c23683f915ce0e2400185df0bb22c8a125c07b00b6047c225807b00b6047c0ce83e9094d06e61218b6c833b067403d800b1f7e0154358865f0d66177c00184ed03721764618864b246506e60ce807b00163efc02a86b10cbe1acc2ef8003231a13b4596864b180e30c41fe8c13231224e42368c1c833b01ec0058fbf00061acc2ef918d09da2ffc61185d907fa302c4d58c21177609045b7417785e608d203dc07b17e102ee0db905680f701ec27684eb00160d648aa88ae81331444284858a8117122c54d407b80aa1ac4331800b0066072c276807b226e2fac04580990176122c85a81a4817701545fc84eb09da2c943278bd881330fe45f689ab020a0262045c05b023e13ac045841307f243ec5f683e702ed02665b38bb304822fda045c4eb09da1a9203dc00300aa2fe4293864b0e8a00cc30387ad0d8a22e42e984ed20c9015603d809903722f6402d811f09d6022c22d8b8302d201540018059042e473202ac1b900aa2d9c0828bed00b6047c2268bef001613ac276913701762faa045c621037201545b3810517da016c08f844d17de002c01984eb0d6213b459481a50cca44dc5f5846d07f22aba02ac05b023e11340dc8bef001600cc27584ed08b602645c1807b01160154310913717d62f64236816912e5022e04c805b023e11340dc8bef09da002c045913717d611b4275807b08b62e0c0588bd902d226a41fc8bed02ef2fdc4d58cc4811713ac04c807b20f20d640dc805b023e116c5c180330006016401c8bd90ca6205a03dc05b023e116c0e5817880ab06e45f88003049600e402c80330c8e205a005c05b023e002c02a8277169d01560058b5500f6016c08f831900aa2d6c327808b089e05da02ac043001601ec5aa80550066016c08f844d16a6423c3ad86ed1402067213bc45700162d5402a827716b5085601990fe8117002c5ad805516a6) (ReplayFast.packedGroup 6 0x3fc34446838d064642460c09301420bd411948bd808a459420048b98a8a150c6c948b7911209da459c30d019122be47682c11189057600d815c873706ac186839b00220312455c2ed046922a61d38722914f076430a48a19476294c3d889c6913f04f486b489b9a3e19346914893816a276a448c00306a9223e00891650989222e34d805891131aa417482b88f9f1f3c6ae4887991a39e41bc8ea89103448c8fb487f8212082a43ec05b038114563e1851490eb19f42904871983e18fc290486b8f46312c0b48c8c90cb41f48a6485f9eda30cc0b48c3c90b712b44a748319eda30e240bcceb0c9633ba40ac1b701250d4e1ff8352901f190431e852090170914014822f05d6201c02a4197a1da065a187c04d061d1fe628b82828fb73cd43ed45cd848a00a42e685c90fef212c8e747e38b3e01623edc42512651f4622b86668f9f0a2c700415d804605723e3c05905e207cc32247c185d6015223ec06b08f91ece68f921319f51ec60c087ec8f5f34ec0b28dc28f5b027c06047a382d605946b8477f98c205946a0476da5863eb23b0c09f23c11d163268dea8e57082c0c4880900a91c9e3548660835b06b402a408182ce1d3c79e808083a31d7476d81d10e190ed605085a31ef20ed41dc47218522431a38ec15d00a91c4641c80f68e1f14a4879470b80a615147be470983120152383c0fb00591b9e0c1866b20551b5602e91c88b0f14ac2988d2882a712ac13e81530b0d1b4640381788d8f4c140d246c3815601522c3c313057615342c346b98a6a00fc8ac46b590021202359c5e321711ac641f847e8d5b18dc8f3408b81160692350c84b007917d605580a704e116f631785bc89fb3c6c1dc446d8732292c24b895e873312242468958855323bc24488f482ff0e2489b85f500c205fc22b844b08b23efc1f483e300be13f435084d7003a006c27181990d5a1ac41cc82a91ad236a474f846d1d0d0e6689b8fbf07760e2474a8e891a360d8c1fc8399016a2472358c6b1047e090c1758cca8d630aa411f824305d63322154c2a905d619d2356c2eb1bd11a860d985f48d1307cc13f4575803a007c00d85790ae919d633a8d0b047a377233ac23f0486331a32fc5dd24050e762cf83b882ff0e242fa80490a7605fc2c692b31856017c02e801b1f7e099c048839d07e20ee433b828f22ca0bbc1f884bb0d0905fe1c480910bea017c0bf81788ca31b3407b461f91de183620d8a4882ff0e2404885f5003a007c00d8fbf077614ec085845d0252198c7c98839038205fc82b83f1072e0ea448f86070c1a132c7f6877f0e0e2b141cc841b11c11836335842b082a132c4728f1f13ba2bc2303c607085648f2303c92508362bba302c2670b1917de420804088db0d8c23680ef0bc643c444e408b892a022a2fac389091d17ae9808297051638822f4c28b052237f22f3c4d5099627a20c8c195032200b22f0c53b07124b94024929689fb121404184fc89e710ac911447d88fa404a061c04b02e60c3427980c3034e06ca2dec1ef058e3b9a2cbc14f00a914ce08e812b01b914be47c842911dd149e7c483ee8a3f10fc9084501887e135c84e44ff83061ae4267904f1fd63e5227ec53b0712163227ac2e50fa513ce00b830d0096049406144ed82a205e2275c0dd04b913a61268e98898b01a40328054894f071479b8ec10b8e103a237c05f00ba047a21ec537168503e602380f8887303847a2442189321af48e18eeb20fd10760548054882718e4330400380062192202c003202d1006001861e87ff000c30643fd8006217a1e6c0030fed0efe001904881f3000c07c439d800646d21cdc0030d410d9e0018b8e867b000c60b432380064bca18dc003167d0c3600190888613000c2fa430380064aba16ec0031d690a3e00185bc84ef000c95d427180063c12137c00316bd099e00190548497000c7ac421580063c220f9c0030bed073e00188148203000c08041c18006203a0dcc0031ffd06ce0018708823f000c3e84117800619d2084c0031efd041600187c681ef000c40540f580063bc204bc0031e19016e00180f680b3000c35a40558006073a020c0030bea450201ec8390cc500e602280888067000c0d380f88063000c4328352801b000c2ce87f68017282c3fc4003801a000c2f4800304860a3c611805500060f54121803d0a6e3c8c3a8875d0f46016c08f844f09da002c0068003006244dc44f92c91755000e02a803300b6047c01c81050a6e010c020844f012e000c1b8824b21fe423c02c821d0eae1e445ef8be90c0a2d1204bc055001613b489b809706b60dbc5ff409789da002c89b805b023e0414020844f00aa010c022803321fe423c3a8872b012e2ff40848b9f03ba01847e682a501ea2f2407d802d014226d2084c4ed001644dc1078bda812f0154021908f0ea21cac3ae805b023e0414020844f012e30240848ba1113a302a084c05b023e113c0828c090016011401981dd00c23f3415280f5179603ec01680a1176e08fc608409780aa010c84787511db61d7402d811f020a01040d9800b008a0ef41fc86db21f2025c0498b96812f01541de8043211e1d4476d875d07f2074487c876b00b6047c0828041089e04245dc8bbb08da100404b4109a592002a020c0550a6e003400584ed0e1e2e1c89b83bd170a47141ad83f90ea21d7476d86db21f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f361269001002223025e5c8eb085628625e4c1e3263e246c13b8bc5178f25641608a2a978b10ac4574bc392364c7c5e193070cc609dc31b8a89092312442448972892312441628a8a9787246c98f866304ee18dc4c18a09210612441608a3093070b2c15f897d0912260a5e0cbbf058242425dfca350b5228e2544ca8912da0b1450c4bbb82060a025dcd18b22352ede83c8def0d8e1b94584c019059a2c225dac6890f8603ec2314bb39bde2ec60f186c6975f20742044bad885e23ea256c465095a11a25d5cf7908192dfe3ea8b7e89670fd41f784b307392ea61bd836f150b33fc1218e808a4b14945424adf884a065a542cadf1cfa0f6c67e47a78a56084c2a287a692032a14480409b9b4e376c732809b1cd925064a08937883210bc49b4ba799be34b25d2cd1f04863aa256bcad70fa92e8e1c48464974314d47584b9f8a1e3e043394afb87aa2bea5cec25d1737173c91b4b99868a0e9429046a588361a925cbc499172b234421790ee819303245a09156972701145a680c491671a64133415d819205744594b918356015237dc6fb231d2e3e35784b6965f14147e0496b834a25ac0d28a150592254a4a0c94108362cba2aec5c10ab92e2e34b826697132d5c4ad496b85a225aa5c3ca19059e25625c2c8c7091a243a5c1c977091a2ad25c0c7e30761071e0e3896c96ff11942348c0d095a46125bed2350207040c07f805496130afc4c34a3780320b0451b47e38b361f8a3fbc59b0b961fda4d6c4d720a51056938920b082a26b2495cf351256106c5844ab1884a108c47c490d956210bc20c890c96f7287420c8a2296f309dc43f4b7781f6492a5bac40d14c5234646b841911a125ae163896a9347233c21789a296df2aa4217890a96db065c21391a696bb010c5ae4b6b907249425b4c50f0a0e145c29346418c8225e25b3cb4d11312d9628785070b152d8e1518b61a3ba1f525afc6410c86203c1d2835696bb00ec01f8c9e90b70fbc42d83f486d714441b54b5b907217fa3f8c5e50fe1298e8d28a63085e46925aac81d081d2cfe52d842f11e10b7636e82dc88df006c237433b843e0cea2fdc5fb167d1f5e0ea87d68a3f19fc28f45e18bc205fa289c3e70a252d4e1c392e882ab0554918431183a60c4235bc019247d1a5635b869496172d4c20d8b0b093226725a9c8cf093224b25a8cde51d1636b404d8e96969f3c4410191e2969b004c79547bb8f7639e41ea8d2094bf0f4c1de8e44912f225c52f494d802e25325a5c2a321aa1192054c0a5015209c25a4c46508d2136c22444b5896a0fba1dcc3ef07722d1e26b83f490ef004c43b4b438fd6136422a84bc85730ae40ee82b4912f0f441eb8e348963139c2588464905b47d44164803912e126424a8802939b27344d24a5f9cae0f4c71846c98af221443644195804606545e04a3d9436297c5168a3d0222297208ec11d02f12ab628b85a1139e0162400c80109052536406894c93cb2794234499f895e11924c7c98f0912125c4cf498f955a263a135c26b02a244dc0bd434fa56e153c8db834e90e321c402c4b418096444a59fc2e904f92cf62628f2e9667160429044fd89fa1482446d277043e2232598d0cf0bbd239e35488e6825704ac08e802c8ec301341f48760965b450c5474b2b8b2e46047cf4b298be62032593c6170bbd2c967a18c6e963f393c10f8c709637086c1078c52961f190c10a4afd961e2bf258cc109040d2bf67b0880c8c8b143c28b8645012d27be1ff88908bcf179c4f784cd15f92c5e52984d5138d2c4e0e180af10112c36961835688cf12e42334b07a58624ba57dc3bd1a252bd610f8e5495e31aec7c24aef9fee1b4a576ca6f091a259a38ec1b30e392abe1c9922a804300846d78e6106ca39da010c36f06c60082540ca47155e2a022b6c5290ad92ba602492d2888705542214ae79b22084c7194ae1841e36da56cc5c524fd01ae035815106ad2b5e02d810108c92b2e1e08d128e1f010c2a2870e959308fc1218cce8e1f084c387470b84321c2a563c29d166d15b680e856c896b0ee425a83f4925f24bc411475f87ca3ef22ccc32521f50cde24c83368137166404d83f90ebe1b6a562c23f18b92ace11f8c5e955f07bc5634aad891a2b82555c1e710692a86403802d00b605e254dcedf08b20fc254bcc2906c60dbc67a4a87a0f212142c64a6993da298610d802694af148440781f323fd289610d8c8c941b339c92a4a0b848638d2504c959091a292a503c2e501ea0a8a4feca2712ce0b3c53d49eda4f2090c11f8cc293d33ca472849e782a219124f2c7fb08c9273e2a68644939b269c4c5811112fd26ee1868f16936b05a40b58c428573203c15c49ab901e3e9a42fc1c902f120c642f8830935302a48b049a191f601d4528499385ca09f428b8b388f6302d43d842dd9e263d7416e4975804608ca4a6c5a50a4125261d285a49277099c2c54939815208e2221c443090124d6340867d10c524ce1928464925f012c0be49278a720c0c31442dd8aa20b7248fc303061211922fbc5f700b113fe2d484fe923b283426a84cb1411246e357866281030ddc0404915a58a3c42242c54f090923a602c8875812e21d2473c5a5107d2396091802c8aef15dc1be836f19011f0633e82f0896f1aa447242ef8f820d9a0d7c2ef096e06ba455c5a1115523962d2880e91c3) (ReplayFast.packedGroup 6 0x54c331415995122f1c15f82cb12f9054e0ac807d00ee180429c8153106a28644ac82c103b228ac4bd857916521a5c42b41538c02056403e8077098e22ec0a9801712da2a2459481d90cd21a5c7b58aa282b301f40ac931f1236198c13b86371512260c504415980fa01dc0ac815314122564160816fa35a28aa0a9c07d02a601da0acca89235a071a0a9c0170a72197430084c7057e0b2c4be88cd02a6076c2bc8b290cd21aac2f78697086a2104290899b131226543f186bb030a1a443e2902508360334391899080fb01f40ac927300fa05640b78c710e1a254c03a88ea82df31c40f192b482b301f429186471556056450c883712b207a40ec870d0cce185c727816f16e619942398545145620e43cc859304d11c36291865f158a4c7c37cce53253e09dc14b81f304fe03ec6ad415998e2078c4b68073121101f603e815917a201f403b882508ae412a0acc07d02b24c7c48d81e31002085631b805882b301f403b882518a2078c10a880080fb01f450486370cc601f450486372136294c0aa8a19106a01dc307844d08b63bfc97b908b04fe07240ac870d0df22c64527470d8c3a153c32f91470d4212163f1872280fb01f40f18bce80fb01dc03e8c5103c6071c10ac44d090101f632e848503c625b448480730496238463b407780fa01dc386821514762ecc587898700ee01f43868a3b042a2ecc5878bdf97920b3c21588fa97bb0b946f44b8792c610bc4624b0f98a222ec12f918f245d28ee10a870d00fa2ecc939421580fa08544b9cb8700322664166896c842b01dc03e870d176618045eb852314a220d450c89590d7a076439b88e9149625cc2f98b37101a085424087c3161e1f4a10ad1b7077e450c10a49739e2217a48848a2a91d325640ec8a510d7a2864291860121d6466c2f482fd166d1cde527842f11dd120677f8ecb08fe12042ac91a28e1b01f46158077156e14e427cc8b30b19080e63982111b3501f647482030c8e01dc51d86171ece01f42e98665002e09dc37c8523163e393c41c8a19106e2564515852b09f2164c0ec879902de1514134c70d04d237f476283bf1ab60bd48cd46f98cca18dc4b98a0880fb28ec47482030c8e01dc5ee8c71163e393c4ac8a4f03b201f40b7cd9914323d9c30b866504ee18dc5158a4b23b6425c5bc8737003a1be491a85e902dd01f601a847300a61e7c36b842f00f92f7651d88e917ba42ec5044bdd947623a40f190bb038d28ee474820300ee197456284850af2005c5ee8a091432212c0aa8097095628ec7888a2b04ca13bc6ff4bdd83c625b4484807309de31ca242c5390b1615442428bdd04ce2ec64708243047e08440f887d91af9238618a82430fb230e2242c5390b16153c2a89203158a282450c8a4f090a46dc97b88e10c3211545298b198b521f3a474c077040620949398077040620941be837b18e92096562882511d2078c5ed4ac58a72197c559c0f5153b3944121823f19d61f646e44825904a23a600b85790bba0f341be8314904b125c5d8420380ee23a410188bb104a25ce6288f6716e6097c58c482580ee23a410186ad1176005c29c857903c625b44848a8900e62ca4644884102322a72356c6ad18a2185c7b382771d9648ba356c8bb002e14e42bc8be10bde14840068a2503c64ad4397420391d21ab41018b73104a2a22101c6ad00ee23a400b85390cba078c5448203038d054e29c92030132162c5ee899701ea15442d4872d133619e40a946ad91d21ab4248c82516e6199431b8490904b2dcc332863713051ab603b88e9002e14e432e8bdf256a2f6c2bc8be10bde10d408c8825001a1f8c1b1885308ea2ebc22886ad1003122424b897286c7009c93d836f06c60c045628ab30356114402690ab112202f44004be18cba092a5edcbdb17b92f7e0f188e891772c6c10d821d191614e445d4bdd8a72162c2a8927a97b7125c30c851891d301dc30088e9002e2f6c4778a1912b2076c1608a2b16e614e45ee85791652046442bc85714a52ca629c80f51652055a42bc6691082215c7b54bdd885e293a5edc98717b62f165b98bc497b701dc474852f979214e400b860f0a5e2034901452f802e14bc2bc83cd1bd245244358291047e3502297c42b0a5d25ee31c8539240602642c580590aa225ea5ecc619144d2ec6214896292f71cb4174815291d301dc983801711d228244ac8637058219945158539040523a624b8bc88407183c0aa86e51e2246dc1018813095623a42c5407792f601dc5ea8bb117af148c58f8fa324c12ec64bd807717622f566f78e531ca237bc1218ceb2292356c14b8bca97a710ac4634987885623aa03bc97b130e2f4c00c8077118e10ac4b6407780320b345e1899900ee23625e9cbcb12f6261c5e189a112b22f2621588c493430b3c4d04bc38526323a5c3cb8714a12ede35b85a9242d261e83c8def0d8e2edc00c82bf059a261c9158f1102b63bfc8db92f923fa13d48d49181037125ee5e1897b18e23934291891b263e1a7c72880170cc609dc11f82431072372467585a3132646c494f8a9d256a2f2a4bdcbc3263e1a7c5e98bd512f624244b68aa300e62f224bdd2b518f231cc63b868b092e25ea5eac1e317a72f4441d8a0897a3125c244883b12bd2f3e41d81c6979331e4639868b18ed2f0e5e1866717922f2c512821b163608fc1218c61187a)) (q (ReplayFast.packedGroup 6 0x39442f49109177d0cd6301828d052e28e481a8a6e85ab148c2c48a9d04cd0a662978a7a80eb01d4006803101fa071e7eb80f78846486a03ac00d01ee4734018807502de4a04531416f82de2594161895482df0b3c51b40f7834a12644a940758062003403a80f711663cb207bc07505fa03dc90d842301fb440453b40f789c20c9434f845f23f603f48b6813713da004c828407586d63f0c03a8a7714f616a472e828d052e38046ae80fb05020b9419a89ec80eb12644b189670c0616a472e400d8062003430b92ab00ea00340b780f71446254c33386650c6a2f642d481d9105e180414c873909aa132c50d89c31442137c42540f7801a199c30c80f700ea0034333816f00622dcc305896308463f5c4ad40f780ea0034333816f0062186407b8e5080eb00340b7807512a6123485d8a1e80eb01d4018800d021b185c955407582de0034333861900ea2dcc85d841081ef3f5c5dc407582de2e1c0068667217605bc5768b73091a29ac2d48e5918ee059c6ae8ec508aa11747008e4b1c6a42fc7e587a4801b05bc01885830b0a15f400681c7079e20bc03a865d021a03dc4158b7a821b161403a89530b0a288c51385a9191a0594435882f0afa191c35682a50d2e0b5422a86910e76043475046ad942a3b1470f82a71b624ac47bd91a3049a094c00d811f1bd101d698f8a230d7e1ab417e89c30d3e0bdc50b8fd500e91ab698f891b04ee288c4a9864706b2289c2d48eab191a21ac29a803503d61c5c3c88eab0a6a43fc85b8e791c3e11645da43cf838e0034018816f079e1864018816f001a071c1e78585170e19742c2860b23ea1a5c14882870d211a5e32e91f50b06161435581570be6204c13046918afa03d41e689350d2208fc6a0829f1b7d1a46435829f1c3d182e5e0886b050e3b1470f45939c3e0a7c19a8bdc879f161498f891b04ee0f3c17b83bf050e0a4c71043cf9782485a0e3c00d006216140b78c71006a071c1e786471ca614d40f587170f22164c343860a8b27288c513852f8b5239420e3c1c7079f2a7472880f5048608fc6758dc901420d8e128921e838f4c7c48d86f8801b0d8c018857d0b0a160c0b7800d105e254c511848d02d6287c31b86a102aa198c84d8517079e289c0e38a1504fe16a463582a718b100361b180310b0a05bc00686190a5d00361b180310b0a05bc2978b870afa16140b5848d0b260f3c0068a6a8b272f044358ec5050e31aa006c16b1b3a2bb42d4886b050e212c635800d066a009a297d31f1236198c13b863708232e1c160848d14610d8e018858502de0d641b1841112a6288c30c8a270b5231dc87f81671c6a11746ae4411806216140b78b8706c618642468363006215f42c2816f0822210c535860f109605541e7800d04fe27b48b68f69047e1f3a208c3630062160c300857d02de10441e7852f109228e4425800d062a059c2c980f5103e10645334593909215f42c18935108229143988a748a5f16a463b81671aba116c28cc4ef1cad10466ce8aed109616a40068c7713da059c8a48d5c86c700c42c2816f170e00c4331816f0c6e16142468a6b085e23d20b7c03102de10447b38363163d10460b7803108222c6c2c28261049a1216512821b0e5d10462c2926108223dec12683c888230684559826984aa09820b7c03102de104401882691ece0d8e5b986650c6a3144765887f040e0e4400d824d061e2982134c3630c32078c20880310afa0d8c297848512ee146493d81c704d112161628485151a071c30c8a910b5249ea297c1e300620d8c1e78b83079e09a2248c4c51fe910d6217840d11a10d8e208931f1236198c31b843506c51216162848d151510d615f82770596261421788c8882300c40b784110c32078c21a8977090a42ec134448583c610d428c8411006215f493d8485079e071a242c26912ed10d62088619091a078c21a8c5121760984487824d062d10d6246841103c600c42c1857d086a0f3c0e381e7090a1a84006831500e6244a242c1e724f615f42c185a90d42003418a8073122d10d632e8b8310da2ae4350800d0b521f8c18a89ed02ce357422d845d03620fac44043cf8b060f3c8db86e51e22245477f8b4f0956172449a80f48823078c01886670b0a198c31b8363970609a62178b84838f3b2c8d1808282df4a8c2c2863902b3402c628407788ba0e52018c159179600c40ac8def00ee05bc4b98bc313422f220b7c03102b201dc5ea41598062078c36381a517ae0b445e9897282a7086c645407d89323e2a03bc07d179600c403e8def00ee054c5ef852324e630ac55b8b8b0b19054e6f784c712e629444ac86bd03b223a427b8a4b0f0e1d1c0b7407d806201dc03e897303c61b1c5878c2b0d3a2ada03ec03100ee2f5c83c8803089a1204628858f256630ac55b85390bba1a5c438403182a60564018898680eb138450d403182b2054c5e4803100fa054c0ac8bd11786246c98f807504ee22ba0acc03112364c7c0a9807d03c62f4c162827708562412018c15300fa00c40ac898700fa054c0188bc502b31244356403182a605644c3815902a601f429785390cba01dc00b84970912257c226908b25ee070c0e4854f0062162c42585c30909056629c865d02a601f403b86ad002e086c0f18bdb0af22f842f78697086a14843f185a108ae1044429836282a701f40ac8b730c72) (ReplayFast.packedGroup 6 0x47346328def001a05044b282990c9e020407b8625050a0c94270816d22fe25144b084cd21fe39fa040c9650c9e03f48e68def12ce0e6404080f68733259c39987650a72162441f854f08fe41cc218896105f213fc4a24081864a0eec2d486bf192a05b48bf8e85128a25840ea842f01021d2a14cc14105aa03f48e68c651bde003414c80f70c4a0a1419284e102da45fc4a284df12c10a6616a814101fa31946f7800d050a259c2d480f7064a0a620a0c2d501fa47346328def001a12640a0816b02d20e6407b8625050a0c94270816d22fe274c53984cd21fe31fa1ccc28514f616a4625813313a6135464890ff08b232020a0c49905aa1ccc3b280fd239a31946f7800d02820e643128285064a13840b6917f13a629cc26fc4cd21fe38c20a0c7330eca29ec2d481408733486c2d58141850a31dc0b38d5d21fe38d429d814085ab0034502800d05aa0e6426f87df12bd137e24b87df14110b5616a83b595622cfa19ac2f9018d0b5600b857d0b06298c130840d074a1a8214cd0ff1c6908ee09a88e480eb097c018c6e51ef5003603a8031076a003411d8393066a223211dc00d047600c44628395084a0c944ad400d876a08ec03a80310532137c0068b1b059a097c4638ff5200a106c4b8400d89be0ed411d8075001a00c493082d5118e3944121823f083633ac6e48971200a2ef226fc299076a08ec03a800d0062254c16a895302de1af4462857b0b02157c00b85dd04be295c372842512be256c31684df0f0e1ee4149865489bf076c27b841b098e25741d286f307d50b562ee8e51048608fc6758dc922920b5223cc41b135d10462cc838c879f205c67943b5847601d40068031071e0ed420d81e30ffa08344b843b583c6231a1c7d1cd118a083419bc41b12b90a6611d800d034a078c4b2423b801a0a6400c823b00620e3c167833711d50e3e11d8031001a0a6400c88fb066f3f5c2128b56853300c403a823b053231c4727852b006a0d641ca8393066e393c10f80e7084a33ac026838f064a286a1c7d1431ca208fc6e4914925b602846ad882d132617a219bc5d30e16366419ac25f231d08ee03a800d00620a6411d801903b20cd4167896b11d6106c2128a1d16ae4a042bd85810abe287c31685c30d7a005c192838d066611e43b987830f6e13dc32a84c70c02117c1848336866b01d414c823b001a00c400c88fb034a28dc20d842514ca2d5c94085c30af6160400b8325066a249c18184e1066f14841d283ea866b0c942e1857b0b02005c12f8a57074a2b0c1f5914909ae11948ad85ea84770a6403a800d006217747288a9d047e090c02c8dc919d618ac8a482d504762f34930423b8bba157c11d88eb066e109412f84c71436230474c804d07d50b566ad80a1052e17a472981f309ea2adc18788548477356c0d288fb052e17a408784251ca607cc27a89d314ba2adc192823a8557097c372429989320a6400682aa853300343ff8031093207a2106c017200a170c1a1840f08860e3406d832b005907a647d841b084a299490d83431bd901d60f48075118e10bc4bb4075801a07a40d28075003212642918b1f1f3649820f4c1e300e9050622983830d6101de192900280eb0034018807502824bf403b81e9041a0bf44e1895306b243fc0d286bd05ee1a7434c8a171faa2d5c1928c7d1cea39e40b284cd048608fc6b08a2119f6375c22a8b430b220ed2106c2fd1386254c1ac90ff034a1af417b8a171faa2d5c27083251cea13343f58a2083d3254c97e89fd034a07a44e185a903b20d6417a8a170cda43fc57884d116ae0c9473c41e98b52076435e84d50e6a474457887890c9a1a8c2ed4077801a05040b78075006201dc4b281e905fa0a6416a829104190b563728643236e3c4448a84ab0cf2095402c420d928a25944af82d505ee1a7414389571aa20834935896085ab184c311845d066a0a1c16a433581f61dba16ac35918d238241168d8b1f360e5214cc2fd05220a1c14982f71c420b546b941e993fa16a43018eab05220a1c2c98d7080ef05041438031001a01d403b81e9059e0bf44e9810f05320bdc34e829f24d635b42668a728533274c6a880d308aa116c17b86991c3a387c2668243047e29cc66d8dbf00962cd20f4c2fd0d7e0a4c16789d305ee290c7ea8b5709c20c9422f87d3050e388203bc9fd0b522edc64687a31f8601da0a0c075001a00c40a08a2306b243fc7178325143616ac72841418a4631c41ac814112ca1af40f482fd128a0bdc4ab8fd512b60c94717909f1b323e6c7eb41e992c614bc4b3414183d20a6453b86bd066a0bf44e881412356134c2668a5b14e20c9480f838f14d50cd653b81d90a4629e48f986030c2a274472984c7099618a42f88a7085ab1ed43aa836b06560e5214cc2d51c9e176472841e983b207a453b8a350d7a0a6417e84df02821804884429994ee076416a8a790c160e547f8832514b507a60f483590d7e0cd4235829905fa137c20886910c0207646fe85e91ab6442422d845508ba27147268e491c5e134c96690be85331afc0ec852305320f3c305c603051a0a5c51c889f238d0cd635f81d9066a0bf420884df0c02182c2f4869185ee4332305d0eb221228c226fce53253e0a5c17b903d1ab510464e9810f2452108c20c84cd14ba29942c88a72866b1afc0ec852305320cd41e7ce53166e))) (q (q (ReplayFast.packedGroup 6 0x664262403780e2199c01b8081001a085417982f904d20a8c18b82af04ea12bc1868415072a41e491586e5203e4be410481990371105618681dd009a00b40368aae862f0c5c86a848108ca41e4208c4230b3109a600682f9010200dc0388215053609a4788907914c213d41ca426985f20bcc17d82151d96298427a839120f2120421f888f02bb082c7a8887e80e30034040803700e2057429c85890a9e15347cd836b0eca163c14e927b056e0c5c17d82f30b56099c342907308210576040815d04d249ec038836b0b1e003417982f9082a12248db868f234e16ac87d859916c512261518c190505105613480710eca00340ae82f316720a6c20a82b7056a1abc0e48832882b020401b815d04d20034038876505e62ce493d83170b520984091804b05f6037412e85cf126d0c5e18b8499058a2b6a18bc9bf058e2612134c081006e07c40aec00d010200dc0388317001a09a417c800d1f36105415187650efa14ec1b582fb05e6031c0ae8261056209d412981b900b21f547a784b9090110560d8800d0536057478891a7085e065a18bc21514c101c620a803701020034310807082bb100c9584071a63e246c03882a305f20bcc13b815d067a02745fd425992364c7c17c840316f105760f9831680e3012c0d8809305364c7c48d84ff0e5a49ec0d8804b05f6198c319863702ba01c42c88259091226cc2d489b68b23125c24685e880e3079c43185a507ce01c227fc88f16f112be5348080882b0034040803714d208540f8d27b038f083c10d8243186903f67f2826080e313bc10d820f18a900de01b807101020034628821503e203f40e3831524ae0ddc1ca89970b5218944cd40fd98a2085422b80fd062907c60068081006e01c40f8866718a208540e38415062907c60f880370cce00340408c51042a0c540068c51019241e4240844b01fb13bc57a40c9864a0cd201bc037001a07c406480fd09371d9417fc2f31671080e29c858881fb02841b187d9140e03d459c90c90546145c12783168193020410180fd24f6032429c91ef0b1215345d880588193020407e927b04060dac0648037001a0a8c17984651696041c8db91a70faa16ac87d40fd84d2003401b82031f3614e4151836b0eca163c06481f101fa11a423282ff095e0ba434242ff801a0a8c5bb846908ca06dc06387d5071a11ec02c4203819200dc006862105464c7c48d82f308ca09dc86a40c983e201c4040853b0406163c8f78f9b01920c9496189b0840707c429d808103ce003424d820308ae06dc1f4876125ae4c7c17f922c893707c429d808103ce00dc00685510b16126c31082a3263e246c2d281f310c5126e17c90a285ff246c98f82ff16d6428c2d2443590c6087e2ce85a101e900de01b808118a2087c038800d042a071c4f68315036213d420ad25706ee0e544cc89970ace49f210fc03701ef2814006403783e206c40258093001a02040f881b101ee164c14d82a10b1e0d64038831502ae0eec1308f170806028c10f846b1e224a84958927b164a496c01b8f230eae1dd45cb849a843f10d48d341578362031a07bc1f11e16055c0f881b10096087c00682a112360a6c323807101020a1418a812301ee10541dd84ff24ae0ddc12c44ff9cba38043f88e34882b2d04961841481ef160c2be80f70bb5055e00682a1263e0a6c040853b08b2080c2a881570b1507c600681f1010109664cb85a91335087e00682a112364c7c04082ff24a209dc31b81f100961b340ae41f193da085403cc1f124f501c6040800d00f231440388591038d01c60408079038e003424b8a0518a2126414282a10536085407e87690bd613fc11f8070842b093417988ab21ce483412c805905660bba03cc00d00f208543b282f3043d0856006808100f2085218bc2770533040c14142158282090c418823f1ed202843ec862112360a648d78b652192093406482771695032619583251df6080a03cc0c9010201e429c845b042901e604080c9001a03f424c85930eca01e42f282f30c162ce418b460b8932164c03c89430b5224fa2f8d18f071917ae58e85a91641164e29d8459042b3e6c10140c9801a1884064859312364c7c07e848d0932125c040800d00f208542f4caf70b522bca2f2c9ed03e20bcc3cb40c98b2603f4040800d024604cc09a829b019203dc099813501260bcc87b41f1848607c207bc58312364c7c4f681e701ee113c7e885a50bd103de07b83ea8193126403c81350afa160c24685db019217922f4cb5b10c5179617986631ef218dc75f8b110b522c52064c0a10191176e48d931f13da079c06480a30b4a1a822c9c91b263e020400685db0afa09dc2c945db8a7624ea0abc1570afa0204006859382660c9422c82031ef6082c872824d13d9080e277820280e3316c6e68dc31ba236ec038910a8b23090c11f88311ed20284126852f85e608ca27fc453064a120483c44f588a6428c24086fb09bf0e4c83c4445849a00c21ccc0310902093422789ed05ab028c1f542998282087c11f91af1ed1087e0a08243047e20c459c8f68838f396410f8c76828321ac84640fd85f6003203ccc7700f201c407e40f7864a117c1c683f5014600b41a5834701ee22d4222886281fb39741428e351e42179414d8e0081ef145c1d485a3089227b47e8845e8103020416a80fd038e37ba040c2d501fa) (ReplayFast.packedGroup 6 0xdc018807102ba41e48e68c51072a0c3c00d8393219e1db2038c15d00ea01c40918481026a29a46f7832508a6050490d4135849a1b94102412382ba00c4628800d00e201d401b8ee9024637bc19481348283050421288c4828320c41218140826b005c12f85df101a09e4906412393da0c5401340758062057403880750902114c01b815d006201c403a848105560034228809785460bcc86a4075801a31440648dee80e300340388481006200dc00b84412382203401885df006d01c6018815d18a20e546f7405796fe1692018c0570a72057401b85dd060600c4038807480f70934800801b0a5d01d683c857b239a29a47c4809680e3015c29c8037002e1774181815d006241e42bd8521001a01c403a807b01920e3203dc01700da3eb48c780e1081a1f8c5af82b31722031a03acecb25620e3400d830e80e3015c29c8037002e1774181815d006241e42bd8521001a01c403a868f00f60a8414e82b7096e028c1fd830f06a20be41d480c680f7097c0914075a39a49ec556834e80e3057401891cd006e015c29c80170bba0c0c83c857b0a420034038868f00ea0a8414e82b7096e028c1fd830f06a2225c1d490fa80eb473493d9079001a02847c4830f071a2c941e990fb07d6138c2018357081a048a038d27b0bba0c0c4e78bb1049500c60388031006e177402b853902ba005c6f792b3026a3e8c93d8bb110e101c601b80750062015c29c8037002e1774181857b0a420c5c106800d0c4a05748db83371f120be4561807119ee195c22e845706560ebc0f8816d001605ac0b48c4880e3486c038807a806300dc2ee80570a72057400b803125661634543883f10e2153c0e4840f20e611fc20f8451089a0fac051839c806300dc12f80570a7200dc00b85dd060615ec290820d06b2057400682f9018e0c941c6828305aa00c4091c2f3219100c61f3844d098e147c37280310a72005c09185a511ce1a04241813904ea07a40a0823f1ed10b561f5846108f61f8a13ad27b07ce2ec42d24123850a048c13a816c8507031c22d82d5204d09d60b5816921fe311a0f4c955118a25444ab8945082a2582091d27b00e2048c0b58274824711e446c407185a20b1c464841b1301015e02b815d006e048c0388def256641e412f8bf500620e3a038c123006e003403882f904be3e1c8d790c880e300dc0ae8057024601c42bd85810bba005c00682830a4221c418481f323b220a433d848105460e0c085813303d10a0e01b815d00ae048c03885dd002e003428b828310521a0433f80c904be00c437282f90912042c0f4c38f03d205ac4b2894512ce258432783c683d30d6414281e90c9e43fc641438fa4f60d3e10d8275841e08fc62740718af616042ee8017001a0d3c0f9852104ea0284556827300e10d3e1518133075a37b40634275801a0a0c34080c904ea0e32141c2830b49048e02b8123026b05746f7907914d211140f84123806e015c0ae800d0246081c09a8a612399081e12f8176824700dc02b815d024616842cf8ac300fa04d610683368247145c01b805702ba00341258123041a190c12f83370b4604d48d782a3223a08ca09ac0371586015c106824b0c8615ec0ae825f040e003417c8581002e04d40f8921b19ee195c22c83af1f26002c0b6816b1926193c0f44337804e29a418ac16b02db0cdc4624123a39a29842d18097958601f656f90fa80af0e4401b85dd02ba003404b81231bde41e418a838f00b20e641be807d02da46dc81d815b1dfe0d3c97c88532586015c08f846882db05b415182e916950e666f7853b1f4610421c7d079002e20fc321853b071d0c5618a8b3901423c5c8d7438f9bde00341be807d02da0d2e1798b4a82db233409990272586106c4c84123812e0e4401b85dd02ba005c00685810af614840f98309054604cc78b80c701460c941c686fb075a0e3c4384097872200dc2ee815d001a143c959816d012e0164064838d04ea048c1558b4a824705749598037001a17741c8816d012e0164064838d0a1e09d41a58017024604cc09a802d018e0e641c7c41103d212641c74415860a06141884411976249ea13ac3ad05462d2c13a89e4875b04cc78b8403161905b695985170a0e143c2ee800d0d520a0c4a680a1061e0e3496d816d08f61a4c232416da56602841878517001a47345568b250d1e297c87d87d502da409a141c0a3061e145c283850f05060fec2344391806e27b42ee815d062e0e446f783ad00b20bb43cb8078875b41e46f783ad13d90e464f685dd002e16042bd852103e60c241c885ff04be22aa1c8c9ed002e20fc407839123990c5e01b89ed02ba4acc2d185a115862834125831724360eb63218391840a01e218bca0d21f505760068621006e199c2c286630c66246c98f8277001a005c364857f0af205740e6c28305460c5c2d282e521aa2d2c0e68462862f0fec3af8468850704cc09a8f17018e024c1d6894c82bb00dc33385850cc618dc236863312364c7c13b857f0af200345348f8902ba0a8c8d7828304d3008c038415d9536020467b898e81032a6c1f7407184be08ca01bc0710102003401b862125e241e48d3841107290206038808118a23b2c00680370c4218940388269072241e42408443087e0bcc17c815c84d31884228848109bd08161268204806f01c4040803718a105760ae82098036)) (q (ReplayFast.packedGroup 6 0x3c4c0388f6704de3142038c00d02fa04a403840798a9e2242038c00d02f6053478992b102fa072404581e700f204bc40c807114d2031c05180d704c2097448d85392405035e2bf85dd0af2194435083010d021692038c00d03ce05ec0a6817d103204b409781c9011601e47c380ad00e20984405830121361b3423e8ed7083d01c60be857f0bba097c0388081083d022e06b8079001a3cc40be808b02a5035e03c858f001a05f4798825f05ba035c045c12f03c6022a0adc44f07e901e6006817b029a01e40ad86171ece2de4628415b801a05ec0a68f13256201e42c281e704c205f40bd81598afa160c0a681c90d4220642e480c98462097203cc079001a3c4c0ac4079801a05ec0a68f13256205f40e480c904c2056c29d91ef04ba073c0f8807882b700340bd814d1e264ac4064815a836b1a1418081b5097d056e7988f1302f60534958817d04c2079c0e48819071a048e2a7835717361034056825c819305ec0a68f3102fa097c2bd85dd24f601c41ab838d00ea071c03c40758362048a038c1e702f607243918e99160e29a201ac5cf1dae03843bc4031881e037c7fa400d80ea003450280750062003401a8215019237a201ac0350a7601d4038800d0c424c7c49d8031006a035c038838302af098407bcfe514c5035e58d9260806b003401a8215006237a4006803500ea03263108258806b00c40068035019222340e687b30486221a064c03100e201d43238035001a199c30d80c903d203da064c88d18e2393c7288d991c5e15145dc83bb086d00d6006803100e2032401a8b1b039a15dc1428c3b0a624974121871919f61d6406b8f22806b0034018807101920a1458d8035191a055c63e4035801a01c401880c901ee0d645b28b1b050a00d42bb823f24ba056c6eb87131b462fd459c8ed500a6091417281f7054e38220adc2851636055e06b886e81ef2c6c14280f7191a31f406b911481ef03dc73c8da30a6208fc0298dd7218a028478b8d6081ef2c6c1428537222a0eec06b8db10682055c3d140d787760bec5dc40c9850a31c47288e2f01ae27a493080c881af148c1ac83610b16153c71c40c9a22a0eec1ee91531c9901ee3a28de680eb00c403d800d1bd201d40a9807104c20bcc7bc8b7480f701d4018815300e20034130807b05f203248518b7481930be4179826104aa094c10a83950e6e3af476589ff1e22120448a815b0c8603dc0dc407b80e20984122800d0062054c14280c900f6035c1f28b7481af01c40188153072a07a439b40c99d5232346d883df21be07ea03dc0c705fa2ee203ac07100ea14ec7cd86570e660dac3b2803100f637a47da8b5513d22c6c531407b80e201d4064858e80eb01c42c783590062003414280751bd201ec06b8b1b039b37a414282f31ef2321488a8e79048633ea06bd1e91c5e498488a4075801a00c403880d70b1e0d64142849b05f2031c1dd848500e905762e7815c81ef0c3402c84b90331035e3b282ff079101c60068071140a03dc0388017006200342c285790afe1b242ee8517039a035c6f4821f1f12168454d8277140e0a8c134833c839b08546f440d780e2003400b86c90afe15e42c280f700620a143dd851701ae37a458d8527148e10ac47840f7839a03dc03841cd80e2005c00685850af215fc36485dd0a2e188498f8277039907a60f48c8b06e231f20f4c37f06e639da0a0c2c9145901c6018800d00e208540a08de882a72c7c10e815282830504006807104be0be4201816da4da177a0a0c00d00e2097c17c84031fe901d688a8e8c80e300c4006807102820a1417c816d111a05dc44685d311de271c05a8d1f197201d461e41779dd213ca06bce2f0dd2035a0b6c25f256605dc6f4415d81c209720a0c0710062003417c8403018e0eec0a0804d21460fa43d6809301820574446928f1dd2130c1a9922f138e2d442668a4c82bb0be400b85dd256630ac29d8657258614841338a9d16360bec2798b1716a10506006803100e2050414282f9018e0eec06b8b1b0806177c2e18f3f1d7a187a0a0c28505f2031c1dd80d7163602c42ee82f305f6050423a88a0828330ac201854f06aa451c2c691b7258614e4813848881af31c49308e2f06e64452038c00d02ba035c018828500e22c6c0a0415d81ae0326064800c81af0e54018800d050a01c458d80d7019205060188de9001a097c1798d01064a23ca091c325018d035e1c6857b0b0200c4006828500e22c6c12f812301ae37a410382f30a2e149c0a040d785f215ec2ee80c70806035c1ab92c30182409c00a8b6281af0be412f858106860bcc0b681d9219246dc06385dd002e2d2c8bf902701460c344738139049619a406b82c911f604d620d8a6481af28bc5148a0f138a1e5406b412384be0e342bd85810bba0d6400b8031001a0c0c2908123026a37a429382f30283340447941358062003417c82850162031c20183bb06ae4b0c1d2902707d60bcc68084d7026a21ac88a823f0f5e31f209ac965128a13c44b041238af616042ee803106060e341a181231bd2149c4794123871a0d0c00682f906b2031c1dd8031001a0a14141816d222a344463e407198e2498401a807080eb14ac1ef854521f901c61ac8e51047e090c92e8dc919d61c6405087591e9a0c3c7174037858a2b4a018c03102ba003403891cd18a200dc10a8a68806f) (ReplayFast.packedGroup 6 0x369a2d7c04702f112be25792868b430bcc0cc43ff838a06341ff459f9f8e05e2262c4c526250d161cb8ac2864f0e8c1f6902d068a0c9c420459d80de00322ccca0b19c5164e65a8da6856f47d415b85f30a410fee82883fa8b232274674457788b60fd22a9cc99047e32aa2a5c583109d14ce048800c8a4f005400e808c8a47017407143318a760cc2065c5530195052e2a281fc824b04940bc411d8296047225dc2b50c823e9a1ffc93904b90f161ff8354815702ac25d83c48a3f27b410e84b88a2b2eac14144ff8a6e3d0227ac1dd00da00b2279cdcb047e395a25dc4bb076d0de601385d506f212e21aec6751bd20d742ea44f1841e3692191c4e706450f1e2ea84b9004e19d41e387a489bf27fc12e815d2449133e403881902f10ae67cf88b1057113168aa91030c7e3d8a1b6c4b9004e0db433a44bf85ca1fe48ea4239a13a3de411c867f097912e65648c40896f07ac92e8ba0895f08741078db289371b742f8449790524a3a24ac23f19a11226127880a808301048e98448869f0d3c0d24485a0761452240c4e108d111ee008801d08210d5e23d81a485530aa41ab887088ff0214433447d891624a223dc48b121d02a6054881888f30724299817888eb106c2458b0485572bec155446d907219942be86a0888f029c5aa44458da614ac87e4441859e229a195d0e506550d2606f900c831702f40c541cf8c7e0d2206cc4db039d032606c80c884b7167412d41e183c21c1a21bc1dd0e550c461838310884f1abc473441d899e1b9a182c305205d105e2cc9078882b173c19b8411868e0d4a1fdc36300b104c6098812100590f9e21390fa816f02dc46f425b84b6475a1e6c5110c7a47fa1e4c4c913790f1e69387508787021c042802c81af035c71f43af904205ea1d6c10304f50d261a4847e868b0d142e58408869f122c55242b3869e0acc54f439d80c2123a17fc40d231e0bfa164c2c90733207439142c59dee0b121cac63b0e450e4631d840e871f2ddc5b04371835206ca1b0c5450a523dd21abc5f908fd0d4e164840e869f10a421589128683125424b89a4866f00b416488a88657005c89188468647117c18b844882271bb40894317a47611a218ac8df085e276a187ca7b09aa274a162c2c508463ada17fc40b0812037c93642ed8fb624aa16ecec50f86118216ac42b085223e2164c0db10b10b1677b8eb915c50ace2178908855739ac1e18cfe85531aa4357887085073f94765815c84f305747658ed684eb2dbc211927484df3f34765838a84d306a47af425991f623b416188ea842b193c3298d2a841b2b3c20d8918841316bc30440a5814a1072103c0bf017a201a102c30d204d07ee07d831a828329740a0895a83ef1c8c5d780df06a907c6279861e83d3072458941e796ae2e244b782cd1349073e22384c082df05bc584896a839b495c71a41c789aa22920b7c16f12d506d694992ee825b297c7168e348247007410440d79c86192c723408b91de02d44e3407b858e25fa038c109167901ae9298cee801b0034666808b04c201ac03886670c32003403580710c2e3e347ae8f131ece09bc12e812d02f901c60da800d1e623c4c045807104c2073417d807b1bd227b406b812302ed01ee00b800d02f605347c6808b00d601c406381c7039e05dc1e48865047e01ea0e7c699103621fc12e41cd811601c40bb808b036a0034798806b00e207346f489ed038e194c5dc8c40839b022c1308017001a07342e78b06839b01c40458a62838f3f5c90e41b5801a3e340be807101160984531812d05ee2eaa0bbcbad14ed04b6097812d10160c02045c08b00d63ba208fc45d0b6d022e006817b029a3cc4035807116620e4c0bb861e80d7047c045806b001a3e3400b82611e2605ec0a692b10ce6097448d854b109505661c183ee82a7077c1e6411f823e022c035800d02fa3e340388f5d04c209440a9807902b214ec23a840f14921064527415981322d940ef858b10720c8c33182ed0d3211541508f790369054e006808b02f601ac130824d03be05640be411f9e620032045c00d02fa01c47c6806b011616147ae8f31023e177403c840f1bd20aa4279860c823f0034798800d02fa01c47c6806b0116177400b85790afe16147ae892f00f2028c961811f0cc611740a9411f8d5218cc4a6408b8bba005c2bf85850116047c2d18081153633dc3918a4711e2105c52a411f83be012c0508807023d048e24582c3146101ae035812323de14ec006817b029a3cc42c7826117360e32091c06b001a3c4c0bd814d2562048c7c68832824701ac091825104c105d64558058824701ac006817b029a3e341308f1325620dac79889cf00e20164828812302ad01ae0068f8d0bba3d74798806b00f2103c7898071243a05f40ba83c9025e13cc5288a2b058628620a9c4750c3d01ae0ba85dd001a05f4094800d02f615ec0be815300d637a20a9c00d02f6052c7988f130b0215ec00b817d00e23d742da812f025a1a2406b806b13da009c41080e7038e0c0c5d387c1060220a434f807708b217541e98152838f148403ac9cf0fc501ae00b814d10324b0c03a806b071905d6006817518563c4c798825f139e22ac12541758bba00340388f131e62097c5568e9923ae2fd43918ac311e5054e52e82c31459035e0ba8a1e811715e442883cd0cc501c6045800d1eba)))) (q (q (q (ReplayFast.packedGroup 6 0x401a038cd0904ee042412a897904d201c2173c14f1a123ea4173888900aa04240324595916e07ea2c5c14f216915ce35488748ae3201c384452d939a25ba289c0a515410d061a08ae487332e641cc425b9fca3a6412d40318b863f94018424d87ca4b3a117c24d115608bc03844df809e012c1fa44c9816a2742255c64d00a505fe207817e894f42bc1ba85b088c700342c2809088973e7419282ec888f122c27b444586b24a440104175a41a05d2208c51123be082a1fcc54306d215ca104c3d71a4a0fe41eb8d250822111465482110776082424e9139097111161eb84591a49104622b8d2a87f3112c68c43df853a12aa108c3df0421082614b852d0bc63be43b587ab04110f7e1e083d71d360eec8a9421187b62b2a0c2c671030900960128210845f071411743b181c216da00fc01f076100ce0e2803280cb01945f940c98b9203220fbc81d03ed0ec6008841086f727746c043659532106c484435b876e111c1d8431f844a416a16ac2f90b41090611989ec843318742c1866683a323342178996836b0b5439b407f854646bc86a40539af6086403f8d731af607446bc8d5f0cce08743298a770b5635cc6af8653043a014c6b282411af62d642a281b51a69090602980431ac9014e029807f80fe0032029c24100a631340248d791af6176418f808d1ad6074403186d5110a359a18fcd7907be32b41208d7b00a631341f285eb0a0e35cc78e85d903a20dec57183d71aea136c195424180a6090462640539af608646bc8053036a35ea0e8c00d00fe35e41ad806300c2359c69a831f042607421adc3df195a0114120808c863f359403f8d790a56174c1af835b063e44621adc07f1af208746af41b5847e06d46a3430b80c202320e8c07f1af214ac1ad83bb25a2359c185854306ca0f7c65683e51af635ac2ca90a707f207443cc43df848635ea1adcd7b0482090c43d8cac848309046b283851ae601fc6bc8d5f0cce0874329815711f6106c7748a64848309046bd431f8f3e1d6486142418632090c656823f1a8e028482b81b7008a031412083ea846f097c11b407f80fe35ec120c23f0486351c2ff8cac80ff01fc2068261261608b46bd80450433090c656407f8bc23594222807e83fb216c771407f9af617846b291371ace0d6c03f8d3500c215448008d47048232b42cf84a280ff357c0218537063e1d4476a820f222a490c121823f050a0a1c1528cad1a8e264c000405386fe34d410c854500a635ec86987990f3e1e8476a86d70e3607f403f83df0582357a222c3d31af51026143800087a3151422243c98cd6132c57843bd88564912033c9ff02ba019c26f4383802e072404e80df026208121c0cf3b00190df632484d1079106160c2902286e70dcc803801702f205f430b86671ece021c40382610cca041431a80c910950dce00b837302f205f404388070afa401c8d1858304c2183c108437382fa217c2be8583200e3f3400b8085010e2a843318633042209821a6c0870b150cfe00b8045040e449219cc4c910f10c8600b81c11045096e204825b08150b8e1278522857346841f74289843a2b9a117c1c305dd08462908813019107a67b3861716f106d61268bbd00ca01a417741b1839216ba0b3c45f1dbe118a0aac4d515e1004e0118013045e13aa073c1e9171e0aea047c28901da1b02000c33902aa057c0478d5701ce389c00081b118d905560738e270572363c1098545000231b41bf807f0db21e848698e28811f039c71382b91b1e0004636837f00a614ac0aa400181ce389c000837b1c410006714808f0076338401f8d5700863834000802f002e0ae46c780e71c4e1514109852b0bb215c43cc875d1daa1d9c122816725a6385436d833f1c2e0fdc05183e52146148c253887c82cf023c01d8ce1007e355c0218e0d018638841f48320811f0ae46c780e71c4e1514109852b011e338471485d90ae21e8438d85f90da505568628e0281cf0ae46c781b518da014c1088155069a383429b837302ce44cc88a82e301ce0a140af914919c10d360aa8e2108b20c862778e22836b055402381b51c1a14ec1c4817f25ca4a5a0dac2b91b1e06d41078e02836b05540b381b520de1d4476a875d008e0ae46c7822d1c2a1b6c8a58e17048a3a641c0422d870e4a420dac36f1c41059e1e883bd07aa388c70b851319c10556190822d0c1231b40b38e0d0a760e0c0aa8eef067105561c1853b0572363c108854f011e3384026837d1556195c32f81b503e20d340aa8336845b0c843048c6d02ce383429d83830bd60ce20b3c2b91b1e355c1b981670459182619083872522011419c43219c2a0c8470686091aae17846368e0305460594148817d12a5182615c8d8f0422178463643219aae00fc15c8d8f0a6e0d6c190875b0e36380c107878e8bff01142d1919c8bf301141428e030fc245946ab91491e2e17c604e8270893f018425242b9857209341c0416782ce388215cc2b906710e062f88e288237046c60c41b18362452414283df07021c4c7068edb214611642298e171c46386c78b80c7093e02541dd83a11c510ae60068979094642cc282814f057117c611f8dc086fb0df471045eb87ca3bba2f4c04522ca0a3a0f5c5450ec61d74367871b0f3207f40f582c308e517966ac828b1bf1176e00b8015003a44a442e45b789be3b5a2dacd7f047e) (ReplayFast.packedGroup 6 0x4c7c01e85f900ad054e2bf865f0bc215e400b81530c2a00f498185a316d21832093c33d0545020e0488173216a087c2fc81270122011c046929102e6020c0d988770a4e178409483230fd60bdc0cc4323a3060c8a10fc047011a02440d9857f0af219741b28517043e1f8c4a681290ae90d962bc80170bba036a093c1270122011c04681b30b960184684857f0af2005c91086a1074a168c2cd818713da0b841b241278a4e21dc0488047011a06cc2e58017024e1b241d485a08b9717841f7447ba2760e2a095c5f5025506de0b981b6872b005c23d80890ac20e52277c5cb16ba3acc2f0803f00762d74333845709de329a2e5c03f2471171e8e785c70b96212a059c7290e8602ca30fc5e9001905b67fa816c8c374294361461580b23d9c0a986628c1b0b14985841e8c1317142e191d2877b00441de45c9908224c2123c66d048e3e920c0c181207d16f60e285710809102e20587f7081d16e61d28bae8b2b1acc35c458b82fa034414745718c76217a2b1c1690e4115862fa88188ab7053c88f4553a00e217c5be4191810a021c0c8454b802e18ec96f451d885e2bfa05bc0b7000d13de868800c8983167c2ef44a1802e133a110c9e90b3a31c47288017008a08fc6e480a108663c2c11041a983520152135c26b0cb111de07786ea887317242a9823d1a8910de1ed82088813240c48043dd81fa0bb21e9c4bd0982428a19cc33914b2134453a43cd8b864a5a174c05905d20c6a170c29308110936026824c855b306404984ea84931c043fa41ed85c23214325821120f9075e0f68c9d03ae34e405081df0b3a31140229057044345940d9840510be15c20f6c2431ab9075e11f8d5c8393415c00641bd85ca2ce4050851707ba2eea0c3c65d0fc6036a036c55b00da10da0b8c5810a6504f617c825f027a1b74006413d88c6097c0b782fd0bba249c00b91b7027a41141e682b5038600342f08b4d03822d2209ec2f507a60c6a079c6190a3a1a7a059c181044a21ca003c1ed128e185409e89f30926187c47189c900e607240eb8ff30de21dcc23b84310dea1e1c37b86e102e20ccc09f862d104e165427b8f450872131c06681c513ae03a418380b30dde1af48dd80f3000e12842f181bd0ac2158c4fa87710f363b940c3850313f616e485841ed8c3e07b42af8ee90b2907b630f825f13ae185435e82ad139204f44f985bd13be07b40378f1283db187c30a86bd04be275c4e4813d13e60ab42de89df039218b432d87bf0e4a1edc3a187290f7a1b8c47180cf03b603a4110823d03c607b412489d91f3e1a8c179826305be2782156c13d13e6122c30a41c9855a07244ef42ad8c2a0b1c4e441c98c2a07244a389c9059a162c4ec41c98c1a185209ec8e30c36187c4718615139218244a380730b2a0d0c9508f4513ae072409e89df0c863b8209ec2d10c5e41fc09e81ef0559141e28285070a95185630a861f93ee10bc471461593f218544f8814711c6186e21589e28c2b106c471460d85a22722304c9c902a205e40f1860884d70544973826b2175182609789d88be3368472d45ed808e452478b91650be1151e4e88419139507fe2a381fe8553145c1544573802e15cc3e3459391061354266893c8ab301147ab83bda2ca06ca134c29104d10d961de8364869f17bc2f6824a853f0d3c18d802307ba040a01ac03504c10a065b6841681ff17cc14e82f7050203fc14f81790be60a7417b8281002a4604202800c8a430e24006450f8bc200321f0cfbf00190f76127823287a7003c006439b85621564105801d06790d3e128920c851305cc00641b780be411a06dc5390606148203dc34f00f609842c280db05f222f414481e681b70d3c03d82610b02161417e80db05f20f4c06181b724290d3e03d8091069e08b45a9804709d90d3e1ee81b3094a01ec13085dd07360a24048852701b60bd417c834f06360d747cf8a8087bb06ac1e9c20f0737098403d82f5069e1fd4130824305ea08fc657834f846621dc5a6858504690afe1728f9e8513036c107810d87a6164a03dc0db00f616c414483e107ba06dc257407b85ea01ec1308ee90c120be417a8d15021a08d430685ab0736053c0a8834f057e0b345694235846a05d41b3850f0a2e053c4f3410d84c2043443b460d8162147a304cb4d05ea01ee7928608806f00dc168807a806f00dc4d240db8c1a3efc68a804925a2036c0448b4d0c2a40141304615802e0bb48a18899254601f206dc60d1f7e345496880db05da450c9518a8f2072067416682c705f20d3c212890481b7036c7a282608c1b4b44868848f0a0e01740d98ec10c17102c20f46098466147a1aac355080e3b6223fc64d1fee1fa2092c011003611fa06dc0170392017406d812487c30f8414445ff83a610722fcc6330cc516be0a887090b5e3cc22f5c5f5109917261218552896f1b4c25b45b79ae2090c652419f833e0a36029828b0001067e146883c82c305840b2819e89e3170c34643d58b561fba144c28915cd0f4e1ea83d319790a2614484f08b63083c10e8db48b57083c10e8cba87c316ac11483e10fdd16ae107821d19760f846da459f84aa49fa2cac8e3083627c221ac67704cd0d7e0ef843485cf0d7c33a4277850e0a446a98d4b06be3532134c29300a5042605a89ea80e3162c31c82e7021201c484d83008213053c7d486ab0b2a)) (q (ReplayFast.packedGroup 6 0x76c00b81b514c60c941938a710cd60e644e884c9030619bc20e86fd0c021ddc0d084a91fde28d4218839708ca2b0c1a4840d0706012c60c833714223f7c2d980cf060a29aa1ccca63036a0c9400b84e307d60e940ef4373802e0dcc1da80f303690dce1b98963036a005c1da800d04c2021404384cf00460794531437386e60bec35b437381660dc624c82208037034c00640118022006c100882c86df09ec30483ac85c7463c0184025885610a446b4005801a021c1b7800d010a021c03880171f9a001448d82e2800b15f40068071002e001423c8b9f0c2100162c282730b0615f400680711f9a005c1b880230192009491a80050bde04d41804371801a021404384a086df003403880850526005c30b82e389d6008c26742939f9a07a2139c12906e5082612280290a2609720f5c2732165034e023808906e2034a028c2430929010e028804300c207aa021c051008607ae6dc820f1cb9010e02181eb1d62129410441eb80a2087472e405180a2178406a408b836a0f340f8405180a2010c2f440519d0a3aac0218d2d16760dbc52383f509c6022a021ce5d00a20a4c021805306b20e24742929b041e36e48038fcc808709a4029835903d613fc74280431d623aac94d81691146083c0cd8b4d1b72415c0308209a0021a9a028c05104120a4e75882df0cce087e10e80b2841305cc0428047070e03046968017047a37cc052825b05c6144a060c12902e6011c18680c080a3011c028846f0111010e72e821d03d63a141ac80432536014a021c1eb1d0a010c72e8f991b72087c75541eb9cba0d6457483891d560b7c7498eb1051a08741fc87990f421d7438d87e100a63e646dc889d0aad0146696809106b2011c044805d00be3e646dc820f00a23ac42f08e851676082488a405186b214ac02840d585be199c0594051808e02240318e9300a200ec0f580d50832083c01d805d00be0f44104c28504110a362988c56841306a406940e9841234a205cc39916a902de27084e5016e097c53e84e109ca001c26c8aa7063e0bdc54940b7816e02e4074419f833e0a4c14643a1907219920c5c5430a56062a1cac39505fa13441d043cb859e02ca1d0c42511f90e56269842511b90df60bd8179010a15821b2c00f169a0124030802c868b011c1ca432f864a0c9e26b86de81e71384079430f89aa02d47e943098b0a2c9a178c65301650ba61e583a0824b005c09242bba0862a3a0d9c1b3057501d628b807485bf41f443282208593046c45e800c857b3b6490342b58a1a141a055c7e30155015e2c28056842f03fc563401f803a007a019c04b006507ae10b81ea80830c2402042b1884a11d2114c5b1045109ce0a784ba82ab07540aa41df843211b2054c1df015107960f28414844b09cc15a420b8d120ac417441f38be2087457041dd83ae08741078d308327164c2f3842d123906160ee8511030a082a0c5c21d21fa1f820c2c5170be626aa0bbc0171f3a0e8c81081770a0a0cb41f681850d562afc25e8403057906161d18ec92532071497641778746064c3ee82c9065e0faa0acc2e110d104d600b8191010e122417840e9816a242a05cc0b9016d02ce09a80e913a62eb453b88fb016a0c3c12f8a13019e0564521903101661bf20acc159175a29dc47d841b14ca10ac528817704b63ba41a18b53001905de5d68a77026a29ec07489d311f602d420d8a65084a29742158a5104be284c2e186bb061e21143418a73030619bc84383110dfa1ddc0c284a90cfa307c2388a6c82b32eb453b88fb083629942128a5d0856294412f85c3108a07cc0bb8159030b170c77480830d0225220acce9904b60564774417781d22eb453b88fb083629942e192c3039104d60bb88fb026a109452e413591f604d447d8185085629420c2c25f142623ec07489d3016a211424b818514e60c7c17b8a42830b137427840e981d2297421288fa81d3211447d8bad03b610ac20d8a7714a229942e182fd04be0bd417c8a7b1426290c68081a50cda089427180e9064e29cc2658185072e403a074c18b044a033c0588f17068a0b7c3a486e30b3a03a21a2c28720cd0d064088ffc865302c41a28fee839f268c0e7896f03c6256a0e7c8cf039e0bec17c82f3134e001c3d8898a839f073c4c787df0681073e1b2800d065226741c3930b0b0a43ec97188cf05f2001c05a80c712b6097c37282fb006e073c89a8cec86cb3ba44ce83298836233a0e7c805098e0df480f843f039e42741b2852d0652189c22f436586fa172483840df81be0d9428782c185820e4a06fc41f0b860d9420780df091e0032160d2d10092005c16083b511e616f47a242c1a5a2012400b82c107c2450c205903908fa0d7c2538475033913de57e85de894f15c47a2447d8982146a205c017169a022444c805f00c243ec15d803704410f8617680fda5a203f2160c50f140a0b020b2c02713da059421c42c187c211f4333861708ba177c00683850092005c176827508160d4c42f89a3094e0b045b98919085e2b42253c45708ba075c08785db000d11f628786670a7a13da1b2d2d100190d7e23e892c86470124044432185da112c1f5411b817a1b440d3811b0641087e29484a683673e7c31e87b482a7183c1af40838af62cca02bc091010621dc29385e10afe15e400b865f02a609ac86e8057030e0fbc3064057802e) (ReplayFast.packedGroup 6 0x27b212ec41f0b860974022929684bb015c12e4267808e144a12ecee9083d095e25c8de906d219d2128c5d506ea12e20d3c36f09cd030e06181a70801092e02284448473005c27b42178ca61dea104c011071507de023808d0166022430b81e902e60014127820883a304a406941b1831e2af41d5417f902205e20b3c85f0b5d05362958aee804b00940e841259126244a064c91709962442027c1671f52005c0278141024a05f442f804907122a84333853d002e0e8413082930191013e0a6804f009205f20a6c1b1066207dc941814d09da03440be885f00f205fa0fbc0170046007426741b18cce11742c5416783ee03ec0d8845d08a6199c48d853b042e059c0a6c04f002e1784225817b029a0cda10bc1f708ba148433342038a6a16520fbc1f70be605e4310855a83ef05e40be885f0cce246c0a88b5302fd079e29a828c83631f4422c85e102f906b60248404830f0a8c8d78975097d05ae24e81c7099a27520a9c5650ad202ca0a0c45d0a1e199a005c00b064a179a096c94f080e096a08cc3630bbd043602490b300c2401c04440f581ea0f6c1ec8e5681eb33c41eb8cec811f1f3c14882871aa90206023808d00c221dc2938129002e0bdc04084d90cee098434f8455103608e427540818a4e0a3c43b819880fb168c339402f8232298a009c12d01464a2a008c02f0022004c29c91ef0b121d947cd800d0a1e09842a78b4d048e3f941dc8381008a0ffc202402f80221774287807d002602040068b4d028204f482b810d070e0c0c29c8017010616e407a85a306b20eec12f849b07ea11340178de90d4a065a017c28508d61ad410b82a1005e37a42ea867508720c74360808f0ea203bc3ae86cb1b11050600b85dd0606020404180130a1e003403e811781ea168c45e89ec821b400c49340f5969a0fac1f7803900be01740d6905680fb03d4287810d19ee177418180170a7202040068387175e004c008807d022e00dc0a041179616088203ec0f50a1e043467b8081001a0e1c0088013207601f408b90fb0441045e5a681e704be14ba03ec0f50022004c03e410d810200342bd88bf002e177418180810106168c3f180f50a1e004c1ac80110a72045c4f6816f0baa37a41428217054210e40b481cf0a4a043422682e2822f190c03ec07d1bd103d6006801317250046008801308c502a64da877e8053009c6f4816b13d9004613080130a6602a432e801101ea00a4123800c81eb004c01c800c80530c942be83ef048a00a432e8539030e1f8c12a82b6815314e40068e3b00263f9412385e1001e2d3432e88bd09660fd41f780f50fc645c412b84b50e39020629980138102004c30f40818a720204009854f0b1a02a40be865d002e212c30784550fc6417c0fb92ee8153153c116805706990206009808081374a5c0d8840e810314e400685e10cbe21dc040885f081e026c2c6858f0a9a092c259841e810321dc29385390cbe178400b8047011a0d4c147805d01364acc2c681170a9a10d404084b51701026e02b8f9c8103020430540138136004c00b8539022e00341448699010a0df430982670152253410141178a7204bc7e1834f0c51026e2be85850cba098400282510c29004e0be80850026026c03882928137004c2c2857d10be005c0a9884b0ce60982009c17d010e0e1c1c4808506b2004c2bd85dd002e036c18180d110be057c29c825f200e124476c8aa10c8a01d410b8235139e02bc08b85f7156e1184142915307760974171809b24ae08fc1078dbd1ba61c7c6ea42e3a1fe14dc10781d71f8a10f46fd425d85c616d429b8fc5087a3622009c17d010e0e24042885f002e14e47cd824723de05e4550881104c20ab412e801321ed0bae1f8845707dd0b8e699823f1a5d04665ca82d120c900c608c855106b20b8c03280311f8e14ca171c11906b2003424f805680630d6c08c83591f4614ec801805502320d647d1853b0bba0b8c175803085c704641ac8fa30a761774959893900630e0c1718031081a0a0c4ff864301550e0e1ac92b706b9046608c835b86b2187a08cc11902e3015c006411986b217741ad853b02e2400c1cc800d10ee4acc08c801707061fac22f8465076e222c2a58819025e131402e8b2b139d0e661ad817106b2177400b83830232003429387eb08920e643548630873311240a8869f089e05e21adc3590c0a1a6c1cc83590b1a153c30286772566177400b838306b60d642c6854f0c19046629c84f9002e046407a43998a1e0fd21c1c5110a2e14243888c2a86e73e4c331436f933e12c48828a7e86ab018c1e2400380060d521a4c22f1bd10b3e167822086531474491430f808a40e45b343058ae22d52161c1c510be1012123c2c5070e0f72088c36f077d012e02580b3058612644b1848b14d60dcc53c811109aa23e40ed84ed021604bc5118425048e480452d8a410a0229c2161c37314f2044426a804b01661f5c3c287930586288c34a8f770cd629c45dc830503690b0e47c837314f204443eb87850dfe076c18782f31481044608882f913a104464e8804b0166288c08882cf0586258c8048a3482230dcc53c8a23009602cc30188f90222258c2208ff10856132c52d8a4f060a29c2088c37314f2288c4e8804b016604a480382f5146a04445204305865e298a0d0c7050e9a0ca4337404b876a0dcc53c86bb11f2))) (q (q (ReplayFast.packedGroup 6 0x5c1d741b7802e0c12079c01701e506b600b837c8323005c1644189802e0d9208dc017023504ae00b812a8107005c0414187802e16e20c0c0170b8d05fe00b857082ef005c2b04175802e06420b8c0170bd505ae00b82a88173005c05c40e7802e039a098c0170261059e00b81de82c7005c1c84161802e08ea0a6c0171731052600b8206828b005c35a4143802e109a09ec01709f904ee00b8aa08273005c3684115802e218a089c01707f9044600b8188821f005c40f410b802e2262084c017103503c600b81c081cb005c404402d802e00b2067c16b038e29d2018c2971c6d006e00d80112286006c34c869d002e033a00dc2fb05fa039400d825f05ee177401880d50d0e00342f08b4d001e08cc18d89ed00a237a42ea864f1f92014421c819f1f75039600d85dd04be0bdc06a82fb01ca08d44f68051021210e414a80f08213035402881fb05c203c60d2864f1bd1039600d80d502e1014602886a68037006c17b80d50cce0a344f68de9016f147c17884b880370bec00d80e508d20bdc06a800d0a66199c0078b4d1dd203c40cf81a50fd6120405b83b303d903c6774831b022217042cf91b7240d03963f582f705fa00340078b4d033206b200dc2fb003503568a8861f002e125c34f80110471033e57e80588183053c11782bf06cd01ce03989210212030454f892101aa2be403989eb0cde106c57586fd0eee1d0c94480cf16020bdc56e867120b60c7c0c08f0f1b02088c5418acd04c60e5c78883b0819f030454f80d515f201cc4f5866f0e0a1f3437e877701ca0b1494480cf0cd63fbc7bb839715fe013c1f540c181ca248406a8af900e627ac0c180cf05f604bc58080c109da1aec2ff92190c02013c92740e581aa2be403989eb0306265c07880b122e62bfc07282fb0fbe465c06040e581e2156406a8af900e627ac05889971242060c0ea9289019e2a7c8a4810f171a312407281d681e302444cb892101aa2be403989eb0306075494480cf021233b45b88c3f01cb03940b04073858a01cc17e8b0080e7005c1a0807305f22a7a039c99701aa2be42658921019e02440258073059631ca067c2c501aa2be427189eb030624840ed810b16021aec26388951f3a04249568861083a1fb437e87030e0a16b42d387770dc23fbc25483970862178c2068a83019e0c443d4813901e211c4089816308762bcc3b8879b090e422c24181490a060ccc57f862b03ea16ec32585488227051409d814315e6265c5668f07200d042e49084e1185d03564908c2f09ae05da062c325077103064f587ed1601026e9688fe4812b0fac1fa80a308d20c5c22f84df005a0d1c45a407f886e0934108407b808e11bc060808880770bd403d803b077601fc12f8003010a0c2411a816d00263efc77488f3045227b41eb9153095d01ee01d83bb00f60c2412e407b80fe04a417c807b04be07ac3c6817880f7097c01d83bb00fe04a417c807b200e109412c403b80fe0be400b803b012a026c062825f05fa0bd40f5834100f628f2062c3090005026e17a8110812b402403f403b807601fc094801702fd00ee06f807f0252075c0af82f90336005c04d804510f61f2c062912925aa028404e83590076062404a8597039a454c3a7846109e61d443ad87c306a23b6c08987cf0bca1274174409b84be037c03f85d3000616644f68359010a08bc17a823502ea191c2c28147233e026a03fc07f04be0bd45a688bd0481026e03588b90ad901fe09e807f04be3ba42ef88f30b3e01ea03fc091117a318a009c3bb002500ee094808502cd004e0098f252515000e048807f0bd2000c25c810b007608dc08c80d50522026c0af81151749042e001807f0bd212e477481b704be029206dccdd04863892052c0a50a460bba03fc0031dd2046410e81f0807717a403f80db054200ec2db40db80fe036c2f4810b08720a8c0c391af0b8a149c19e410b825e024206acca9048635da03fc09b0006042c0a68243045201fc06a803b1d5101fe04d8003029a090c114823d007e042c06d82850232174c29582930086193423f82030a8a36ac03f8d84852704643f087170e7a026c001814d048608a408582850122057c14e803b05260b4c70f4293848608a40af8ef51b19053608580db0bd2026c00181190b56053465d8249052600ec65c429382160a1465f807f0c9a080c65b414d800617a42c38119013616ac3c787150d8a00fc04885d3029a15142b7847f0ca60a4c14e8d228527057c142878f0e2e1cf438a86c50ba615142b782d30ca6336a0a6c0030bd2161c08c809b0b561e3c38c8f5b007e036c142809102be12e40a6910719b905360858285053a01fc68c8a011a3d00ee14e82850bd2026c00181190122057c08a85d303ba00ec2c38c97193632a42a282a70ca60b642b7873d0f3900ee2e98243007634cc0a68d76822b00fc149824304520a7c77a80ed1b6a158c08a82a709f63d2a14fc5d31b1a05347124293807e174c2d58587218e03b46588cdd029b1514329814c851b097c11a423785ca0a7a06dc09b00062cb4048409b8982000e2f485e101b60fbc11b85c3252e011c04880d10136153c00142378bc2015c95988770771036e20f85c30bd2015c95980910136107c2e19297008e21dc2f08091002e153c06d8571181a4b7a08cc5e913da08dc43b8118846f015c9598877046e) (ReplayFast.packedGroup 6 0x43fc114820700be2d340058319089e3c5c1fa405f810a05cc4dd810b00be27b2041c38b04de2e72029c1d700a6020c3278d6e842b27b4148843884270bd47bc421189c61182106c8db0b5203f20a9c1530b5201ca068c8c7085e03420a9c073085e249200ec1530095000e001801c81ef000c07b416f800605ba039c00300e500960018024824b000c092404f8006013a040c003010108260018328805f000c01742078006091a025c003009500d6001803483f7000c2a341f58006112a0abc00302ad07c60018bb883df000c18a41ed80060aca065c003019507ae001827483bf000c5ca41b5800606d20e6c003128102660018098836f000c176419d800624320ccc0031705064e001836a8323000c1da416d8006298a0b5c003234d04f60018f468273000c7ce412780064192090c0030b1d046600185d08217000c13040fd8006235a07cc00313b503d60018a9481d3000c4c640e7800625a2072c00315a9038e00189be81bf000c59140d78006244a068c00312ed03160018ab48183000c4d940a78006252a03ac003127d015e0018ac08083000c4dc403780062aa2018c0031381008e0018aba8037000c0128325039e109421188d6800700340188003064a00c400180370bbe16fc00d80230082070c0f64041806e00c400180230bbe16fc00d80410062000c01183ef006e177c2e0825f0036021405382bc80832d340624037800600c419280310006008c1f7805700362d1c01b825f0022177400681ad008205cc49940578062008c287825f07de2d1c00680310006008c01b85850af6015c00d8b4d001e25e400880c50a4622d403a8933008e03c407c80e5044a066202bc0310006008c631403180ae008c001801b018233dc50680d1033a143c10b80308183000c00d88f304be015c06b80d1033a0b4416381cf041a0304006814f0046021c0428a0302da177c2c080e681af000c18480030036067406b822105620d7a06bc0030036097c20488f300461fcc01b819d001a177c56c91b7041a0b1c0f78d9f01ab090c65940d18612000a05fc59119c9000e001800c80af0034011800300363b8c05f8057002237a402889ed0c9e067205fc00300363b8c001801b0046147c479403b84a237a2011c00d0bd20c24006803b1e7602fc06a800d006e15ec2c0803b008a177400890570126008c04f807b200e15cc0938300817f003401d8f3b0036415c063809f013a177c76c85c1064a481a053c0a701c5022e028864b1bd100c615582110f0203a200ecf9d05da02f405f84e3003a00b4006832508de018c10491fa803b0bb42718f9d064a00740908317002200c2024c0bf032100c67ce82ed064a0c8495f89ad08f5002e024800b001a0734008859900f6011421981d7045a00ec018825b05f22432024c00b001a38cc02481191c6a16642ec824b00e5017e12781ea809338d4024824319c6011489281cc809338cc71a85d906b2090c6718045039a3c2c04981d705724514117803f1bea364414587a6801700340fa80fd0116017c005804907ca0c9404686d51f39002e045805f07d20f949688647044201242f0928f228600ec06a810b03be024c279800b09860f4c22980d08017002c1ac8b0280bf022c32382210bc2017c06b80df0bc2022c110864700be4b4407a40d787ae0f04720845701ad03d616283b505da0b0417f83c103f5017e024832b014600ec0618139058600e4048805f040d022e2f081930116037c07a83db08ae05aa045c64703e2084c0c9832507c64b442f09143207200ec1108049073a21dc045855d095e08e419683cd1606181c1d4868b027a07cc22e80d08327191c0f8821325a21784225817f1fca103c93f821507c60c9419683a30fca06d40db84af1ec2064a10ac2c5076a0b041ed83d484270884048832300be0174085820785023f74225410b969a4b4402485e12286081c0858ade83e328340f8821325a2178422b83f105820b12109c2eb01bd07c62f0824302d503f6006804901fa07c400d83cc83e317848a1866503e24182103d2d100922d34085841681fb03f422541fb9b2a084c72141f5801a07d42f081fb0cce0b7c101c32520ba006c0ce41fb88ae146411041f5809217841ce8229011507c6192819c809b0134892416382c605ee803853282c714cc0b186430c61058e162841f0b8614cc0b1814f0a1605ea0e5c55f0395069e0a782ba815302a47b4411b817e046a0d0c33f086504e60948138830f1abc1cd4043808632520c2c509030902b620680ad027505c612a820a82df0a0c7ce416b879e085444d4081810202420a2c30904e5050e0d087cc822f12141c740a5808a0642041c4ab03ad00de05285810fe6006c287800d001e2d341c3803b0bba004482b903b02d6020c08b816f2396011c0a2844f07ea149401b88f2822f00340098221022e2c2a052c1510b02006c12f8f3102f202940428387262640e40b881428037069c00d818710be3d141c38ee8834f006c0c3817c828f4b0c82b401b9dd2006c0c3850f002211a200dc50f030e170c00f800d001e2d341c3803b00720044985891f16fe051c00d81a681eb03d406f41878b860d1400641478b02051c0418187074a195c1f741ed87de186c25a4017802e0f0a04ac017012906c600b81b083d7005c13341df802e0c3a0e3c017074100f600b803c8383)) (q (ReplayFast.packedGroup 6 0xa5400f82a3002a1544085806505e60954081833d030e02ac0dc401589d2014421c89ed052a007c01980010616024403080150822058c8e5403389d212e44f6802702ca37a4333817d00663aea021c2530215010601981ce806300c48a4812905120812018c133025e0e02016c02d031a027c0e4402d801a00b417a82f31e7646642f483bd018e10cc04e805504e2165c76c810b0062004401bc325010500c600f819f0002064c2ad402d85ea0034201838108661294002810a804b077c01981cf20da009405e810b1fca0384206806d04260572012c033039e318c012401b805a01040198037014e00940e784e300360fac17e8031099619ac0ef83a5072e0be400f82f501d2059c6c080e30eee1f147bb403783be13340c1802b016a073c012801b006e00c435d9093210e1bf43bb8fef09520e5c218840d25d6039c0608471062100de01580b5099a0bdc456866f01d20e5c1bd402d805a00ce212802b81fa00dc012802b118600cc46a84cd03aa010c46d832500ee22b417b80b1072e232c6c089dd1fa5010e01588c30066235407e814320d100ce07e8423005b077c012832f039d00ae015800f831e136c0068401001e2d34089402b8056009417c80fd0846077c0e7801b09c600b41f5861d0c1e05341d2811504d900b60ef801b005a138c631809523f60c5c831803301e20e32015c0fd005600de21181ce8057009401588d5065e077a015c8d9006e234c316819705f2007c17e88db0c0603f433584cb00561f343c584470376175a01bc2f9003e236427182fd11b6180c0d888d5099608347538eaf00223ab43298e5680570bf446d84cb0cd60be400f8f7711b1008e7b38011263d007e015819d0216007c7f181ea803f003408585cf009600dc0cd812503aa008c02184cd0dfe1e140f68fe52542007c0a3800916a603142d581e9088e069201bc19d0056035c212803702163f8c01580f905fa015c01184cb02160bd407a866d00a6067400681d103da017c7f292a11ed62d4c300800080bf07b428a92a1200e0662029c1db0056035a021c12501f219bc011403f8012003201cc009012100ae217802b03da06940f5819d005a243c197891101e6245c192803901a22e1409f821902ce145c1d280b9081a0fac06688ff09c60c1c77e81ee807306740f581ed0056069410c817f02ce145c05c402da54a0ad4087402b885e07ac0f6819d064a00ac1a1928120f609b4221838d120a157c037801708420342015c42f03d607b40ce832f122200b401584cd007100ae0f681eb064a00b44568397085e191c1ab819d065e244401587830eee360417b8906805700ac01cc2fd03dd00b6217864706ae00b40f581ed033a0cbc06489110072138c7534039922e19ac0aa81ee805b10bc2d48916803b095408c401382ba042a005c56b00390006004835900160b7c00983250012002c16f805306b2004c0008385005a01fc1c282c0805b19342ec818b1d1d0006004800b0ca60d6416f8013070a193c7488053007e079c134802d0ac612dc07580ef01da1c4c75180011daa17f401c8db724860a9404b827e807303dc086402d8012002c327835905be004c1c281f3021a3f940fa401384d2004c32786531d0643fc11f81f3045e37c2009c2690026087432690ff1cf5004e134802d1ced002e00482690cce0d640058013043e39dc754802da1fe08fc68a822f1bcd002e00580138cce080a005c00b001209a43338359043e358c6bb90ff047e07741178d4280170024333835900160e140858fe5024d002e0b482690cce06941518013043e002a009c16904d20694861875b0e820b5c152834a801700fc0f38a851d063a0402283bd180208fc7388dd9020e0284016400986b201bc00590c30ea61b1429b805f03ae0c6411080130072022472c80a5050a023c14b804302b6367c114854108e6191c05d91b7200e065c1f383bb0026017c0528039050a023c0de8dcf00de002c1ac808902b608a486187511daa39646cf85450632075c14b804301fe1d4c36284730c8e02ec15281f9044e052c00491b7165e3b6c1c5912d07ee0c9c1cf915b1c8a08449428460817717cc0de85fb05ba09f40ca80ba814b022401c801300160d6487f815b0451022601c801306b2002c86187570f221d443b58ed50a6e017c0eb8221070e004471e8e5d052e02240ad810b1c96367c1228fe5033a07fc15280968073004c1ac800b21861d5c3c887510ed614dc02f81d70632088401c8387040e00441f78e5d052e27b4044825b03fa392a01cc039001643fc4f6822f045100e6142808f046e27b2009c0130072002c02f8319021602941c3820700223f941f784ad129e27b2052c24319dd00e60228039224a02940494039808a45941de804500be002c18c80390586042c80380051db2020c0c9820700222b5a009c00b06b2017c18c85d900261c3c11f80bf01a601140ad8d7d224a1f648c38093102a0fac10880d9025a04020adc05f00160c6406ac26f200e128a069c0bf06b2002c2ec80130e1e035496d89ec8027002c18c8012817f072c00540899f8a2d1424990f480bf085c121807b06b2017c069800b21861d443ae80470112018c7cc831904420f54659820702b602fa069c00b21fe0a14069421786b2002c86187510eba017c02382211f3202246cf80631c7a034c44e82851c96) (q (ReplayFast.packedGroup 6 0xc0da838702ad000e0f180150006001c00f82f30012000c10383ef1ef227b410782488013000c2878015000f08a412183d48007000c01f800a800717a445e8045000e031c0619125200e042c96a82790005001e08580450236024c042800700f61eb416190071db200da003c00b004e064c0228011006200b400482c3002e00bc8038298800300040058019003a0e540078007019e0cbc0fd400f85f2007c00d801d09960e5400583590032004c02580150b52042c01280b3004e2dcc00785cd067228cc17a8325147e0efc1328e251c160d846c64025893200a200ec03b0002237400d800b00260be400f800d088200e401e80b316e622ba00dc04b003210bc47e40018032006c00088fc8037004c00581910002076402585a9021605b49508fe311ea23dc24683c88033064417d84e1003602cc009801906e1006e30c8372802700ac0128945000300040064009870e00ca000c00b016a10bc0008027002a066c085804b0c2e0f5402282ac800310bc000800b016a00540cd810b009600240e685cf1fca051c1c383d4801310bc005804b0216106c03780b5002a074c00487d70fda1e240df901880130024009801b010a021c00e8127058e122c07291b701bd007607080ad02b9004e0af82d1002605aa000c035001602d40cd800d05ee0bec00e801700021f4c5d1401d85f6007c018804702b208dc81e801d0ea900f60138018806b005400880b5006a0f5401dc42f009500d6006819b002a011408581090559007600f80151f3e053c0d381b301fe306400e402985f20b3c00f4027801a00442878387040e009c0148117002d00a6014808502ee17b41f740299f92012463140278022246c01182070b06143c01383ef0092011404985a50079009e00882070a1e009c00b87df071d009e01380850255009e2c180111f323e5c02e803d00fa042a010c1b3207900760288439052a27b2009d2a1024d002e0858013003a002c3238121001a17a45d2813d01362ea200ec1b500e6004c2b386470242005400e85e9045201ac0a982cd05f6007a00ec0130c8e048400a8c508017191c0054013806a004c018803b005200842ea801d008620ec6f4835d06ee2d4c01340438052004c0188035004200742ea803b0cc20de425c930305cd008601a8013006200ec014802100220a8400f82370046199400680430c6e0d52021ce2b152e0a1c12180db1c3e0da470940218076010c33086330c6a00d429f8f890052473c95392950041010e01a801300620034103804716d226a414740358026050401d4013801a00ec009804f0121004e01a801f001a004c008803b0052042c04888770a4e17a4038826b246a010c1fd806704ad010e98182771c5500d601d86210027004c1798043002a013402991b700f200a409e80150069014e1a58012809b005c01d801305e6010c00a81c3038a0c4c04c82988027007c0cf8237002a00a4009813c808700ec0148727254e19842098633002e1f9c4f78020807700a4214842b00e900a6104802905f60bdc00686190122149c040807104f6005a014c153021604e40da8fe50052005493d4029802a0244031826b218208a200ec01100750056117801d13da00546f486530c9e014a00ac00d009a00a402a801508a217840004015803a010c00a83ee80ab005400e80430216094c080802901220e740bd87c907e61fec082405380a2004425c404d809a08bc00e89ed0086005410e821b0972172c013404d803a08bc014843913da0134142805500a60b6c39f873d0e2e11dc92e8de1047a346a029c01d0086005402983ee80ab00a400e84ef0165014e014822f003a057c0c48164809b007c014822f003a0852014c029008e0032014c043003a005408f8015003a08bc02689ed003e017c170859f01f600a40e08025026d013614d82a1001a01840d18f968087005417f81b6808308fc14382911a6d007600e8041006203540064041893e003200ec053018e00743e59129008614f4016833505fa0f7c00f808f0082061402786288083013402184a3008208fc0544053801a0c9424f404388ba0076085822f006200b412a8253002e061c02c810302e20cf415781b903560c3400e922708ce0b5200ec1af22c9005e151819f003d005600a8017014600340309057008a128c08581490222094c02a4017801a13a44f680170872005408582531bd205a400e802b085e006a00ec06102f2401c0a892b1006e05ba00bc01509d200741d38031002e00442a8810b0506019412a820100b605840294017803a00541d38043002e06a40348130802f005400e83a70086016c00b83a300ae0bcc0918160802f01840238f97002e023202bc04309d20074018806d04aa015a036c4e9003a00541d3803100b6103c02984f508b6137a02bc4b9004e0dfc1fb80cb03020f1c1c9820908ba022a019cfe50215007609c8033003a13a402b805f806227b400f805301f60b8200ec59b0aaa007202bc4e9006204bc7cc802903bd00ce00a8325002a00c42bb40158066005400884e9001a4b541a480b713d900ce00a8011001a01840f44019803e00641e54015802a4b54006401589d200cc00a805113da12e4326810b04aa094c02d8053050a087c2098fb109723b2c7c0867506da009c2a1833a80a727b400f820b05c100ce103800c802b13a44f680510872) (ReplayFast.packedGroup 3 0x1a0014005803f0006001c00480010216003c00a804b1f3e10bc12c400f82e602142f6804701f605c401081e1046e06b406e8175015d0026002801f001600fc148828704d200042a98179011e4c340d08040800f002c0018647004e001c000808503ee042a003c00b004e199c1158023000a00040a2810b0602154c09a4005800a04bc00040058006002c002838502ad0016005803f000e000c0048001010e0214085885f06b20a1417d813b03e2001405990ff1cf2194c740400980160004001810b010e04740f2816c800b001497d8231038d00060018000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30877 : (runProg 6 (evenMask 217) (s30877,get4 s30877 0) p30877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h72 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5170,Z960,Z960⟩,⟨Z1990,Z6588,Z1990,Z1990⟩,⟨Z2965,(R (R Z7576 u92 92) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z166,Z4468,Z166,Z166⟩,⟨Z1286,Z5464,Z1286,Z1286⟩,⟨(R Z2237 u108 108),(R Z6846 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7766 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4804 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5787,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2518 49),(R Z6999 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3454⟩,⟨⟨(R u15 Z621 15),Z4983,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1838,(R Z6124 u92 92),Z1838,Z1838⟩,⟨Z2685,Z7303,Z2685,Z2685⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),(R Z5230 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2042 40),(R Z6680 u108 108),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u106 Z3007 106),(R Z7626 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4604,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1333 94),Z5549,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2302,Z6892,Z2302,Z2302⟩,⟨(R u63 Z3237 63),(R (R Z7835 u108 108) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4865 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1736 u42 42),Z5816,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2540 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3505⟩,⟨⟨(R Z694 u30 30),Z5024,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1896,Z6264,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z7342 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4232 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1086 22),(R Z5255 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2112 106),(R Z6729 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),(R Z7663 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4732,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1397,Z5585,Z1397,Z1397⟩,⟨Z2344,Z6933,Z2344,Z2344⟩,Z3317⟩,⟨⟨(R u15 Z524 15),(R Z4902 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1789,Z5914,Z1789,Z1789⟩,⟨Z2594,(R Z7077 u108 108),Z2594,Z2594⟩,Z3587⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5055,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1927 40),(R Z6344 u118 118),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2837 127),Z7422,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z5286 u84 84),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6788 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7736 u108 108),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4758 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),Z5755,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2391 106),Z6970,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3395⟩,⟨⟨Z573,(R Z4932 u84 84),Z573,Z573⟩,⟨Z1822,Z6044,Z1822,Z1822⟩,⟨Z2656,(R Z7132 u108 108),Z2656,Z2656⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5129,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R (R Z6476 u92 92) u108 108),Z1943,Z1943⟩,⟨Z2912,(R Z7477 u118 118),Z2912,Z2912⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4092,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z5184,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),Z6608,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),(R Z7592 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4512,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1291,Z5511,Z1291,Z1291⟩,⟨(R u48 Z2247 48),(R Z6874 u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3188,(R Z7785 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z455,(R Z4816 u72 72),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5793,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z7004 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),Z4992,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,⟨(R Z2695 u84 84),Z7326,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1031 22),(R Z5235 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6696 u118 118),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3013,(R Z7632 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z237 65),Z4628,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1363,Z5556,Z1363,Z1363⟩,⟨(R Z2318 u47 47),Z6898,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4870 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u106 Z1752 106),Z5830,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2544 49),(R Z7034 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨(R u94 Z703 94),Z5030,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1905,Z6284,Z1905,Z1905⟩,⟨(R u22 Z2768 22),(R Z7375 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4250 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R Z5269 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6744,Z2135,Z2135⟩,⟨Z3079,(R (R Z7673 u92 92) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z298 u86 86),(R Z4738 u72 72),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1404,Z5611,Z1404,Z1404⟩,⟨(R u48 Z2350 48),Z6938,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3325⟩,⟨⟨Z536,Z4916,Z536,Z536⟩,⟨Z1799,Z5968,Z1799,Z1799⟩,⟨Z2619,(R Z7095 u92 92),Z2619,Z2619⟩,Z3595⟩,⟨⟨(R u79 Z751 79),(R Z5064 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,Z6416,Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z7429 u92 92) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4388,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1239,(R Z5298 u84 84),Z1239,Z1239⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6813 u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3124,(R Z7743 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),(R Z4767 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1480 94),Z5763,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6976 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3417⟩,⟨⟨Z581,Z4963,Z581,Z581⟩,⟨Z1826,Z6068,Z1826,Z1826⟩,⟨Z2666,(R Z7150 u118 118),Z2666,Z2666⟩,Z3665⟩,⟨⟨(R u22 (R u18 Z882 18) 22),Z5152,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1968,(R Z6492 u92 92),Z1968,Z1968⟩,⟨(R u49 Z2930 49),(R (R Z7481 u108 108) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z973 18),(R Z5219 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2029,(R Z6624 u118 118),Z2029,Z2029⟩,⟨Z2995,Z7599,Z2995,Z2995⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4572,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u18 Z1302 18),Z5520,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2251,(R Z6879 u118 118),Z2251,Z2251⟩,⟨(R Z3200 u30 30),Z7795,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4821 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z7011 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩,⟨⟨(R u79 Z656 79),Z5013,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1868 u108 108),Z6160,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2699 u84 84),(R Z7333 u92 92),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4202 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z5241 u84 84),Z1065,Z1065⟩,⟨Z2083,(R Z6712 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7648 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1382,Z5563,Z1382,Z1382⟩,⟨Z2328,Z6919,Z2328,Z2328⟩,⟨(R u127 Z3258 127),(R Z7852 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4878 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7065,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3566⟩,⟨⟨(R u94 Z714 94),Z5035,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1918,(R Z6304 u92 92),Z1918,Z1918⟩,⟨Z2774,(R (R Z7390 u108 108) u118 118),Z2774,Z2774⟩,Z3848⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨(R u88 Z1159 88),(R Z5275 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2170 106),(R Z6767 u92 92),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3088,(R (R (R Z7680 u92 92) u108 108) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z309 15),(R Z4743 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,Z5622,Z1414,Z1414⟩,⟨(R u48 Z2362 48),Z6945,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3351⟩,⟨⟨(R u79 Z545 79),(R Z4922 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1813,Z5996,Z1813,Z1813⟩,⟨(R u113 Z2624 113),(R Z7102 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨(R u15 Z759 15),(R Z5070 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1935 40),Z6436,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2855,(R Z7433 u92 92),Z2855,Z2855⟩,Z3880⟩⟩,⟨⟨⟨Z155,Z4404,Z155,Z155⟩,⟨(R Z1260 u17 17),(R Z5304 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2193,(R (R Z6824 u92 92) u108 108),Z2193,Z2193⟩,⟨(R u63 Z3140 63),Z7756,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4775 u72 72) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1499 u95 95),Z5774,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2466 48),(R (R Z6980 u92 92) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩,⟨⟨Z590,Z4971,Z590,Z590⟩,⟨(R u40 Z1830 40),Z6085,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2670,(R (R Z7165 u108 108) u118 118),Z2670,Z2670⟩,Z3706⟩,⟨⟨Z925,Z5157,Z925,Z925⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6552 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z7487,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z5225 u84 84),Z980,Z980⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6664,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u106 Z3003 106),(R Z7621 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z206 1),Z4584,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1311 u30 30),Z5543,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 Z2261 48),Z6886,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u94 Z3210 94),(R (R Z7810 u108 108) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4829 u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z7024,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495⟩,⟨⟨Z669,Z5019,Z669,Z669⟩,⟨Z1873,Z6244,Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R (R Z7338 u92 92) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4216 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z5246 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u42 42),(R Z6719 u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z7655 u92 92) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4700,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5576,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2340,(R Z6927 u108 108),Z2340,Z2340⟩,(R u63 Z3266 63)⟩,⟨⟨Z512,(R Z4891 u72 72),Z512,Z512⟩,⟨Z1783,Z5868,Z1783,Z1783⟩,⟨(R u113 Z2569 113),(R Z7070 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3579⟩,⟨⟨(R Z719 u80 80),Z5048,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1923,Z6328,Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R Z7397 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4346,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R Z5280 u84 84),Z1167,Z1167⟩,⟨(R u106 Z2180 106),(R Z6777 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3094,(R (R Z7685 u92 92) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),(R Z4749 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1418,Z5645,Z1418,Z1418⟩,⟨(R u106 Z2380 106),Z6965,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3359⟩,⟨⟨(R u79 Z556 79),(R Z4927 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z7110 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5106,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1939 40),(R Z6456 u92 92),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u40 Z2871 40),Z7450,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3915⟩⟩,⟨⟨⟨Z161,Z4422,Z161,Z161⟩,⟨Z1268,(R Z5311 u84 84),Z1268,Z1268⟩,⟨(R Z2214 u47 47),(R Z6828 u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4781 u72 72) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5780,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2509 49),Z6995,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3437⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4977,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1834,Z6100,Z1834,Z1834⟩,⟨Z2678,Z7171,Z2678,Z2678⟩,Z3735⟩,⟨⟨(R Z939 u17 17),Z5163,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u40 Z1978 40),Z6568,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2955 113),(R Z7570 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4054 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5178,Z961,Z961⟩,⟨Z1993,Z6592,Z1993,Z1993⟩,⟨Z2978,(R Z7577 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z167,Z4480,Z167,Z167⟩,⟨Z1287,Z5470,Z1287,Z1287⟩,⟨(R Z2238 u108 108),Z6847,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z7767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4805 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5788,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7000,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3455⟩,⟨⟨(R u15 Z622 15),Z4985,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1847,Z6132,Z1847,Z1847⟩,⟨Z2687,Z7304,Z2687,Z2687⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5232 u84 84),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z6684 u108 108) u118 118),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u106 Z3008 106),Z7629,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4612,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5550,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2303,Z6895,Z2303,Z2303⟩,⟨(R u63 Z3238 63),Z7841,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4866 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1737 u42 42),Z5825,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2541,(R Z7030 u108 108),Z2541,Z2541⟩,Z3506⟩,⟨⟨(R Z695 u30 30),Z5026,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z7357 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4242 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5256 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2113 106),Z6733,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z7664 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4733 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1398,Z5586,Z1398,Z1398⟩,⟨Z2345,(R Z6934 u92 92),Z2345,Z2345⟩,Z3318⟩,⟨⟨(R u15 Z529 15),(R Z4903 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1796,Z5930,Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z7079,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R Z5059 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1928 40),Z6348,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2840 127),(R Z7424 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4366,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z5289 u84 84),Z1235,Z1235⟩,⟨(R (R u106 Z2185 106) u108 108),Z6789,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z7738,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4759 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1471 u30 30),Z5758,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2392 106),(R Z6972 u92 92),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3397⟩,⟨⟨Z574,(R Z4934 u84 84),Z574,Z574⟩,⟨(R u40 Z1823 40),Z6052,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2662,Z7134,Z2662,Z2662⟩,Z3651⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5148,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1955,(R Z6480 u92 92),Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z7478,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z5186,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6612 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2991 u42 42),(R Z7595 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z189 u72 72),Z4556,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u18 Z1296 18),Z5515,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u48 Z2248 48),(R Z6875 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3194,(R Z7787 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z459,(R Z4817 u72 72),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5794,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R Z7007 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3462⟩,⟨⟨(R u79 Z646 79),Z4993,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6152 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2696 u84 84),(R Z7327 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1032 22),(R Z5237 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6700,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3018,(R Z7643 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4638,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,Z5557,Z1364,Z1364⟩,⟨(R Z2319 u47 47),(R Z6899 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z499,(R Z4873 u72 72),Z499,Z499⟩,⟨(R u106 Z1753 106),Z5831,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7035,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3553⟩,⟨⟨(R u94 Z705 94),Z5031,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1906,(R Z6288 u118 118),Z1906,Z1906⟩,⟨(R u22 Z2769 22),(R Z7386 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4252 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z5271 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2167 106),(R Z6746 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3085,(R (R Z7676 u92 92) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4739 u72 72),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1408,Z5612,Z1408,Z1408⟩,⟨(R u48 Z2351 48),Z6940,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3326⟩,⟨⟨(R u79 Z539 79),Z4918,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1800,Z5980,Z1800,Z1800⟩,⟨(R u113 Z2621 113),Z7097,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3596⟩,⟨⟨(R u79 Z753 79),(R Z5065 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,Z6420,Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R Z7430 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4392,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R Z5300 u84 84),Z1247,Z1247⟩,⟨Z2189,(R Z6816 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R (R Z4770 u72 72) u84 84),Z406,Z406⟩,⟨(R u94 Z1481 94),Z5765,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6977 u92 92) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3418⟩,⟨⟨Z585,Z4966,Z585,Z585⟩,⟨Z1827,Z6072,Z1827,Z1827⟩,⟨Z2667,Z7151,Z2667,Z2667⟩,Z3697⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5154,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6536,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7482 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z974 18),(R Z5220 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6628,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u106 Z2997 106),(R Z7603 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4578,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u18 Z1303 18),Z5523,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2252,Z6880,Z2252,Z2252⟩,⟨(R Z3201 u30 30),(R Z7796 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4823 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5805,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z7013,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩,⟨⟨(R u79 Z657 79),Z5015,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6164 u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,(R Z7334 u92 92),Z2700,Z2700⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4206 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R Z5242 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,Z6713,Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R Z7649 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4686,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1387,Z5564,Z1387,Z1387⟩,⟨Z2329,(R Z6920 u92 92),Z2329,Z2329⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z504 106),(R Z4880 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z7066 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨Z715,Z5044,Z715,Z715⟩,⟨Z1919,Z6312,Z1919,Z1919⟩,⟨Z2806,Z7392,Z2806,Z2806⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R Z5276 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2171 106),(R Z6774 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3091,(R (R Z7681 u92 92) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z315 15),(R Z4745 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1415 u32 32),Z5623,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2363 48),(R Z6959 u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3352⟩,⟨⟨(R u79 Z550 79),(R Z4923 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,Z6008,Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z7104,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R u15 Z760 15),(R Z5071 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1936 40),Z6440,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2859,Z7444,Z2859,Z2859⟩,Z3881⟩⟩,⟨⟨⟨Z158,Z4414,Z158,Z158⟩,⟨Z1262,(R Z5305 u84 84),Z1262,Z1262⟩,⟨Z2197,(R Z6825 u92 92),Z2197,Z2197⟩,⟨(R u127 Z3151 127),(R Z7757 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4776 u72 72) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5776,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u48 Z2467 48),(R Z6981 u92 92),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3433⟩,⟨⟨Z593,Z4973,Z593,Z593⟩,⟨(R u40 Z1831 40),Z6088,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2671,(R Z7166 u108 108),Z2671,Z2671⟩,Z3716⟩,⟨⟨Z926,Z5159,Z926,Z926⟩,⟨(R Z1975 u118 118),Z6556,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2947 113),(R Z7488 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z984 18),(R Z5226 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6668 u118 118),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3004,Z7622,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z213 1),Z4588,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1320 94),Z5545,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2266 u42 42),Z6888,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u94 Z3213 94),Z7812,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z486,(R Z4859 u72 72),Z486,Z486⟩,⟨(R Z1733 u42 42),Z5810,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2536 113),(R Z7025 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨Z671,Z5020,Z671,Z671⟩,⟨Z1885,(R Z6248 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z7339 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4218 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1075,(R Z5248 u84 84),Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z6721,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),(R Z7657 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z269,Z4704,Z269,Z269⟩,⟨(R (R Z1392 u92 92) u95 95),Z5578,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2341,Z6929,Z2341,Z2341⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z517 15),(R Z4892 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1786,Z5872,Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z7072,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3581⟩,⟨⟨(R u15 Z729 15),Z5049,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1924,(R Z6332 u108 108),Z1924,Z1924⟩,⟨(R u63 Z2824 63),(R Z7411 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R Z5282 u84 84),Z1171,Z1171⟩,⟨(R u106 Z2181 106),(R Z6781 u92 92),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3096,(R Z7686 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),(R Z4750 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1420 u32 32),Z5650,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2381 106),(R Z6966 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R Z4928 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1819 40),Z6028,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2636 113),(R (R Z7113 u92 92) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5112,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1940 40),(R Z6460 u92 92),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2881 u24 24),(R Z7451 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨Z163,Z4436,Z163,Z163⟩,⟨Z1282,(R Z5312 u84 84),Z1282,Z1282⟩,⟨Z2229,Z6839,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z7762 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4782 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5781,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 Z2511 49),(R Z6996 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3449⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4978,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u40 Z1835 40),Z6108,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2679,(R Z7172 u118 118),Z2679,Z2679⟩,Z3737⟩,⟨⟨(R Z940 u17 17),Z5164,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z1980 40),Z6572,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2956 113),(R Z7572 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5180,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R Z6596 u118 118),Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z7588,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z176,Z4492,Z176,Z176⟩,⟨Z1288,Z5473,Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R Z6851 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z7768 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R Z4813 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5790,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z7001,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R u15 Z634 15),Z4988,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨Z2690,(R Z7305 u118 118),Z2690,Z2690⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1025 22),(R Z5233 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6688 u108 108),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u106 Z3010 106),(R Z7630 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5553,Z1341,Z1341⟩,⟨Z2304,(R Z6896 u108 108),Z2304,Z2304⟩,⟨(R u63 Z3240 63),(R Z7842 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z496,(R Z4867 u72 72),Z496,Z496⟩,⟨(R u106 Z1749 106),Z5826,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2542 49),Z7031,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3515⟩,⟨⟨(R Z697 u30 30),Z5027,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1900,(R Z6276 u108 108),Z1900,Z1900⟩,⟨(R Z2750 u118 118),Z7359,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4246 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R Z5257 u84 84),Z1129,Z1129⟩,⟨(R u106 Z2115 106),(R Z6736 u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R (R Z7665 u92 92) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4734 u72 72) u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1402,Z5593,Z1402,Z1402⟩,⟨Z2347,Z6936,Z2347,Z2347⟩,Z3320⟩,⟨⟨(R u15 Z530 15),(R Z4904 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1797,Z5942,Z1797,Z1797⟩,⟨(R u49 Z2598 49),(R Z7080 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R Z5060 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,(R Z6404 u92 92),Z1929,Z1929⟩,⟨(R u127 Z2841 127),(R Z7425 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z5290 u84 84),Z1236,Z1236⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6791 u118 118),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z7739 u118 118),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4760 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u94 Z1478 94),Z5759,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u106 Z2393 106),(R Z6973 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3412⟩,⟨⟨Z579,(R Z4935 u84 84),Z579,Z579⟩,⟨(R u40 Z1824 40),(R Z6056 u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2664,Z7136,Z2664,Z2664⟩,Z3661⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z5149,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1957,(R Z6484 u92 92),Z1957,Z1957⟩,⟨(R u49 Z2921 49),(R Z7479 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5191,Z969,Z969⟩,⟨(R Z2027 u104 104),Z6616,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z7596,Z2992,Z2992⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4560,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u18 Z1297 18),Z5518,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u48 Z2249 48),(R (R Z6876 u108 108) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3198,(R Z7788 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z465,(R Z4818 u72 72),Z465,Z465⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5795,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z7008,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩,⟨⟨(R u79 Z647 79),Z4999,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6153,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2697 u84 84),(R Z7330 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4194 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u17 17),(R Z5238 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u40 Z2049 40),(R Z6704 u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3024 63),(R Z7644 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4640,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5558,Z1366,Z1366⟩,⟨Z2326,Z6900,Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R Z7849 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4874 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u106 Z1755 106),Z5835,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2546 49),(R Z7036 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3555⟩,⟨⟨Z706,Z5033,Z706,Z706⟩,⟨Z1907,Z6292,Z1907,Z1907⟩,⟨(R u22 Z2771 22),(R Z7388 u108 108),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),(R Z5272 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2168 106),Z6747,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,(R (R Z7678 u92 92) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z300,(R Z4741 u72 72),Z300,Z300⟩,⟨Z1409,Z5614,Z1409,Z1409⟩,⟨(R u48 Z2352 48),(R Z6941 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3327⟩,⟨⟨(R u79 Z543 79),Z4919,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1809,(R Z5984 u92 92),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z7098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z755 79),(R Z5067 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,Z6428,Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z7431 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4398,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1248,(R Z5301 u84 84),Z1248,Z1248⟩,⟨Z2191,Z6817,Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7746 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4771 u72 72) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),Z5766,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6978 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3420⟩,⟨⟨Z586,Z4969,Z586,Z586⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨Z2668,(R Z7163 u108 108),Z2668,Z2668⟩,Z3701⟩,⟨⟨Z917,Z5155,Z917,Z917⟩,⟨(R Z1972 u104 104),Z6540,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),Z7483,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5222 u84 84),Z978,Z978⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6656 u108 108),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u106 Z3001 106),Z7604,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z194,Z4579,Z194,Z194⟩,⟨Z1304,Z5529,Z1304,Z1304⟩,⟨(R u48 Z2259 48),(R Z6883 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3203 u30 30),(R Z7806 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4824 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5806,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R Z7014 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩,⟨⟨(R u79 Z658 79),Z5016,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6168,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R Z7335 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4214 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1071 u86 86),(R Z5244 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,Z6715,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R (R Z7650 u92 92) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4688,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5574,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2330,Z6922,Z2330,Z2330⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u106 Z505 106),(R Z4881 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7067,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3575⟩,⟨⟨(R u94 Z716 94),Z5045,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1920,Z6316,Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R Z7395 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4336,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5277 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2172 106),Z6775,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3092,(R Z7682 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z318 15),(R Z4746 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1416 u32 32),Z5629,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u48 Z2364 48),Z6961,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3355⟩,⟨⟨(R u79 Z551 79),(R Z4924 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R Z6012 u108 108),Z1815,Z1815⟩,⟨(R u113 Z2633 113),(R Z7105 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5072 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1937 40),(R Z6444 u118 118),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2860,Z7447,Z2860,Z2860⟩,Z3885⟩⟩,⟨⟨⟨Z159,Z4416,Z159,Z159⟩,⟨Z1264,(R Z5306 u84 84),Z1264,Z1264⟩,⟨Z2198,(R Z6826 u92 92),Z2198,Z2198⟩,⟨(R u127 Z3152 127),(R Z7759 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4778 u72 72) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5777,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6992,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3434⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4974,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1832,Z6092,Z1832,Z1832⟩,⟨Z2672,Z7169,Z2672,Z2672⟩,Z3729⟩,⟨⟨Z935,Z5160,Z935,Z935⟩,⟨(R (R Z1976 u104 104) u118 118),Z6560,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z7568 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z985 18),(R Z5227 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z2040 40),Z6672,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3005 106),(R Z7623 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4592,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1321 94),Z5546,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2295,(R Z6889 u92 92),Z2295,Z2295⟩,⟨(R u94 Z3222 94),(R Z7815 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z488,(R Z4860 u72 72),Z488,Z488⟩,⟨(R Z1734 u42 42),Z5814,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2537 113),Z7026,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨Z689,Z5021,Z689,Z689⟩,⟨Z1886,Z6256,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z7340 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4222 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5249 u84 84),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2108 u42 42),(R Z6726 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),(R (R Z7658 u92 92) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z282,Z4708,Z282,Z282⟩,⟨(R Z1393 u95 95),Z5579,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,(R Z6930 u118 118),Z2342,Z2342⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z518 15),(R Z4897 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1787,Z5890,Z1787,Z1787⟩,⟨(R u113 Z2575 113),Z7073,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3585⟩,⟨⟨(R u15 Z731 15),Z5050,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1925 40),Z6336,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2826 63),Z7413,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1181 u95 95),(R Z5283 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2182 106),Z6783,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,(R (R Z7687 u92 92) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4751 u72 72) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,Z5669,Z1447,Z1447⟩,⟨Z2382,Z6968,Z2382,Z2382⟩,Z3392⟩,⟨⟨Z562,(R Z4929 u84 84),Z562,Z562⟩,⟨Z1820,Z6032,Z1820,Z1820⟩,⟨Z2645,(R (R Z7116 u92 92) u118 118),Z2645,Z2645⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5113,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,(R Z6464 u92 92),Z1941,Z1941⟩,⟨(R u88 Z2892 88),(R Z7459 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z164,Z4448,Z164,Z164⟩,⟨Z1283,Z5422,Z1283,Z1283⟩,⟨Z2235,(R Z6843 u108 108),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7764 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4783 u72 72) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5782,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2514 49),Z6997,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4981,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u40 Z1836 40),Z6112,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2681,(R Z7295 u92 92),Z2681,Z2681⟩,Z3739⟩,⟨⟨(R Z941 u17 17),Z5166,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u40 Z1983 40),Z6580,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2958 113),(R (R Z7573 u92 92) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4088,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),Z5181,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,Z6600,Z2016,Z2016⟩,⟨(R Z2989 u42 42),Z7591,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z182,Z4508,Z182,Z182⟩,⟨(R u18 Z1290 18),Z5497,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2241,(R Z6858 u108 108),Z2241,Z2241⟩,⟨Z3177,(R Z7774 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R Z4814 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5791,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z7003,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨Z643,Z4989,Z643,Z643⟩,⟨Z1854,Z6140,Z1854,Z1854⟩,⟨Z2694,(R Z7320 u92 92),Z2694,Z2694⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1027 22),(R Z5234 u84 84),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u40 Z2046 40),Z6692,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z3011 106),Z7631,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z5554,Z1343,Z1343⟩,⟨(R Z2317 u47 47),Z6897,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7844 u108 108) u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z497,(R Z4868 u72 72),Z497,Z497⟩,⟨Z1750,Z5827,Z1750,Z1750⟩,⟨(R u49 Z2543 49),(R Z7032 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨Z702,Z5028,Z702,Z702⟩,⟨Z1901,Z6280,Z1901,Z1901⟩,⟨(R u22 Z2762 22),(R Z7360 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),(R Z5268 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2116 106),Z6738,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R Z7666 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4737 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1403,Z5608,Z1403,Z1403⟩,⟨Z2348,Z6937,Z2348,Z2348⟩,Z3324⟩,⟨⟨(R u15 Z531 15),Z4912,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1798,Z5960,Z1798,Z1798⟩,⟨(R u49 Z2610 49),Z7081,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3593⟩,⟨⟨(R u79 Z750 79),(R Z5063 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R Z7428 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4374,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1238,(R Z5291 u84 84),Z1238,Z1238⟩,⟨(R u106 Z2187 106),Z6809,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z7742,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4763 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u94 Z1479 94),Z5762,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2398 u112 112),(R Z6974 u92 92),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3413⟩,⟨⟨Z580,(R Z4936 u84 84),Z580,Z580⟩,⟨(R u40 Z1825 40),Z6064,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2665,Z7144,Z2665,Z2665⟩,Z3663⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z5151,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1959,(R (R Z6488 u92 92) u118 118),Z1959,Z1959⟩,⟨(R u49 Z2926 49),(R Z7480 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4104,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z972 18),(R Z5209 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2028 u104 104),Z6620,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2994 106),Z7597,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z191 u84 84),Z4568,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1298,Z5519,Z1298,Z1298⟩,⟨Z2250,(R Z6877 u108 108),Z2250,Z2250⟩,⟨(R Z3199 u30 30),(R Z7790 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z471,(R Z4820 u72 72),Z471,Z471⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z7010,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),Z5012,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1867 u104 104),Z6156,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2698 u84 84),Z7331,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4198 u84 84),Z35,Z35⟩,⟨Z1063,(R Z5239 u84 84),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6708,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7647 u92 92) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,Z4644,Z244,Z244⟩,⟨Z1381,Z5560,Z1381,Z1381⟩,⟨Z2327,Z6917,Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R Z7851 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4877 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u106 Z1756 106),Z5836,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2547 49),Z7053,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3563⟩,⟨⟨(R u94 Z707 94),Z5034,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1917,Z6300,Z1917,Z1917⟩,⟨(R u22 Z2773 22),(R Z7389 u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R Z5274 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2169 106),Z6764,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,(R (R Z7679 u92 92) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R Z4742 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1410,Z5617,Z1410,Z1410⟩,⟨Z2358,Z6943,Z2358,Z2358⟩,Z3328⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1812,Z5992,Z1812,Z1812⟩,⟨(R u113 Z2623 113),Z7101,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5068 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1934,(R Z6432 u108 108),Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R (R Z7432 u92 92) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R Z1259 u17 17),(R Z5302 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2192,(R Z6819 u92 92),Z2192,Z2192⟩,⟨(R u63 Z3136 63),Z7747,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4774 u72 72) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1483 94),Z5767,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6979 u92 92),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3430⟩,⟨⟨Z588,Z4970,Z588,Z588⟩,⟨(R u40 Z1829 40),(R Z6084 u108 108),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2669,(R Z7164 u108 108),Z2669,Z2669⟩,Z3703⟩,⟨⟨Z922,Z5156,Z922,Z922⟩,⟨(R (R Z1973 u104 104) u118 118),Z6548,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z7486 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z5223 u84 84),Z979,Z979⟩,⟨(R u40 Z2037 40),Z6660,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3002,Z7611,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z201 1),Z4582,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1308 18),Z5530,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2260 48),Z6885,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3209,(R Z7808 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z484 u42 42),(R Z4825 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z7015,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3493⟩,⟨⟨(R u79 Z660 79),Z5018,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6236,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z7337 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4215 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z5245 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2102,Z6716,Z2102,Z2102⟩,⟨(R u127 Z3050 127),(R Z7651 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4692,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5575,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2331,Z6926,Z2331,Z2331⟩,(R u63 Z3265 63)⟩,⟨⟨Z506,(R Z4882 u72 72),Z506,Z506⟩,⟨Z1782,Z5867,Z1782,Z1782⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7069,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3578⟩,⟨⟨(R u94 Z717 94),Z5046,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1922,Z6320,Z1922,Z1922⟩,⟨(R u63 Z2815 63),Z7396,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4338,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1165 88),(R Z5279 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2179 106),Z6776,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3093,(R (R Z7683 u92 92) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),(R Z4748 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1417 u32 32),Z5641,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u106 Z2379 106),Z6962,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3357⟩,⟨⟨(R u79 Z555 79),(R Z4925 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,Z6016,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z7106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),Z5093,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1938 40),Z6448,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u40 Z2865 40),(R Z7448 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3886⟩⟩,⟨⟨⟨Z160,Z4420,Z160,Z160⟩,⟨Z1265,(R Z5310 u84 84),Z1265,Z1265⟩,⟨(R Z2212 u47 47),(R (R Z6827 u92 92) u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7760 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4779 u72 72) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5778,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6993,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3436⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4976,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1833,(R Z6096 u118 118),Z1833,Z1833⟩,⟨Z2673,(R Z7170 u118 118),Z2673,Z2673⟩,Z3733⟩,⟨⟨(R Z938 u17 17),Z5162,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1977,(R Z6564 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z7569 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z986 18),(R Z5229 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6676 u108 108),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3006,(R (R Z7625 u108 108) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z225 65),Z4600,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1324,Z5548,Z1324,Z1324⟩,⟨Z2300,Z6891,Z2300,Z2300⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7817 u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4863 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1735,Z5815,Z1735,Z1735⟩,⟨(R u113 Z2538 113),(R Z7028 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R Z692 u30 30),Z5023,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z7341 u92 92) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4230 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5253 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u106 Z2110 106),Z6727,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),(R (R Z7662 u92 92) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z291,Z4728,Z291,Z291⟩,⟨Z1396,Z5584,Z1396,Z1396⟩,⟨Z2343,Z6931,Z2343,Z2343⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z519 15),(R Z4901 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1788,Z5902,Z1788,Z1788⟩,⟨(R (R Z2593 u82 82) u118 118),Z7076,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3586⟩,⟨⟨(R u15 Z732 15),Z5054,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1926 40),Z6340,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2834 127),(R Z7418 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5284 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6784,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7733,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4754 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1469 u30 30),Z5753,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2383,(R Z6969 u118 118),Z2383,Z2383⟩,Z3393⟩,⟨⟨Z565,(R Z4931 u84 84),Z565,Z565⟩,⟨Z1821,Z6040,Z1821,Z1821⟩,⟨Z2647,(R Z7117 u92 92),Z2647,Z2647⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5118,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z6472 u92 92),Z1942,Z1942⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z7460,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z165,Z4464,Z165,Z165⟩,⟨Z1285,Z5429,Z1285,Z1285⟩,⟨(R Z2236 u108 108),Z6844,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z7765,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4799 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),Z5786,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2515 49),Z6998,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨Z618,Z4982,Z618,Z618⟩,⟨(R u40 Z1837 40),Z6120,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2684,Z7297,Z2684,Z2684⟩,Z3741⟩,⟨⟨(R Z943 u17 17),Z5169,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1989,(R Z6584 u108 108),Z1989,Z1989⟩,⟨Z2961,(R Z7574 u92 92),Z2961,Z2961⟩,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30877 ok30877)
