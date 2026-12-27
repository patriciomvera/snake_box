import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s18075 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715398561528040243240) (lf 90117) (lf 90117)) (node (lf 15771984011) (lf 801722100888010764) (lf 15771984011) (lf 15771984011)) (lf 121510733439179) (lf 3162443)) (node (node (lf 11476885643) (lf 954863183003811894) (lf 11476885643) (lf 11476885643)) (node (lf 1581239) (lf 7748569341049868779540) (lf 1581239) (lf 1581239)) (lf 7315693605) (lf 927831143100301328)) (node (node (lf 116558232961156) (lf 12819005460) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630403) (lf 990895278289027120) (lf 1630403) (lf 1630403)) (lf 16040911023) (lf 864770297587499024)) (node (node (lf 1269911) (lf 990906273606893648) (lf 1269911) (lf 1269911)) (lf 8781650092016033906830) (lf 8658067553) (lf 837761893560287256))) (node (node (node (lf 1597587) (lf 8043645199630836695080) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 7785021452) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725718605909) (lf 3244381)) (node (node (lf 9731956875) (lf 8855392024062220468288) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 114354578391076) (lf 102816351084699) (lf 102816351084699)) (lf 15503777959) (lf 783718705078321192)) (node (node (lf 1261021641035644936) (lf 1826852) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8486466157489704943750) (lf 15838576688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315731) (lf 7084306408210998558736)) (node (node (lf 4362346521) (lf 74769206706184) (lf 4362346521) (lf 4362346521)) (lf 131955422773392) (lf 3522833) (lf 1080969471201902616))) (node (node (node (lf 107762072748165) (lf 9298239969427482083368) (lf 107762072748165) (lf 107762072748165)) (node (lf 3959873587) (lf 81371645378580) (lf 3959873587) (lf 3959873587)) (lf 16980353181) (lf 3260781)) (node (node (lf 82209907429036952849072140) (lf 981897974907617358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107741) (lf 13288128548) (lf 8389107741) (lf 8389107741)) (lf 16040943819) (lf 95668451147822)) (node (node (lf 8043618171440365453450) (lf 882803389875388466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 882808888842813500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315739) (lf 7084369458605781860368)) (node (node (lf 1466531) (lf 9127100424) (lf 1466531) (lf 1466531)) (lf 8929206034056095482002) (lf 3309861) (lf 8855193845887406506012))) (node (node (node (lf 1677860873) (lf 8855364992568851546158) (lf 1677860873) (lf 1677860873)) (node (lf 7852236837) (lf 97866467393556) (lf 7852236837) (lf 7852236837)) (lf 106994141370981130044981282) (lf 3416479)) (node (node (lf 12013723795) (lf 1135024762163822678) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 7305757421183091310630) (lf 1581247) (lf 1581247)) (lf 16980517101) (lf 981897979403911246)) (node (node (lf 846764701413228692) (lf 14966882372) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1695823) (lf 114362497499206) (lf 1695823) (lf 1695823)) (lf 139104060407996) (lf 8855391997673941401616)) (node (node (lf 22542605918217) (lf 801715508247674888) (lf 22542605918217) (lf 22542605918217)) (lf 120960574963908) (lf 3506491) (lf 864776896805077020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855220874082240544808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15839232170) (lf 111055640756236) (lf 15839232170) (lf 15839232170)) (lf 138003407855819) (lf 3342667)) (node (node (lf 15944059559947) (lf 7822284280641524072506) (lf 15944059559947) (lf 15944059559947)) (node (lf 1531963) (lf 936830094138802196) (lf 1531963) (lf 1531963)) (lf 1941733) (lf 1134996725959720976)) (node (node (lf 3691192343) (lf 122605479559188) (lf 3691192343) (lf 3691192343)) (node (lf 11953940565910645915652) (lf 936857579513495600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926083956785) (lf 1080943082922508304)) (node (node (lf 1237135) (lf 990907373118521426) (lf 1237135) (lf 1237135)) (lf 5436465169) (lf 8657838145) (lf 1080956277062172696))) (node (node (node (lf 1409359877) (lf 927833888658145320) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 13288128524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53332555767837) (lf 3408225)) (node (node (lf 11745222795) (lf 981890278326222912) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029082) (lf 846774590507466788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876137) (lf 864783491928686632)) (node (node (lf 3959660571) (lf 860285396503117862) (lf 3959660571) (lf 3959660571)) (node (lf 5436383241) (lf 8117414167024857743410) (lf 5436383241) (lf 5436383241)) (lf 8389566549) (lf 8855193839290336739344)) (node (node (lf 6510092321) (lf 74774575415304) (lf 6510092321) (lf 6510092321)) (lf 102158438020455122562727954) (lf 3490073) (lf 981901273039798296))) (node (node (node (lf 4765048839) (lf 7084387489496965791790) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 801722100888240148) (lf 837769598262853778) (lf 837769598262853778)) (lf 778331) (lf 3375473)) (node (node (lf 114909770817673) (lf 963886874932985940) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685107357) (lf 990906273405468708) (lf 12685107357) (lf 12685107357)) (lf 15772246187) (lf 927841589735833654)) (node (node (lf 51131384569877) (lf 12819251250) (lf 51131384569877) (lf 51131384569877)) (node (lf 14832722117) (lf 936852084371357756) (lf 14832722117) (lf 14832722117)) (lf 16846119099) (lf 7822257235954015617040)) (node (node (lf 88859811084653856798556166) (lf 7674593206973476683784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 51132995624981) (lf 3162411) (lf 7822203199355556839452))) (node (node (node (lf 92918464454789) (lf 8855392014166615818286) (lf 92918464454789) (lf 92918464454789)) (node (lf 1387172460931465236) (lf 7231970434992514236436) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 1876163) (lf 3383707)) (node (node (lf 14161436819) (lf 666607518017028104) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 11408900138) (lf 1581121) (lf 1581121)) (lf 2072813) (lf 1080980469741125716)) (node (node (lf 990895282853224596) (lf 14966898758) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 131405666967755) (lf 13288505414) (lf 131405666967755) (lf 131405666967755)) (lf 1007735) (lf 981863890047156240)) (node (node (lf 11342766217) (lf 846751504521461768) (lf 11342766217) (lf 11342766217)) (lf 120960574849172) (lf 3408193) (lf 8043708243428550230044)))) (node (node (node (node (lf 1335429) (lf 8855256902879259574312) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 120952453365772) (lf 1433647) (lf 1433647)) (lf 8191345281055680184474) (lf 3539279)) (node (node (lf 1206980094170578948) (lf 954865382027067450) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94902964506261946789871642) (lf 1062930883705405460) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7986798663) (lf 116561319460888)) (node (node (lf 14429642899) (lf 122607492284452) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 990902974870536240) (lf 1630279) (lf 1630279)) (lf 16175194349) (lf 7084252365015470014480)) (node (node (lf 1826959) (lf 14967079004) (lf 1826959) (lf 1826959)) (lf 7584096337) (lf 3293443) (lf 954858784151683096))) (node (node (node (lf 2483134469) (lf 954855486422417448) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622097) (lf 747678904554389524) (lf 35737416622097) (lf 35737416622097)) (lf 12839366271999406669852) (lf 3514795)) (node (node (lf 13892968591) (lf 1135012667535917120) (lf 13892968591) (lf 13892968591)) (node (lf 4362575931) (lf 1062947375842476068) (lf 4362575931) (lf 4362575931)) (lf 7315742795) (lf 1080956280485314600)) (node (node (lf 10537361547) (lf 122606687518758) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 108863597101106) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2056315) (lf 7084333429808762830864)) (node (node (lf 105563922071696) (lf 6567707497755597504520) (lf 105563922071696) (lf 105563922071696)) (lf 133605361361107) (lf 3490077) (lf 119853210615832))) (node (node (node (lf 13355786375) (lf 9297996778346138517550) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 936830091722620948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1827031) (lf 3539313)) (node (node (lf 114359947894926) (lf 8855419056655101018196) (lf 114359947894926) (lf 114359947894926)) (node (lf 16980123837) (lf 15838576676) (lf 16980123837) (lf 16980123837)) (lf 1639371844329750628) (lf 102265520914490)) (node (node (lf 85837127663781805736280076) (lf 122607492825138) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906513093) (lf 111063828348996) (lf 15906513093) (lf 15906513093)) (lf 68727329235005) (lf 864770299735310352)) (node (node (lf 127005875364007) (lf 846751500763267080) (lf 127005875364007) (lf 127005875364007)) (lf 64327672045637) (lf 3457327) (lf 8855220867485170778140))) (node (node (node (lf 92368171745412) (lf 981880382721572910) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424633159703) (lf 7748479269057321205780) (lf 65424633159703) (lf 65424633159703)) (lf 1892547) (lf 105564055560256)) (node (node (lf 1946361877) (lf 9127583752) (lf 1946361877) (lf 1946361877)) (node (lf 11806492703664705503264) (lf 882803388063301680) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 7449731119) (lf 119859854442586)) (node (node (lf 188431) (lf 13556768842) (lf 188431) (lf 188431)) (node (lf 131405666967695) (lf 13959594064) (lf 131405666967695) (lf 131405666967695)) (lf 115457138689183988937637950) (lf 1134986279256850448)) (node (node (lf 1400875) (lf 111059801817096) (lf 1400875) (lf 1400875)) (lf 118211661586583) (lf 3522881) (lf 954848889352650780)))) (node (node (node (node (lf 1335431) (lf 837761896110571560) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 103358119936012) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1810525) (lf 3408215)) (node (node (lf 1140973575) (lf 8855365002464456196160) (lf 1140973575) (lf 1140973575)) (node (lf 103916399648923) (lf 97859890708516) (lf 103916399648923) (lf 103916399648923)) (lf 1892551) (lf 783715955829489692)) (node (node (lf 963870385950048390) (lf 122609505796132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575865442498) (lf 990906273405468720) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1990771) (lf 9297861653864642740240)) (node (node (lf 2214830097) (lf 950367) (lf 2214830097) (lf 2214830097)) (lf 16174948559) (lf 3293453) (lf 954863182198259736))) (node (node (node (lf 4630814725) (lf 981877084186689576) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 882786895388770324) (lf 62126769446953) (lf 62126769446953)) (lf 14832853149) (lf 3260771)) (node (node (lf 26939175837705) (lf 8855392031758801862734) (lf 26939175837705) (lf 26939175837705)) (node (lf 68723570860061) (lf 103361878130724) (lf 68723570860061) (lf 68723570860061)) (lf 16040960235) (lf 864786796906020910)) (node (node (lf 14698111123) (lf 990885382885965866) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 11946328114) (lf 14698537163) (lf 14698537163)) (lf 16980599027) (lf 8043564121643404345360)) (node (node (lf 352291) (lf 666607519426314248) (lf 352291) (lf 352291)) (lf 8929206034056162730178) (lf 3490079) (lf 7084306414808068325404))) (node (node (node (lf 13355901063) (lf 864786792409727022) (lf 13355901063) (lf 13355901063)) (node (lf 3422855189) (lf 6936777493816350752788) (lf 3422855189) (lf 3422855189)) (lf 106390194929471084095471648) (lf 3449251)) (node (node (lf 10134659219) (lf 9298239993616737894484) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 936839987327270950) (lf 532543) (lf 532543)) (lf 16175177963) (lf 981890282822516800)) (node (node (lf 103914654638229) (lf 909834883244310596) (lf 103914654638229) (lf 103914654638229)) (node (lf 129756332376260) (lf 129755526299716) (lf 129756332376260) (lf 129756332376260)) (lf 139105067049149) (lf 927820694518611984)) (node (node (lf 8486322021408760414342) (lf 6936777487219280986120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 121510330785989) (lf 3522871) (lf 7084387479601361141788))) (node (node (node (lf 2885787659) (lf 9298239972726016966702) (lf 2885787659) (lf 2885787659)) (node (lf 12282388647) (lf 107762072190996) (lf 12282388647) (lf 12282388647)) (lf 8929278100447367282850) (lf 756694357259911184)) (node (node (lf 117108525670547) (lf 122605478903828) (lf 117108525670547) (lf 117108525670547)) (node (lf 581699) (lf 990889780730806320) (lf 581699) (lf 581699)) (lf 16175194287) (lf 702640708586242064)) (node (node (lf 1319063) (lf 945870277333106768) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 14093811794) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1958111) (lf 954848888546885656)) (node (node (lf 11745452171) (lf 129751499767816) (lf 11745452171) (lf 11745452171)) (lf 122060220711062) (lf 3260741) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 155653) (lf 7084333443002902364200) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 846758097832804364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 138003542139091) (lf 3244363)) (node (node (lf 13624369291) (lf 8855392018564662329398) (lf 13624369291) (lf 13624369291)) (node (lf 1499305) (lf 114359142055956) (lf 1499305) (lf 1499305)) (lf 7852564549) (lf 981874338628845584)) (node (node (lf 954848892909928580) (lf 9932890132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663171) (lf 103361878130736) (lf 1663171) (lf 1663171)) (lf 16040714415) (lf 954842291477086224)) (node (node (lf 1269903) (lf 122609506091088) (lf 1269903) (lf 1269903)) (lf 1712209) (lf 8658067521) (lf 864783491727163416))) (node (node (node (lf 7158066364012550996100) (lf 864783493874843688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 11945787404) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51133398294557) (lf 3277149)) (node (node (lf 9731956871) (lf 9298113881832055013440) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109995) (lf 393252) (lf 138001260109995) (lf 138001260109995)) (lf 1974503) (lf 837761900606865448)) (node (node (lf 1261025489527685128) (lf 120952655151140) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5436399685) (lf 950320) (lf 5436399685) (lf 5436399685)) (lf 16846315699) (lf 7600815242275805528080)) (node (node (lf 6509830169) (lf 801715503818178568) (lf 6509830169) (lf 6509830169)) (lf 1728595) (lf 3375385) (lf 954876376337989656))) (node (node (node (lf 2617319431) (lf 7084369475098456277038) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 747678905225494548) (lf 102816619585683) (lf 102816619585683)) (lf 1135028616763703452) (lf 3309933)) (node (node (lf 82209907429036952849072136) (lf 9298140911126400680014) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12953559227) (lf 936859778536783908) (lf 12953559227) (lf 12953559227)) (lf 16040943787) (lf 1080959579020197934)) (node (node (lf 1286173) (lf 1004410480989077554) (lf 1286173) (lf 1286173)) (node (lf 14027415749) (lf 108864268189756) (lf 14027415749) (lf 14027415749)) (lf 16846315707) (lf 7822239221555506102288)) (node (node (lf 10773348921001831055364) (lf 74774575611912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1744981) (lf 3326245) (lf 9297915703657241051164))) (node (node (node (lf 2751602697) (lf 9298086850338686091310) (lf 2751602697) (lf 2751602697)) (node (lf 7852236821) (lf 8117369114535909539860) (lf 7852236821) (lf 7852236821)) (lf 1892581) (lf 3506557)) (node (node (lf 14161207443) (lf 1080983764853325914) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 114360350015526) (lf 1564859) (lf 1564859)) (lf 1974509) (lf 113260637192270)) (node (node (lf 990879889489084564) (lf 990899676537126980) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100949364644900102929465358) (lf 115462009143366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056891) (lf 9298113855443775946768)) (node (node (lf 26940786663433) (lf 7674692286165279014920) (lf 26940786663433) (lf 26940786663433)) (lf 120960574963860) (lf 3522875) (lf 8855301932278463594524)))) (node (node (node (node (lf 1106053) (lf 9297942731852075089960) (lf 1106053) (lf 1106053)) (node (lf 1933482) (lf 114354578292748) (lf 1933482) (lf 1933482)) (lf 120410684874907) (lf 3408207)) (node (node (lf 15944059559941) (lf 864793389479493690) (lf 15944059559941) (lf 15944059559941)) (node (lf 33539064487979) (lf 115458653700116) (lf 33539064487979) (lf 33539064487979)) (lf 1876165) (lf 95668450738200)) (node (node (lf 5838675991) (lf 105014500835364) (lf 5838675991) (lf 5838675991)) (node (lf 15369674949) (lf 13288128560) (lf 15369674949) (lf 15369674949)) (lf 13577380161132323242064) (lf 1134986279256260624)) (node (node (lf 1564823) (lf 1062972121699680338) (lf 1564823) (lf 1564823)) (lf 62128917192783) (lf 3227907) (lf 1134999473395925016))) (node (node (node (lf 2483101701) (lf 8855364989270316662824) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 13959299084) (lf 35737416622121) (lf 35737416622121)) (lf 68725987057693) (lf 3440993)) (node (node (lf 13892706443) (lf 8855419045659984740416) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150619963546) (lf 882803388063301668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1974441) (lf 927848736896958504)) (node (node (lf 6107144219) (lf 1004400584578973734) (lf 6107144219) (lf 6107144219)) (node (lf 180324605132808) (lf 846774594265645106) (lf 180324605132808) (lf 180324605132808)) (lf 13724936101522781798484) (lf 9297915697060171284496)) (node (node (lf 10805813393) (lf 666607514057605128) (lf 10805813393) (lf 10805813393)) (lf 120410953392339) (lf 3375389) (lf 116554675683352))) (node (node (node (lf 9597689991) (lf 7822257252446690033710) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 846758097833033748) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 778327) (lf 3457393)) (node (node (lf 87970662170760) (lf 8855401042256591503444) (lf 87970662170760) (lf 87970662170760)) (node (lf 16980091067) (lf 1062963868517138468) (lf 16980091067) (lf 16980091067)) (lf 1941613) (lf 100066497658934)) (node (node (lf 51131384569869) (lf 14966734898) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906463941) (lf 120958896275516) (lf 15906463941) (lf 15906463941)) (lf 9298289549712696230074) (lf 7600923328666862616592)) (node (node (lf 88859811120682653817520134) (lf 91268592222216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 64327135158341) (lf 3309867) (lf 7895990175650529263644))) (node (node (node (lf 756683911430455428) (lf 9298113871936450363438) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1499191) (lf 7305757411287486660628) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3473791)) (node (node (lf 1220629) (lf 74773166424072) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779502624) (lf 990885382684278826) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1957999) (lf 117658683703382)) (node (node (lf 270359) (lf 936859779543466058) (lf 270359) (lf 270359)) (node (lf 114912858300559) (lf 114362765934666) (lf 114912858300559) (lf 114912858300559)) (lf 1007727) (lf 8855419019271705673744)) (node (node (lf 1384615) (lf 107761266884616) (lf 1384615) (lf 1384615)) (lf 65426781003799) (lf 3440961) (lf 927827291588378652)))) (node (node (node (node (lf 1597573) (lf 7084387486198430908456) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 129749620129804) (lf 26941189349415) (lf 26941189349415)) (lf 9224371956933029675162) (lf 3227987)) (node (node (lf 1206980094371930116) (lf 8855392020763685584954) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 94905178124558541550665754) (lf 91262686642212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7986798631) (lf 10939531288)) (node (node (lf 12282159239) (lf 107758515421220) (lf 12282159239) (lf 12282159239)) (node (lf 5839118407) (lf 111058459639856) (lf 5839118407) (lf 5839118407)) (lf 16175194321) (lf 7822122127965194256400)) (node (node (lf 8191210140627507527822) (lf 15838576735) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 6510223377) (lf 3318163) (lf 981880382318559256))) (node (node (node (lf 4630618117) (lf 8855392010868080934952) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446959) (lf 81367081975828) (lf 62126769446959) (lf 62126769446959)) (lf 14832853205) (lf 3539297)) (node (node (lf 1187857) (lf 9298239982621621616704) (lf 1187857) (lf 1187857)) (node (lf 68723839311931) (lf 97864319909924) (lf 68723839311931) (lf 68723839311931)) (lf 7315742763) (lf 1134999476013858856)) (node (node (lf 12550643867) (lf 1004400584847409194) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 114361155321906) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389615707) (lf 7600842263873569800208)) (node (node (lf 1335331) (lf 6936642379230459625480) (lf 1335331) (lf 1335331)) (lf 133604958691475) (lf 3522845) (lf 131948912312344))) (node (node (node (lf 11208351879) (lf 7822284274044454305838) (lf 11208351879) (lf 11208351879)) (node (lf 4094058533) (lf 9932505108) (lf 4094058533) (lf 4094058533)) (lf 1827023) (lf 3178869)) (node (node (lf 936836693155233928) (lf 9298140914424935563348) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139101174472861) (lf 950308) (lf 139101174472861) (lf 139101174472861)) (lf 1639378441600868458) (lf 1080966176089964602)) (node (node (lf 103914386186389) (lf 882808887433527356) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906611409) (lf 114362363281476) (lf 15906611409) (lf 15906611409)) (lf 114852675792889672658288700) (lf 8855301925681393827856)) (node (node (lf 6715398561535624495238) (lf 936823494652854280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 51132995510293) (lf 3522863) (lf 9297942725255005323292))) (node (node (node (lf 92368641532038) (lf 9298140893534214635566) (lf 92368641532038) (lf 92368641532038)) (node (lf 11437260579116744491030) (lf 103364025614356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892515) (lf 113260637044803)) (node (node (lf 46731190542357) (lf 14966390792) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559201) (lf 909824986230177840) (lf 12953559201) (lf 12953559201)) (lf 16175194347) (lf 131952334995552)) (node (node (lf 778255) (lf 14966931530) (lf 778255) (lf 778255)) (node (lf 131405532717255) (lf 990906275016179792) (lf 131405532717255) (lf 131405532717255)) (lf 2056431) (lf 9298239956233342550032)) (node (node (lf 10994736874783047434250) (lf 114358336749576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 122060220809414) (lf 3547567) (lf 8855392004271011168284)))) (node (node (node (node (lf 1597575) (lf 8855274917277769089064) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 114354578391052) (lf 96218744414351) (lf 96218744414351)) (lf 53332555817045) (lf 3359067)) (node (node (lf 3154255887) (lf 7896161332227578953792) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393267) (lf 103358119936036) (lf 138001394393267) (lf 138001394393267)) (lf 1892519) (lf 927831143905607708)) (node (node (lf 10330320810210796666888) (lf 122609640030244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 963883583311200390) (lf 114356994572336) (lf 963883583311200390) (lf 963883583311200390)) (lf 7852679251) (lf 6420223621556246741008)) (node (node (lf 4362346525) (lf 1826932) (lf 4362346525) (lf 4362346525)) (lf 14027448465) (lf 3326221) (lf 954865381221548056))) (node (node (node (lf 10000343173) (lf 8855419032465845207080) (lf 10000343173) (lf 10000343173)) (node (lf 62125695639569) (lf 936830091722522644) (lf 62125695639569) (lf 62125695639569)) (lf 139103053766813) (lf 3342691)) (node (node (lf 44531361882121) (lf 9298113889528636407886) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575901) (lf 13153894436) (lf 4362575901) (lf 4362575901)) (lf 16846266603) (lf 927837191689322542)) (node (node (lf 12550627467) (lf 122606955954218) (lf 12550627467) (lf 12550627467)) (node (lf 15772278987) (lf 1062947376379822130) (lf 15772278987) (lf 15772278987)) (lf 16980599019) (lf 783705506442493968)) (node (node (lf 417827) (lf 74770012209160) (lf 417827) (lf 417827)) (lf 8043744303020015894674) (lf 3522847) (lf 7600815248872875294748))) (node (node (node (lf 13356032135) (lf 8855301942174068244526) (lf 13356032135) (lf 13356032135)) (node (lf 7852154917) (lf 7231925398996240449556) (lf 7852154917) (lf 7852154917)) (lf 12987084341976450596896) (lf 3187075)) (node (node (lf 10403094675) (lf 981902372954128470) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 11140464678) (lf 516155) (lf 516155)) (lf 1941739) (lf 105564055797824)) (node (node (lf 121506840682645) (lf 945863680263340100) (lf 121506840682645) (lf 121506840682645)) (node (lf 129757137731786) (lf 13154287684) (lf 129757137731786) (lf 129757137731786)) (lf 139105000063196) (lf 8855364976076177129488)) (node (node (lf 8486322024707295297670) (lf 7231925392399170682888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 121510330785941) (lf 3359035) (lf 8855274910680699322396))) (node (node (node (lf 5033271307) (lf 7822284278442500816950) (lf 5033271307) (lf 5033271307)) (node (lf 12282388631) (lf 882786898610257940) (lf 12282388631) (lf 12282388631)) (lf 1876069) (lf 783715955024183312)) (node (node (lf 117108525670533) (lf 860278798225293332) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 97864319909936) (lf 614467) (lf 614467)) (lf 16040943823) (lf 756683904919994384)) (node (node (lf 1319055) (lf 1004418179583852624) (lf 1319055) (lf 1319055)) (node (lf 8191291231262545068174) (lf 14764900444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1958079) (lf 85768349646872)) (node (node (lf 15772016811) (lf 9127755784) (lf 15772016811) (lf 15772016811)) (lf 51133398278219) (lf 3293509) (lf 1080949679992864796))))) (node (node (node (node (node (lf 286725) (lf 7822203205952626606120) (lf 286725) (lf 286725)) (node (lf 15906349227) (lf 3221520396) (lf 15906349227) (lf 15906349227)) (lf 121510733439131) (lf 3260747)) (node (node (lf 13624500363) (lf 9298113876334496874550) (lf 13624500363) (lf 13624500363)) (node (lf 1581225) (lf 8117504222524730900500) (lf 1581225) (lf 1581225)) (lf 7852564517) (lf 89619862126608)) (node (node (lf 116558702747780) (lf 14966489108) (lf 116558702747780) (lf 116558702747780)) (node (lf 1728707) (lf 13153894448) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 981863889643962384)) (node (node (lf 1564827) (lf 14093639762) (lf 1564827) (lf 1564827)) (lf 6510223439) (lf 8657969249) (lf 954855485616750616))) (node (node (node (lf 1089541) (lf 8855301938875533361192) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 990895278289027084) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725718605853) (lf 3318163)) (node (node (lf 11745239183) (lf 963875879816708160) (lf 11745239183) (lf 11745239183)) (node (lf 7010609527555859234970) (lf 120952453464100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892521) (lf 864783491727163427)) (node (node (lf 1261025489527668744) (lf 129757338239012) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4765294601) (lf 120954064437296) (lf 4765294601) (lf 4765294601)) (lf 16309182643) (lf 7822176171160722800656)) (node (node (lf 4362346513) (lf 882780298318807048) (lf 4362346513) (lf 4362346513)) (lf 50033618231379) (lf 3408153) (lf 113256140750872))) (node (node (node (lf 4764803079) (lf 7822239238048180518958) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 6567788569145960087572) (lf 133603213631667) (lf 133603213631667)) (lf 1826911) (lf 3342701)) (node (node (lf 82209907429036952849055752) (lf 1080977167783559246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 106115557187741) (lf 13556596772) (lf 106115557187741) (lf 106115557187741)) (lf 16846250187) (lf 1135002774548742190)) (node (node (lf 33537050976269) (lf 1004413779524010034) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832771275) (lf 891816088097570876) (lf 14832771275) (lf 14832771275)) (lf 16846250203) (lf 8855256889685120040976)) (node (node (lf 1368103) (lf 6567788562548890320904) (lf 1368103) (lf 1368103)) (lf 51132995625029) (lf 3162407) (lf 7084333436405832597532))) (node (node (node (lf 2751668233) (lf 7896161322331974303790) (lf 2751668233) (lf 2751668233)) (node (lf 7852040213) (lf 8707664924895688933396) (lf 7852040213) (lf 7852040213)) (lf 1925349) (lf 3539325)) (node (node (lf 12013756563) (lf 1135026961187078234) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 120957419880486) (lf 1564855) (lf 1564855)) (lf 16980484325) (lf 1080977171206242382)) (node (node (lf 990895282853224602) (lf 122608700784708) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 100949364644900102929432590) (lf 120959567364166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056887) (lf 963849491537641488)) (node (node (lf 26940786647049) (lf 103363220307976) (lf 26940786647049) (lf 26940786647049)) (lf 117112082825364) (lf 3350935) (lf 9298023790048298139676)))) (node (node (node (node (lf 1138821) (lf 7822239234749645635624) (lf 1138821) (lf 1138821)) (node (lf 15839232170) (lf 115454224138252) (lf 15839232170) (lf 15839232170)) (lf 138003407855771) (lf 3457359)) (node (node (lf 1206973497100812292) (lf 8855301948771138011194) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 32439015923739) (lf 120956211920916) (lf 32439015923739) (lf 32439015923739)) (lf 15906676933) (lf 105564055535640)) (node (node (lf 5838921751) (lf 122606686879780) (lf 5838921751) (lf 5838921751)) (node (lf 14295801989) (lf 936859778536783920) (lf 14295801989) (lf 14295801989)) (lf 111225898279995991998988336) (lf 6198808649475800924176)) (node (node (lf 1826967) (lf 122609640308818) (lf 1826967) (lf 1826967)) (lf 53331750412305) (lf 3260675) (lf 864786790262095896))) (node (node (node (lf 4630585349) (lf 9298086847040151207976) (lf 4630585349) (lf 4630585349)) (node (lf 26941189333009) (lf 114356994572300) (lf 26941189333009) (lf 26941189333009)) (lf 68725718556701) (lf 3473761)) (node (node (lf 11745222791) (lf 9298140903429819285568) (lf 11745222791) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 936846584397053988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 131956832239784) (lf 963877533915988008)) (node (node (lf 6107389979) (lf 14966636582) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 107764085456946) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 6715398548333900709904)) (node (node (lf 12953329821) (lf 6124985639985762959368) (lf 12953329821) (lf 12953329821)) (lf 133605092925651) (lf 3391773) (lf 1080980466318344216))) (node (node (node (lf 10134560903) (lf 837765194645454894) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 882786895388868628) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 778319) (lf 3482023)) (node (node (lf 936836693155233928) (lf 9298122900026426048596) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139100906021021) (lf 114356994572324) (lf 139100906021021) (lf 139100906021021)) (lf 68727060930667) (lf 864793393975787578)) (node (node (lf 85835946946058649289785356) (lf 990889780932476978) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15906611403) (lf 12617416764) (lf 15906611403) (lf 15906611403)) (lf 2072701) (lf 7822284257551779889168)) (node (node (lf 100617059377319) (lf 747672312719130632) (lf 100617059377319) (lf 100617059377319)) (lf 46734814781461) (lf 3326251) (lf 8043564128240474112028))) (node (node (node (lf 79174032212100) (lf 8855401021365870575662) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 7453331363877431509012) (lf 30239992635415) (lf 30239992635415)) (lf 1925351) (lf 3506559)) (node (node (lf 1677893651) (lf 1004400582565707784) (lf 1677893651) (lf 1677893651)) (node (lf 11806492703664705601568) (lf 97867943788586) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7584211023) (lf 117660831187030)) (node (node (lf 778273) (lf 945866978798223434) (lf 778273) (lf 778273)) (node (lf 131405666967751) (lf 936859780952752202) (lf 131405666967751) (lf 131405666967751)) (lf 974959) (lf 9298140877041540218896)) (node (node (lf 11342766217) (lf 882780301540491272) (lf 11342766217) (lf 11342766217)) (lf 12618104422856248672278) (lf 3473729) (lf 8855364982673246896156)))) (node (node (node (node (lf 1138823) (lf 7822257249148155150376) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 7784923148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9224371956933029609626) (lf 3277139)) (node (node (lf 1171471) (lf 9298113878533520130106) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 936839987327189028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6912794663) (lf 131952334995480)) (node (node (lf 14429642887) (lf 122608834625572) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 945870276460675120) (lf 127008023109831) (lf 127008023109831)) (lf 16175177937) (lf 702640713149677584)) (node (node (lf 1318945) (lf 15839518828) (lf 1318945) (lf 1318945)) (lf 7583965201) (lf 3178765) (lf 95663954444312))) (node (node (node (lf 2483200005) (lf 9298113868637915480104) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688721) (lf 801722100888141844) (lf 62125695688721) (lf 62125695688721)) (lf 139103053766869) (lf 3162467)) (node (node (lf 26939175854093) (lf 8043735292514105196622) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 936852081955274788) (lf 4094124061) (lf 4094124061)) (lf 8255266859) (lf 819750800632234030)) (node (node (lf 14698127515) (lf 882798991828877354) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 936846586813218866) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8389615675) (lf 7822203192758487072784)) (node (node (lf 303139) (lf 7674512142180183867400) (lf 303139) (lf 303139)) (lf 133605361377491) (lf 3359007) (lf 6420223628153316507676))) (node (node (node (lf 13355835527) (lf 7896071250339426730030) (lf 13355835527) (lf 13355835527)) (node (lf 4094058517) (lf 990873288056373268) (lf 4094058517) (lf 4094058517)) (lf 12986944728738600452128) (lf 3252619)) (node (node (lf 114359947894920) (lf 1080980466318442580) (lf 114359947894920) (lf 114359947894920)) (node (lf 16980091037) (lf 129750157590564) (lf 16980091037) (lf 16980091037)) (lf 1639378441399517284) (lf 927847087293972544)) (node (node (lf 121506572230805) (lf 14966816828) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906611397) (lf 115461874925636) (lf 15906611397) (lf 15906611397)) (lf 114852675792889672121417788) (lf 9298023783451228373008)) (node (node (lf 8486322024707362447522) (lf 9127198728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 64327672045589) (lf 3424565) (lf 7084369465202851627036))) (node (node (node (lf 92368641532036) (lf 1080959575597514798) (lf 92368641532036) (lf 92368641532036)) (node (lf 11437512784544503578662) (lf 8117414150532183326740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1990891) (lf 89619861536784)) (node (node (lf 5704458261) (lf 114355585286156) (lf 5704458261) (lf 5704458261)) (node (lf 106115624304800) (lf 936846584397054000) (lf 106115624304800) (lf 106115624304800)) (lf 16175194343) (lf 138549404860512)) (node (node (lf 86441664369572614215221262) (lf 990902975072010314) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 1062963869054238800) (lf 113813078204559) (lf 113813078204559)) (lf 2056415) (lf 756690501989793816)) (node (node (lf 10994736881380117200906) (lf 936823497069035528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 999917328870719638) (lf 3178821) (lf 9298113862040845713436)))) (node (node (node (node (lf 1204363) (lf 7600923341861002149928) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 393228) (lf 131403384971431) (lf 131403384971431)) (lf 68725987057755) (lf 3391835)) (node (node (lf 5301739535) (lf 8043735284817523802176) (lf 5301739535) (lf 5301739535)) (node (lf 103916399583387) (lf 107756703318052) (lf 103916399583387) (lf 103916399583387)) (lf 16040911047) (lf 89620667432988)) (node (node (lf 10330320810210796666888) (lf 1564708) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035941177349128326) (lf 14093533232) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986896979) (lf 6715371526736136437776)) (node (node (lf 6509830173) (lf 129757338304620) (lf 6509830173) (lf 6509830173)) (lf 132505178595473) (lf 3457297) (lf 954868679756480536))) (node (node (node (lf 13221568645) (lf 1080956277062631464) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446929) (lf 9932406804) (lf 62126769446929) (lf 62126769446929)) (lf 16980353237) (lf 3178861)) (node (node (lf 44533509398541) (lf 963883576398102606) (lf 44533509398541) (lf 44533509398541)) (node (lf 8389140541) (lf 1062957271447273508) (lf 8389140541) (lf 8389140541)) (lf 15906726091) (lf 963865988708352046)) (node (node (lf 14698111115) (lf 114355585286192) (lf 14698111115) (lf 14698111115)) (node (lf 13893197963) (lf 7305793462074738245692) (lf 13893197963) (lf 13893197963)) (lf 16980599003) (lf 8855220860888101011472)) (node (node (lf 1368227) (lf 801715503818375176) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 3178789) (lf 7822176177757792567324))) (node (node (node (lf 1122313) (lf 9298023799943902789678) (lf 1122313) (lf 1122313)) (node (lf 7852154901) (lf 7453286327881157722132) (lf 7852154901) (lf 7852154901)) (lf 876645) (lf 3375485)) (node (node (lf 12013707411) (lf 9298140915524447191126) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 91267250126886) (lf 516151) (lf 516151)) (lf 16175177957) (lf 1080969474624847936)) (node (node (lf 121508719763613) (lf 1004418178778546244) (lf 121508719763613) (lf 121508719763613)) (node (lf 129757137682628) (lf 1062957271984472132) (lf 129757137682628) (lf 129757137682628)) (lf 139105000063164) (lf 8043735258429244735504)) (node (node (lf 1384489) (lf 7674647250169005228040) (lf 1384489) (lf 1384489)) (lf 117112149942421) (lf 3440955) (lf 9297996768450533867548))) (node (node (node (lf 5033517067) (lf 864791190456238134) (lf 5033517067) (lf 5033517067)) (node (lf 12282290327) (lf 108861583835156) (lf 12282290327) (lf 12282290327)) (lf 7852630117) (lf 837759150552727568)) (node (node (lf 85771907383428) (lf 1004400583371014164) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 936852081955274800) (lf 680003) (lf 680003)) (lf 16040943791) (lf 783705503086870544)) (node (node (lf 1564833) (lf 13959422032) (lf 1564833) (lf 1564833)) (lf 8781650092566125297806) (lf 137454927200446) (lf 1080949679992307736)) (node (node (lf 12550758539) (lf 81366276538380) (lf 12550758539) (lf 12550758539)) (lf 104576584825608357357961242) (lf 3342661) (lf 1134992876326617116))))) (node (node (node (node (node (lf 155659) (lf 783718700582027304) (lf 155659) (lf 155659)) (node (lf 1540266) (lf 107756703219724) (lf 1540266) (lf 1540266)) (lf 138003542139083) (lf 3293515)) (node (node (lf 909820593553129611) (lf 981884780768084022) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12886393000) (lf 8707800032884510294036) (lf 12886393000) (lf 12886393000)) (lf 6778560549) (lf 1080953530431176720)) (node (node (lf 1237015) (lf 990873288258060308) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 107759924707376) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 79171279847440)) (node (node (lf 1826971) (lf 14966997074) (lf 1826971) (lf 1826971)) (lf 7583965263) (lf 8657969217) (lf 92365419511832))) (node (node (node (lf 872488965) (lf 9298023796645367906344) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 13153894412) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057749) (lf 3375457)) (node (node (lf 13892722831) (lf 8855401031261475225664) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 7785021476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1974501) (lf 864783498371137576)) (node (node (lf 1946378259) (lf 14966226980) (lf 1946378259) (lf 1946378259)) (node (lf 5436399625) (lf 103366038880306) (lf 5436399625) (lf 5436399625)) (lf 137455262646450) (lf 756683908678221840)) (node (node (lf 6509830161) (lf 9126903816) (lf 6509830161) (lf 6509830161)) (lf 102158438020456222141603906) (lf 3424537) (lf 1080977167783411736))) (node (node (node (lf 2617434119) (lf 8855256906177794457646) (lf 2617434119) (lf 2617434119)) (node (lf 133603213598867) (lf 93468420816916) (lf 133603213598867) (lf 133603213598867)) (lf 794719) (lf 3285391)) (node (node (lf 114908697059465) (lf 8043744303011894837332) (lf 114908697059465) (lf 114908697059465)) (node (lf 139101174472891) (lf 13959299108) (lf 139101174472891) (lf 139101174472891)) (lf 16846250155) (lf 864791194952532022)) (node (node (lf 51129237020685) (lf 1004417078058942514) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906513099) (lf 114361826410556) (lf 15906513099) (lf 15906513099)) (lf 16846250171) (lf 7084387473004291375120)) (node (node (lf 30239724216359) (lf 6936723444023752441864) (lf 30239724216359) (lf 30239724216359)) (lf 64327672045651) (lf 3424553) (lf 7600842270470639566876))) (node (node (node (lf 92918464454791) (lf 954858784957300782) (lf 92918464454791) (lf 92918464454791)) (node (lf 1387141673934684180) (lf 801722105317441556) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1990885) (lf 3359103)) (node (node (lf 14161240211) (lf 1564767) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 936842186350526506) (lf 1564847) (lf 1564847)) (lf 1941733) (lf 1135020366734786638)) (node (node (lf 990895282651873428) (lf 13288333382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912858300615) (lf 129755660517446) (lf 114912858300615) (lf 114912858300615)) (lf 1056863) (lf 8855401004873196158992)) (node (node (lf 1333091880732508168) (lf 8117414143935113560072) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 990909030104334484) (lf 3375425) (lf 7822347314543632957468)))) (node (node (node (node (lf 1204357) (lf 819747497601056808) (lf 1204357) (lf 1204357)) (node (lf 1933500) (lf 294924) (lf 1933500) (lf 1933500)) (lf 9224371956933029675210) (lf 3490127)) (node (node (lf 1206980094371930122) (lf 9298023806540972556346) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 67623924949035) (lf 9933062164) (lf 67623924949035) (lf 67623924949035)) (lf 1892455) (lf 116559171977240)) (node (node (lf 12282159251) (lf 122606955348004) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 13556596784) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13577380161132323012656) (lf 6420169578360718196752)) (node (node (lf 1564815) (lf 14764728412) (lf 1564815) (lf 1564815)) (lf 62127843434513) (lf 3285391) (lf 927837185984806936))) (node (node (node (lf 1409392645) (lf 8043735271623384268840) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688745) (lf 950284) (lf 62125695688745) (lf 62125695688745)) (lf 12839492374438441861204) (lf 3490145)) (node (node (lf 13892706439) (lf 1080969471202164800) (lf 13892706439) (lf 13892706439)) (node (lf 1548349) (lf 11945787428) (lf 1548349) (lf 1548349)) (lf 1925227) (lf 92369916264488)) (node (node (lf 10537361555) (lf 105014501474342) (lf 10537361555) (lf 10537361555)) (node (lf 50033081278475) (lf 882803391284674610) (lf 50033081278475) (lf 50033081278475)) (lf 13798700558169410289718) (lf 6862972500923845558288)) (node (node (lf 12953329809) (lf 666607514862911496) (lf 12953329809) (lf 12953329809)) (lf 118211795902611) (lf 3440925) (lf 1135023662652096536))) (node (node (node (lf 11208302727) (lf 8855274920576303972398) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 891794094777827348) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1827035) (lf 3506545)) (node (node (lf 114358941237384) (lf 981901273442500692) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953559197) (lf 14764703780) (lf 12953559197) (lf 12953559197)) (lf 68727060930661) (lf 927843788759089210)) (node (node (lf 85837127663781805736280084) (lf 1062972119552196658) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14832771269) (lf 108864805060676) (lf 14832771269) (lf 14832771269)) (lf 68727329366109) (lf 7896071233846752313360)) (node (node (lf 100617059360903) (lf 801715503818473480) (lf 100617059360903) (lf 100617059360903)) (lf 64327135158293) (lf 3359023) (lf 783712103512260636))) (node (node (node (lf 756683911430455428) (lf 9298122879135705120814) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 65424633258023) (lf 7674692292762348781588) (lf 65424633258023) (lf 65424633258023)) (lf 1990887) (lf 3539327)) (node (node (lf 1946329107) (lf 936823495659749384) (lf 1946329107) (lf 1946329107)) (node (lf 96718788228421268288176160) (lf 120957688315946) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7584210991) (lf 119857706958938)) (node (node (lf 221207) (lf 1004418179181199434) (lf 221207) (lf 221207)) (node (lf 114912858267791) (lf 945870278742392912) (lf 114912858267791) (lf 114912858267791)) (lf 909407) (lf 1080943082923098128)) (node (node (lf 1384585) (lf 108860778528776) (lf 1384585) (lf 1384585)) (lf 12618104422856248573974) (lf 3506497) (lf 8043735265026314502172)))) (node (node (node (node (lf 1204359) (lf 8043618178033072422952) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 97859890708492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9224371956382669815962) (lf 3359063)) (node (node (lf 1140973579) (lf 927847082797678656) (lf 1140973579) (lf 1140973579)) (node (lf 103916399648939) (lf 11140382756) (lf 103916399648939) (lf 103916399648939)) (lf 1958119) (lf 756694358065217564)) (node (node (lf 14429905047) (lf 122609103093796) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 13959299120) (lf 118211393151111) (lf 118211393151111)) (lf 132507124990160) (lf 8855139796094808195088)) (node (node (lf 2214830105) (lf 1564788) (lf 2214830105) (lf 2214830105)) (lf 62128917192721) (lf 3244301) (lf 1080959575597105176))) (node (node (node (lf 4630683653) (lf 963862685677174824) (lf 4630683653) (lf 4630683653)) (node (lf 35737416572945) (lf 846758097832935444) (lf 35737416572945) (lf 35737416572945)) (lf 16980353243) (lf 3228003)) (node (node (lf 26939175854089) (lf 954876377143345230) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107771) (lf 12616957988) (lf 8389107771) (lf 8389107771)) (lf 7181262891) (lf 837765199141748782)) (node (node (lf 12550627475) (lf 14966669354) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519691862294538) (lf 120958225186866) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255135803) (lf 7895990169053459496976)) (node (node (lf 319523) (lf 81372987424776) (lf 319523) (lf 319523)) (lf 133605092909203) (lf 3440927) (lf 6862945485923151052828))) (node (node (node (lf 11208417415) (lf 8043645202929371578414) (lf 11208417415) (lf 11208417415)) (node (lf 7852236851) (lf 81371645476884) (lf 7852236851) (lf 7852236851)) (lf 12987084341976450695200) (lf 3309943)) (node (node (lf 5570453523) (lf 1135023662652194900) (lf 5570453523) (lf 5570453523)) (node (lf 1135012671898730652) (lf 801731996492890150) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1639378441600868452) (lf 963875884313002048)) (node (node (lf 121508719730843) (lf 990895278490615868) (lf 121508719730843) (lf 121508719730843)) (node (lf 120960239354052) (lf 120959433146436) (lf 120960239354052) (lf 120960239354052)) (lf 114852675792886373586534460) (lf 7822347307946563190800)) (node (node (lf 8486285992611741450374) (lf 74774575710216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 64327135043605) (lf 3424567) (lf 7822239228152575868956))) (node (node (node (lf 1138699) (lf 1135002771931267118) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 846758101591228436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1990851) (lf 734172510832263184)) (node (node (lf 5704491029) (lf 778252) (lf 5704491029) (lf 5704491029)) (node (lf 565315) (lf 11945787440) (lf 565315) (lf 565315)) (lf 16175194319) (lf 1135039058432458864)) (node (node (lf 1319067) (lf 122609103437898) (lf 1319067) (lf 1319067)) (node (lf 131405532684431) (lf 120960372670546) (lf 131405532684431) (lf 131405532684431)) (lf 2056383) (lf 864776894657298456)) (node (node (lf 12550791339) (lf 115457848393736) (lf 12550791339) (lf 12550791339)) (lf 122060220809366) (lf 3227973) (lf 981870487116922908)))) (node (node (node (node (lf 1335443) (lf 7822284270745919422504) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 120952453464076) (lf 131403384971407) (lf 131403384971407)) (lf 53332555816989) (lf 3490139)) (node (node (lf 5301985295) (lf 954868680561950784) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393259) (lf 111055640854564) (lf 138001394393259) (lf 138001394393259)) (lf 16040911015) (lf 1080953531236483100)) (node (node (lf 1261025489527685140) (lf 778276) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1035945575395639430) (lf 14764703792) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7718199347) (lf 6862945479326081286160)) (node (node (lf 2214797329) (lf 666607512983797768) (lf 2214797329) (lf 2214797329)) (lf 16174948497) (lf 3490065) (lf 105559559241752))) (node (node (node (lf 13221666949) (lf 1134999473396383784) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1062930883167944724) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3244397)) (node (node (lf 44533509398537) (lf 9298122896727891165262) (lf 44533509398537) (lf 44533509398537)) (node (lf 68723839311901) (lf 107759924707364) (lf 68723839311901) (lf 68723839311901)) (lf 15906726059) (lf 981880387217866798)) (node (node (lf 14698373275) (lf 778288) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 107764756545596) (lf 14698504331) (lf 14698504331)) (lf 16980598971) (lf 9297942718657935556624)) (node (node (lf 1400995) (lf 936823494652755976) (lf 1400995) (lf 1400995)) (lf 8929206032956583854226) (lf 3227941) (lf 756690505747988508))) (node (node (node (lf 22541666230281) (lf 7822347324439237607470) (lf 22541666230281) (lf 22541666230281)) (node (lf 4093943829) (lf 7674647256766074994708) (lf 4093943829) (lf 4093943829)) (lf 876647) (lf 3391869)) (node (node (lf 14161191059) (lf 1080981565830070358) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 7231970444888118886438) (lf 516143) (lf 516143)) (lf 16980517101) (lf 1135012670153392192)) (node (node (lf 121508719730837) (lf 13154115652) (lf 121508719730837) (lf 121508719730837)) (node (lf 129757137731780) (lf 111063962566726) (lf 129757137731780) (lf 129757137731780)) (lf 1139548160517701820) (lf 954842292282884112)) (node (node (lf 26940786663461) (lf 97865662087176) (lf 26940786663461) (lf 26940786663461)) (lf 121510330671253) (lf 3473723) (lf 7822284264148849655836))) (node (node (node (lf 11476787339) (lf 8855301946572114755638) (lf 11476787339) (lf 11476787339)) (node (lf 855784546461073558) (lf 7674755343157132083220) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693637) (lf 864780748316999696)) (node (node (lf 116558702747794) (lf 936830092729516052) (lf 116558702747794) (lf 116558702747794)) (node (lf 1614019) (lf 12616958000) (lf 1614019) (lf 1614019)) (lf 16040911055) (lf 837748699420622864)) (node (node (lf 1826977) (lf 14966980688) (lf 1826977) (lf 1826977)) (lf 8781650092566125265038) (lf 8658067569) (lf 783718697226534936)) (node (node (lf 15772115115) (lf 81367081844748) (lf 15772115115) (lf 15772115115)) (lf 104576584825608357357895706) (lf 3424585) (lf 9298239962830412316700))))))
set_option maxRecDepth 524288 in
private def p18075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f42aa450185ce140232bc02f173d195623e8bae8c9b0b645e1412d889204b22c9c53b177101f603e85928c630b7c5fd462584762f6230fc2d917bd0bde17b8bf087ff11241ff42f185b20bc210ac2df042907ce0dc81f28be706945c24459888e11620e5c1b7039507260db81c8842f0b7c10b433585f60cd213ac2dd04e909ce16e827284330b7c10c43a785b22df2176c2d905d90bae16c82ea86130bdc18442fd85fa0e9a1b1c44d06c516de2f985b68be317cc2f845e38be6178a2ecc5f30bb1174e2f985d28b4317cc2d041758c6205d22d8c6310b61183e318860e8bcb18c430f459f8c62167a2d4c6310b51170e2f285c28b3717942cd40098c4a00222ccc6250b31192e326864a8c1b193430645d18c9a17422eac6590ba917fe32c85fe8c8f198432f461d8cc2187231bc6690c6d164633485908c3719a430d46178cd2185a2edc6690bb5188e32386228c43195431046038caa180a2cbc6550b2d16ee32d85ba8ae319ac2b8463b8cde15c231cc66d0ae118de33385708a5f195c29744618c72118231ac63708c116ee31a84608b7318ec23041758b7205d22dbc5bb02e916d62db81748b2316d40ba40098b2200222c6c58d0011162e2c580088b5b067422384590c5219842d68129029e197c29a85530c4e19a42ed825d052530761a0836706bd0a4616d829085270b6c149429585b60a521fec44907f90fb622583ec87df112c1f74365889a0d92199c2fb06650cde17d833686630bec19843a985fa0ea222bc44708ad11562238454960306a458042a785c60a9a187c2ff061d301e0de8c06981b06fc6064c0385c6300a605c30518152f760d38bdc977b16245de4bf3896e2fca5f0c1af17c12f5e2928bd6806f0bdc01b4ba783822e9a5ddc2db17752f1e2278bc681ff0b9c07f422385ce088a114c2e704510e062298380881f113c207434186060d021bdc45306f50de6229837886ff114c1bf427f85ca09fa1dcc30507710ab617182ac854b0b8c15241d9837a07620eac1bd03a9076e0de81da84930704124424d838209321e0c30507810eee18283ba83a706f40e9431f86020c7a1fcc45107f10fde22883f684a30704128424b8382092a127c1c1049d080e0df820286430c04190431d86020c7218cc30106310c6e180831a877f0c141df43f388a20fca1fac45107e9105e22784168827113c2094411889e104220ac44f08290b4e0d682d2974b11445d24bb783822eda26bc1bd09ad302601d8c0901f9306e08f8c198c56169e32c85a68207037c08145c78cb2171a2ebc6590bad05860998160982f02b405480229603111c2c48456943f29545808145143d305660a83cf079629e260aca8b07ae2d521dec3050779304e17380a501fd30460ce85b38c66053c29bc5f30b6504b60968537074a0ff2153c53f054d116e223845a861f00f418744f589ea13cc23c4c0f888e06742148456877b14941de44e189c215721dec0e90779303618184c908f10aa617182a88b9b17942e64c0b81be0efa604c01700d5301e02781d8980b127c2be4c038a7e0aa2600c30507792ffe5e780d508f212e42ae4bfd8602126418e4b93837a126c0ea45cf9726173a5fdc09b042d0aae17182aa97f30b8c29f82aa97ef04cc0b24bf583560342113c2e7044d140611184fd8a0213f423c41f5837201e40fa459385f612dc2c98bf3837201f40fa4bf188fe0c222e4c47f09660bdc0dc8079006607d42e483088bf718942fd4bef88da11bc2a54bed88ca119c2a54b8389422e0a5f5c0f7029d2fa61cb858509de2f9e3168be58c9a192c2874be389de0b7c11a809b04292f8605280d085a70b4c17a4bdf8b060bb25eec4470b0a0e5c22c4bdb835e0bd206acbcf0af9033e06a817b019d2f6611782390e612d7605380cc957b2af4242848116b92af655e847d157d2f5e07483c084ef0b7413b4bbd85b22ef25eac6690b9d2f4e3148bd18cc216b25e7c53b0a7211e25e6caa115b207844e941d7837a075a5c1c1bd17052f2e0d780d487ff04ac1ff4bc989de08bc287437d88a602c41be4bc78a820ec42094bc5814a033a5e1c44703522ef422c8bc18bde18be318862e977f14e4168855c977b06a41784bbb8a6e04b41494bb989e615f25dbc52501d209325dac0a502d306bc065416782ce05dc0b44bad88c22eb426a4bb389f2145a5d8c63f0b7d2ebe2a784d4975b18f432d8634975712c426845f78bee18fe32a863e8b932eac2e446018c022eae32d85f4806f120c01b83d706112ea6288857c974f148c2a4824e974b045c1fb4ba381222e86300865b0b292e7e0a38092973b0e64082c4f70a2d03fe27c822680eb041400780fe80e701d4005807289af126c0f5827d00ae0762269c4d708ba134a5cdc0fd1733036c06c819286fb140c1be422585ce08925cbc4530a060e025cac45306f92e4e33486489723196c30046158cb617222c7c58f0c29164e19a85930b952e3e26a86078c02196c31e422185ce08822c9c5930c0d171632d85c4971b0bfc1874b8b818a2e26316859d8c9a16725c3c111022a008a089c113021e008a17ac2e105e92e1604d823101852e0e02d81d885df0b64177406780ce01a40114b8182f206040b249fd82f6060c0b241c3836a070a4cfcb7f133e009c01589fc933f2dfc4d58031133d2dfe014802f006a26825bec1a905d9) (ReplayFast.packedGroup 6 0x9744884cff99fe1fc2694c8b911aa0e343b04bf983ee2fe2112c2970449349e41e83851055349600b824c9a4722d421388c29a43013c6554d1f82be01d2334c1a70cd1185e08f85fd8b520bb22c6c0dd01f9147e2fe81430b3602421f7c5a30c2e0fba06bc2fb0a3e035c2c641e9807607a46824d0388a2113c6814d1d84b6252a68dc03f091a2e325dcc5851771147e1fd851e9a330374127458d8b1e163268bc10b0346160468acc1b08ad2e8e5d183369a0311442298d009a270f741dd4d11889e1fd4469841f11ad343e22784531a1b021426483409a1711442278bd69a131144227845306320c6c23680150681335601c8cd4842b027c10a4d0797ca0bc22cbc585072e2f9c5ee458b8b2e162a5f2cbe50bd9341602780709a07037c1e043bb88a2113c06f83ba97af0c145eb4d0180a20c6a2abc5810aad33fe3fa87ef883a1fba67ec549027e0aaa623c5830a66311a2fbc4b108fe17da0e4c049039126f624d8cf2936326c412d825d135526c64d88265137914ae2a7852a99f718245c885c30c7a070c26881dd0a0e12b267cc07b011933de03d84b1066933d625981f499e709e40ec4cf18a7e1572677c27904992e3e03d84b1171e0cd24d2c03100562692676c1df038533ae01c8487061133a62c484588a3f035c28f83a889ab12cc26a45f7861217dc2684cd599aa070a673c01d0491339617182e51909335666a85c08cab12cc32a4ce397621342649c59517220cd25f9c235047a1e3247dc8fb05ca0b9c0f58b928c630b8c17385b9841e081c25f8202896f12dc2dc8bf28b9f08d464985cf0c61338611e823510a5337e00580170201337603c808c99b71324042820282eb113404f8174925f01ec4974cd980a20c7a66bc07b012133562fd8308925f17042cc809084a303a4292825092170e7c06848fb91f6242a494c01d020123ee47d892904b624ba669c5970b7d33462458b8c999f126418f4ccd81be040247dc2e305ca321447d8265125d332e01f8b8c9993122c1874c9389de324a123c587034a08f41234cc588de0c746624cc7837e06f41114cc5876e0fd2661c5230af9155629a855498df008c60b8c6e9983060420b4cbf85ce064a65ec1ab02c9104e09f85490825316e0d180610726316a65dc0a10146008a60fcc1f05e132e6094853505252fe61658bf8996f160420e8458996b0b3c17a4cb3834e0e4c22d4cb18bae1772657c42b106932b6212842311ad1fb61c883850fd919be299866e81c7039c0718192995700f40384ca987560fca653c00d002a01c2619c1a31865329621283369947068415e861e99430b8c0998192993f10fc1b1812f0045327628180b106fd31ee0868c7a986b05645cc4bfb83522fea601c2d518a919260998c028b5f04ac2118bea8b2318dc32441cf815a073c11342db834e30d205bc3ab07ed02d609482db033202dc0a680b5017216d42d3811a816f16bc2d585a70b2202dc08d4c8f991e04e41244c7f8a0631fa64dc2211933062413f4c9780c2048a647cbb7191e092a64ac0f1032e053a649c2350a1931c6638814e9923096c4eb4c8f8a46104a646c60d0c59322e1648bf6825f04bc07c8162991309045dd4c8784820a4a627c235189d176608685d8990b0374124463b822e0fe22ecc44b05b614b412082770bb218ea337c5810cdd2ca61208b289907305c1134c81860a0c0c2084c7f8162089a63ec12302e2030a63dc52d04ed0cfe1d5841107ee0cfc5c34c798212310e1c98c4298ef00ec0368c75802e03f2639c183172930962198c2498e316c42f045ad885616b2637c1f904493126250805b063d2e7e1618c48824f02c45cf40ef81de049a636c54703fe0aaa62cc2e318b131ae01d866b004531a65a68a7307ae2cfa336c66d08ad2fc60d48bf098cf03740804c658b6217ba624c1f705ea05dc0bd8c4898c70f7c03a4c61825e04c4033429582520ae414a4c5f826a059262ec61d0c151926324850c8b43018c2d04c5b88b6306409246458b36191262cc5430af90856278821498af06b45fb4c5589d2083a629c4c7040531462a382aa989f13bc313862d17aa192c5f1850d03e2132c1064c4d8856160422c4c4b83ee08225f4c23517d13126332857305550a5629a8294988f0bbc2aa86470bd1311603080c2985704d46154bb997721432621c1a700c230ce22d8c1902450d8e07d8162865b0cb41b140c580c230cc0624c4197f630fe2f7862f08b530f604f836498770e5c22d4127824e053a61cc397047a2fc25ecc4ed17b1091e1778c1f018104de2a18137048e0ab2332c1f7044914de29b8664986f080c1054c35818630ce2ce862d08b519be33784589863126c0eb4c2f89320de2616c4ed06c530ae19c841498532ec426a4c278c9e143a612c339184704fc2a484149843161c1774c1f8b3e17ba5fdc58905dd1396272855a97e316241778bdf978211625ecc09d06c52f0e276831306c919462f8865097732ee422d45a98b5217ba5dcc62f0c9d2ebe27c8224973f140c1124b8b8936301a5c4c4cb0415168606185a10a1d2e162c785f887fb14cc1fe4b7d88ae19be2aa866d8c8e18a22e6cb89018516e62e685b88cd7012c02681928cd30e5c5c58bdc8c7305d431c45a18b421942333ca9d09062a9a330c4e31765197e27c82228bc7178c319465b81d2149412746598aa6)) (q (ReplayFast.packedGroup 6 0x229e07483be90ff229c43f47458fc608d43e24741916608d442e472d8e821cb43a248a7846a210a38cc2bd05761c62436c687046619fa423c231108d1cb6119872c8edf1cfc11987728e9f0c945b447378ede1d3c39b476790da1d9a3b7c76f046a08c4453486d9bea08f46fb476f90aa08f443647679be21dba3a7c74f04661d9a6fac8af046221d25f9cdf517e61c0411986fc9bef08d442c4df58f421c2411887969be710cc1e083e49a8b35143a84df18e7608cc3a84ac193820c9c5604def81be0f826a1c3890dc534fe6a18d3e9bdb2b1c541826516e10ae612082b89bd70e7c1ac47a587220e1c3d2408783fa021a6f4c0811bc12ac61198866947f28fc12e8ab09bcf029c1bd4aef8fb6223415a87e294cb096c53243af875e0fda572c1a9033a068c3bb421395de084c5724de596b6378e12d8b2c9bc3130c10149ef93de27cc5a9832516c1306e2c28c1a9bbf127418c4bc182f22f026d3cdaf1b4d1f7615882bb057a1f72069c17901a53776105820f0592080a6edc79f032e1f825b3c1bf041505360cd82bb16ce31940a647db85760ac43ed47ff8ffe08cc6ecc2bb057a1f4a3ffc2bb057a1ffa391c727070a1c8a6ebc0550639375600782489ba7090463d4dd181ee1dea6e7c3e11b9b037c07e4dcb83060ab26bfc1bf03821b646bf86cc9b9310cc2074d8d82f236326e2c13f1b89371e21984129b8b10cc5e34c9b837e06f40e08c9a8b5f0aec2d74db7958e077c5714a95892e35724e4c9c903ca2a526cfc497095903ce21480f3033e01841c984551b6e18a40b78d9e9b87006418e4b6783362d9a6e0c1e5139536fe1c18d6a9867109c6194dbd88de11d42824c0f81e20aec0cb82ed0bd617bc2d385b1181d36ee15d83a69b7318cc2f88ca28b6716242d94d658ae6359265cc581197132ee2c080f10856306a069c18901a504be21f80cf01a2355c0978163007632ea6c6c18901a1359626f8d649a2b0e7c06745b3857616ca29bc42d0a6d32e60d180f5084e345260ccc1908ad31c60d580a70736034260dc19708ae18ac31485a717a2303e6c6811e857332e415c812918e116ce0d180f1183610a4607816f0b6513ee27f84fa9b6f10a40798455023b306408e4a7d94f229f419289b69b6b06846da4d6f8212068c6b74db581e20aec30b4db3875a36c61fb83f3022a0c726d7c30506020fca6d6c26315a536ae12e8aae9837068c0798c1b181d36a60df81bd1ac1369e5c383f89b4b10f46964da394f20c8c53e4da181ea1ef26cfcbd112ed3676299812b0a6f154c29b814e9b37175c13b4c33857a2c022c5c581186502462c580908cdb045c13f455781e20b04626842b0c5618a42d38bd1023a05bc4bb43ed8cda155a086c10d07d9304607880f50fe52cd66088458955b068c0cf872693872cd45668a3b04ba2ab2092c125138536660d58d369a7b10ac15f8b00826300740988d3c97bf16245ef83a69b2f161422d45d98afe17626cac0390611225e1c38896854315ec2bc827f0542064a285c1a30722142a2fec1a101e20aec2fe81209b2717140e44d91802e01b20e4c4950391363e0cd82bf0c3d334e07183be96cf0aec176450b8b0a142a4fcc031137233724f0c031011e26e666981c28a17142c22d49b193f22d641928b6682d703c408d4125936226e412c89e0824304940b581209b1b05bc0a745ad8b0216b26c5c31d015a08826a4cd7d00b635226c4c65b04fd361e0d1866e9b0b0ebc0114d83886e156a6c0c9c1158e0ca455d4d7f827e0ab26bec05b03ad226644c8385115d2a5e4e081e3152d270e4d889c29af722846b588d48bb314d42ec4d6983420e146b44d79809e013413f4d77852e09fa6bac1a308b535ce4e08abb064a2b026b8c05b17f935be0788d6d9836116a6b5c1a91ad12f060c480ca96032c045e083a69ad3162461f83a69acf0e6c0694d65887a156a049c59919f1023e0498001011d358e0288bfc9ac30294110450b8c5a192c28540d780f6035a6afc1770306032a6aec051063935262818d489a4b0db46a44cf38356032a5f2c2791a4a33ca0ddc39517c9035e0dd80d6896f0bec25b4c6f998e31ba062c19f018914ae23e852a8cdf107433745cf89de173a2d6c2b70b59353624b8d4c9ab700c40e14d5980660c220bac2df02e932b620f8cac86c710fc1b144e5887a13925e1c387178530e60d38c38934b00e44d24cb9857232e2626c19d189930ae21c8c2a874f16241d34d5782ee060c0684d55867a02ac1bd4d53892e15f265ac1ad196935461648cfd83ee33f2662c5730a4e13d24f7c9ef06520c9c5a749ef93de0c8c4f548c5802e0444662475b8eb635441c48395118935463ad8759070e1dba6a7c4c10681353625c848908f11d6e1c98391070a1d6a6a5c1ef00e5352624e831c9a8f01540c94d458712225a6a0cd411a87350c05d80bf1439350e4d380bd13a9350658b8d3f93e602e45154d3d8202058a69dc1ab0146064a59acd3b04b2099459a4d3b9512096c52f4d399986093a69bc453014e064a69ac1a1023d188631086129a6734cc07b80f10f3934ce3bb80f50fbd2f962768be49a632a14564826516e534be1688bda89f713ec23c464d8b1219321b2c09d071e13b41b24d2d8ae6156a695c1af01a12d760d58b5c92ef06740a7490b832205fc485493b92ee343c49d491184ca) (ReplayFast.packedGroup 6 0x2e341d88b9480ef019c19c807681a7257c19488f080ef112c223807700ce00dc4cc8383081e034c20b8183172a0ec429488c881a70e0c033844b088e01dc37586ed006e15cc617854080ef019c1f980770ae60dcc66083f680ef0e0c03383f703120ce45ca4067933200dc033833b088e112422588db00ce0e0c1fb87b100ee03ac1f183e50692045402e806101a61da208ac449088e112c46d844d1182019c1f9831507ee062401b8383172a0df427b887111c6302c25688a903de08cc47540778892111c033844b11b60fdc08a83c30dde113446086f11332261448182fd0c26180c03b895f065223c401d837f83de01c203bc44d08920c345c38077067a0ccc4b8433b8892111c467898507960f3c4af8ccb120501a663282ec80cf0c1401b844d0892112c223838311b623043778069062e0c541bf8067031e029c05583750ed20e54471833b076e111472843b788f213641ac433b888e1124377844b11b60c1419d8d8517190cee2248447007a23c403087b080cf1134224844711820e0c1bf8b950896236c03483150dde0c1401b844506760cf423c8521076e019c255857d1cae20e417388fb110e071c4384067888e11241c188e3095a0e543b4844708921bbc03380ce86ff1124223844d118200dc27b850311c621c460588a9046624fa034c44708921bbc22688c10896236c01b83830eca0dfc27b88e3072a1da44b38d551b3e0c9c6d3806911e11d9622384490896236c0c483f8881f0e0c207844b088e10dc470454586f2379c27b8765072a237a207c40f082215cc63943b18896111c375844d117a112446d86ed0ae613ec1d88dc88a8315042a284789cbf13dc5ca4d5d814e0dfa605c44708921134460838311c60e543b480a7050a12b46cf849906fd2e1601f83dd1719263e1e8898e806f122c01b46219aba23c223dc529171d00de01b8998885f11342248e5e880b11242238e6485fb1124225851b05f90fc6224844b0a360f1c1f8862105f90fc622484470a9e0f1c217403792be11ac234846708f6118c22283290646398c478896711ce247c6b1805100720bdc4c283f1170a0c2401b83c307a2240c605898f0076037c20280230156064c0ad8102970b014423584690bea2e44730897104ca240c01d80df067a008a17bc44908960f2c28d8b8505ed39962a7842e9cc712244c94b85970a0bf2730c44d089212c41984e5f80f60cca72ec4b1066d33b62438cec9cb710ac15f8c389cb3161422c4bdf83522f7a72bc2e50af92aae1ce80a51ae203fa52dc4a7094611e251cca3904ca096c52d4a39947209745554e559986092a729c0150152076407f48c38626230a728c5210af9393e24d81d89c9b03e407d8c16977b161c0d483911779392e17881710bd6169c64b450d89da0e3c2864c1f834a307a724ccf9174233da723c1a500be08dc60fcc1f0185325e0cf8c968b5316a46fe4a43838e290a61dc585187532fe22980b1197d30ee0d38c3a9c870e7c1ad43f187e2016418f4df99c8620243948231104933866708df89c8b12f41a0474f96b61d3c4fd4e439c8608f4119871a9c87200c11a87209bbf312411385031bbd08a60de82289c83004400c806e9c7f06943284e3d856e0af44444e3b834a0bba0ddc1a50b0e06ec1774e179c2e2c126e1c4731b8538e62378dd69c6f01bc025805106fd38d618c831f00aa2e52719c4e90ac138c61678bda8a1f08e427683870a1d38be21e85609b13045c31d8ba509423622716c1a91779381e25384a3179d37fe24c84ac9bd307943244ddb8f6a1f0411987b89b2f051c0a58a4a9afb16142c088b2915f22bc7034cfb899637a261ec19f1bfd13c62788c3c8c9312046ad44a1894235f2166c2cd0c9132062408cfa867f320419f45a1872a16826a4cddb1b2d127e24f8d489c1b1444706411d83460472715c00f002e01c22e3c497091612b20f3c1e70b8e17aa714c011003201c224ec4970a09102e24e83731ab9020e041840b0281389e115823910d1205e0958129102d389605280ca9c47127c0ea48af915e08ac11c88749c0f381c4114e218f121e0c119877e9c3f12741b685048ca319446104e1d87a20c22693cd27070e0e4441446518ca230fa70dc805103e08cc4194e19893e075a333c667090a121c5834e1796460f5c5294e15879617da709c9d515b638460f08aa29c1f2c2c582832513a938167028b169c1b125c705c48909593826117878c915f22bc11788589c0f20f411988069c0b27541948b04914f14944534de988fe2af2572cde915c9376e2c28be695cb2b946ed4977893a36c46ef48998256107c4bb489791320e4444b4dfd8b0e0bc261fc5870a192ef661f8bbc988306a42c48c409bd32b940d0819b0ef50aae0fb813305920aaa513c0df0a4d178e62685e305291ffe1928a268e8b1d043ff82c10e8915ee2bd85790986080c6f4807f03251d066fe823d0e8110d621a855a908f211c38b4e0385a2083a700c4e316cd37c60df820683970b043aa40498092072a43fc2bd10fd211e6f887108e5b211c39647e5856a0adc3f24dfb84be2a22670cce11bf622826ffc1a1032e1c426fec741046221e26fdc23110d10ae60cb80f1057137e63a6876104661cd26fbc85d056e2122446c1a908b51dbe3b7875490ff0adc446484790fe08f44234df589d2157a6f8c2330e1d))) (q (q (ReplayFast.packedGroup 6 0x9ae17f830100922d3c234847113de12b41cc8daf0d5a0c4c355404984d60c0417f8a391ae629041818a19060a0c944e580490b8a16f4676430585fe0c046b9896913de11dc010846908e22da412d826116622d0c126824f05060a6c25685131cad0c0e52082ff060227bc234847106060c140f584ad0a0e14544d889f1064a2d7c18a85f693e30c0c18289f713e238544fd426b86020bfc23b826b004209346b98a6113be096c4fd4a6186020c9423b826b00420934598825b16d1296620e8d16948300b401c89c094730bfc1808e0e94332a5c0ef8dc093ff121c0e14049892a01221e6cc1516b62a3c1e68b788c43194431049e385a231524d4caf9164a096c55243ff985a31741ff453781ee14a429b49a396ee2d5c1e58b7a934308f461f466f83520acc337469181622e5a332c261155d19865368a7507f629c225ecb8318fd102625e840900e62aac3304409897a0b9c68084991ac637fc66c8c7f0162140c232848909162e2c08b8ca70cca01cc7158281041e15f41fb89a11a6e1a440d58b9505ae10242ac8c1c934310340a082d517d9095612a82610c41095612a8a4104ae28d212ac25504c62aca4cbc57d08120efa4c2c2d7041d12f625e8072877f39441df493f99b60d720b0c2c902c104ee49f883c810f04ec043496796a62dc41eb8a828eab067420f8b34897b12f41cd8d62853f131c14f82028bc70144655456988120f9a25ec4bd0bc60b840d78d571b1a34dc6b144bd8602259c28b84991ac633640538755097a15a24b3c4f7152915a67148d8d01a2296c1fb817d0a4215a22f1c4a100a201c424c8dff19b2119424485e30416083c14b866d050d136651c84d892931ac435082330d4d0cfe219833e927f1c9c11a8806897312e425d857c923b1dfc11a86fa866314a419848df91be08ec11c870092072a3c51e825b14c1139e27384db08f122ce3b9823711651d3611c874c8663109c198477d982203dc3be48e791ce1e22480c7f31142235469e88d891e30d341f448eb8cda03a45d248e78e1208dc3d048df8df61e0c11e8788917b04441fb488f872e16b2443c761106608dc4504871847608f440f43ef8582223a091c109034614b41f781228fb310f41f4479d9c4e214c11788a08ea71d4c116822b0e991d4e42982370e691bb623a86ec8c4b18943ce822d04561d4a3cec73d046e216a3cccdf307d11d960e3879c8eb302941134755814e13dc1ce8b94813b02745e18c8d187511660ce841f08b11bc657d825914ad136626c8abe8ddf07fc2a382ac8ddb07ec28046eb856e09046448cb118f51a460c980c900e51a3e1b38d708cbb0d9c18e465184b609841328a588c43188412c825f1655188653b825314cd178e0068c368bbf177c395823d104d177e11c823b0ea917463ee87e50fb115b64cb891d05c60b94132825b120232144a4432d8bde183c1c784ed013a0cb42f6864b0a1a132c1ad456988a215f21d5c3ab1b8d14be004852e8aab08f41c78650852b2e6408041f184722ef20e3c5690f0a1eac0f887ad038e1c0c65a877905c21a3c34884e3173a1e8c1c6855505ea0a540bf84a70946352c031856d05821ebc5df8bfe8adb128c25389e313ce144c2be80d50a82110a2b4c1f109561eb20f8c1f10f55157e2b4829283e332d43bc81c70e0606641cb85850aaa0a5472c8c4f0f222e7c3cd8cb50ef2071c38183970b5a1ebc15a855503e20a0412087988aab32d43bc82d105861ebc2d6879a852b32d43bc842b0f5e106420f87a90a7a37d20f8ccb50ef21eac0e3870309d207c420c841f0abe14f43d441f182522f7431385db041a07c414842739ae218ea10cc25d154d071e1398bdb05860a043cd8799048232d43bc82c1025214d414985db0cba08640e381f104ea1eb42bf8b890aa909d6271820a838f0a040e382739a5e1eba0e3c799196a1de41428bdb0f0a0b0c3cd8295048217742ef85d70ba2071c3c88be10706178c3d54219996a1de421587aa838f071c139827502e215b410c4619816239446694613846a13bc2c28c3b072e2f9a2a2c4a5095211e226cca39165e096453d4315862a2d3a225c48513c108a60df8228811b02e404644458902338c32444178062024e04985c0881f007400680fc87db06840d28706876f365c4ff814914310ed6228845301750ec6271875a867707b469043318b020fb218acb6907962d8a09ec51b075104e63c480f10f81045625080b11ae1034e30e8618819b268c4d4825b134102ee24c8318806f04f401b40678a9230aa02ac49919b100de09c8022804b111c226802500aa034c22588bd00ce00dc1c18ca907f20c3c0bc8189019a23dc47880bb0eb101de1da8db080ab111c2268025089622f424c8db1063a002c033803707562e34310832912bd009603b806700aa0ed41d58305006e0e0c01280d3171a0ce400884fb06f1034e4af832312cd0096033833900aa0c5403b8067076a0eac1828037089a11241c180d3171a004401284fb0a8211e45ca84af030610541aa8971123e264c640833081a70e0c1be8055062a01dc0338305006e1114473895f065223c40698b95014e0454255857d1c82150208ac447095a24fc142876681a713dc0f78d9e80ab019c19c811500aa126466c80d280ab019c19c8115006e0e0c24c8054822b112c22383830a89015618f800b00aa) (ReplayFast.packedGroup 6 0x2f8c10b804303ea172c00482f906ca19ca367c9f10d06107c6f882af05862f7c33f44699c0211a234fc2cf1be111a66f884690d3e1b3c167828c8d9f37c436782cf0db91b3e37986c99be20abc62044698de637c415786cf0d921bdc2348c410db91b266f882af08562fc436e82c30d911b3e6f8828d05a20b0c37b86c98b5a1b4a362c439026a1afa361c0591a8d1b0634581628d7f06ac0b146bd9572097455446bb815e008a313c4a106fa35c2049c0b90056024c6f445f7957627040168ad10bee2b12273c1090c990436299841d0c6e189c35640df807e037c1ee810081a7034c08640138026139a35cc01319051ade00986ec8a8b004c2a245418026150201bc013006d1ad60098e4c8d67004c70346af8026296a353c01318c113ee00984fa825f004c09746a380263312350c0131a991a660098c6e8d2f004c64f44fd802613f2345c01318d513d600984f48a03004c28040d58026035233dc013179d044e00981128cbf004c5c340238026008a23cc01308f118e615b8c8884ef17ac2f385d70bb609da201c52108060f02269c54f09a517a610e820a8433086454c45538a52109c2a9428f851e0d62010c185004106ee11e81ba84db09b44a44255855e095203bc46f00ed10d629e84348bab00e467645af807227fa2d0c58911190fb60d483ec8ad716246be455f804a23fa2abc0251279153601288ee89ab00944c044b7804a23d225ac02512d510ee0128978865b00944be43058026084400d8c1685a7067459a42cd833a155a156c46f1b650a961608cba837306e425b40c587260312149c2b10fc90a460cd85ae851f0d7c21c8340851b006c1468231046a1b72146c86d00350a2e21d8cbc84df007c00880fc84db006c115822f0db908262128c94837f14c429985351afd04b60d68c5e812b11ac23984ac8037006c0de81bf1ac2006c096809505a60e8204ac01b04de02546d48291060a0e341698686812b09bc152801b012a36a433c82850cfe0a346b54095812a09bc152801b038206f40df8cc7044215cc0c1817b055a082435186a705ea32d416886970b5a1aca104c01b012a326c10482850d8d082600d826f012a06fc0de865f050a1b742c28c790d19025613780b3088e006c09681bd037e16241668209047a0a2c1498bfb051e331c11084eb012a326c13686c88517006c13782cd041208f40e081bf15ea0a2c5734209837e0b4c6b582af0566082437b42cd803609bc16681c1037a06fc663865f044215cc6e586d2860b04b40de81bf0cbe1b92166c589025a070411e828d17e22fec14786cf13e21b8420f841d0d360b34373428f883208f4196428d855e37c2137c01b025a1b8c15286af05a61bcc276844d038206f40df8da9198e088434282910ae602540c18c9b055a1b2c368826d050a1b6a136c2dd038206f40df823d0b0e069457a8ae715b20a34147826d04de18e2169c1bd037e197a152c01b037a06fc32f846b08e607742564291803604b415282910d090a9600d812d072e0e3c371429398722fc4148c38b0d0109a62158bf084530694182412d8162140c11440d381a604b2133c1ef0959006e700801a83e7132c5b3414d97a217a417540798bde18bc659401b803601e4601869880f329d416986b90576066c361858705da17b432585e70bb617ac2ea801b054e1adc094854d054a0534149826704d20a442b584b5090a00c403c81f30d82172c30a85990c7a337426a839713410a9e0e081bf05960a9a152c2410d6a07040de866d0d7a0b4c35c82bb03361b0c2c382ed0bd6169c2aa868a80370b4c362801b0d320a9435f89f105ae37c2152c2d30d7204ac21282a50d15006e2af85ef0c5e0b4c35c86c30b0e006c33d8cb30d81006e362801b0d6e0b4c35c82b318e21aec3608d690d15157e36282d30d72328c345401b838206fc164801a88d30b440df820989d20822169c55f08d21adc15a82b705a61b1208dc19f00be046a2afc4690d6e070400c80110b421a64718867b05020a1435a868b00d61a84120805f059e2762169c2d30d3109de2af82768b43050c00f80110d1603f423486b7038206f414082850d6a1a8412080f1146a29140ef8a4888d307040df85a10d3211a453ac0f10d1511a60e081bf0b420b0c15386c514ea1a6416089f108d21afa53ac6990582070400f80110d1603f40788651146d11a623486c093e304fc4f84a71893607b46034a6783520e2c27688e694c305ec0c181629483004c2a1854714b528e62718516943f108c216842911c90ede1db8a1e93e307040df85490559272e0cd81990cfd18963128df8910f0af415d87f490e320c43de881f1a7a20d23a6c88710e21d3439248e78b0e341a46fc8df11cd271e4e38ae1064a2b7a4e2c5850c9926c62c48e2c821b14b4086489987020e82356c58108ad04361d2810c8d5703c444c464d834635b22eec1ab1c491686162801a8aab042c69a447787222f22238c23b0b4111a620f819d0b0236721bfcd9b0bb90c5611c864c860b13b42aa43038b06307a180c20f04160b0c10142a5857e32546328ca2826707940ef89c48043061c2be401b82660a92009c0210036004c1bf42ff890e335212fc26104be2a3a135c43f07c10126015848119c6070a010c2ff00922aec135847700420a0c5ad824d1bc509ae17f804913d628e413581e51575)) (q (ReplayFast.packedGroup 6 0x10640dc83e282ff126c256413d830e063409e848900da10640d9846f032205fc4858267019504f609e818d00da106422983a10eb6352c4c1891907c2342c0da413d831a04f418881870a2a352c4f741b584b6250c4a3832911d906360c6818706a204f4479832712fd06360c38351032205fc0688d4a830f061c09ec3b512d1001e72e80070279061e0c3823303e608fc17c806d08320f840d983a31a1614640c6849504b624aa0c6c48500da0f0c0c68d9504b6250a0c6c485036a17d42dd825b031a12c425982171a1e24ca11fc233030e07cc17c81b500da0f0c20c8931133a259424a8cfb1b2a17d40d985190b7612c4259893a83e726540da84810aea10642ad899b05f2113c229854f125a241424a8d13130e146c11f88c303e6343c49b84b3175908fe228844f08a6237447088bf03e60e141a1897e830f08cc03683c3124e243449288f908fa061c0db823f04de245c12382fb0b76194c295426f924e24942a7818708fa09bc684891484df08fc0db82f9092a2eb2123c45108a6123c24a8319122908fe25884b3122e343c487423381d608cc0dccd0b037108ce075806d08320f8a10bc451089e25145eb896e831b1144227894f17ae262a0c3c5190a36340c48d40ef81de22da036c575083201b40c6855a80db01b410b81871a21085e2278a1f042e106c21087fc842f113c50f87f9084e1fda0c6c06d089e063410b823f0466091c1378a1f0852137c471426f889e0e143fb42478836108421187fd09be1fea119c2330846113c22987e90852230211fc18d042e113c229823f084610a41c388c0847f063410b806d070e08ce22784530fd6106c3f44217847e085c1dd823307aa2412119c90913060f4c119423f878e0f144c1823386a2259210bc98d12f60f441a8895c831b01b40c384e91a21061e036844f030e1fbc3f84187889e10ac21288ce80db01b420c817f030e058a036c24705aa0eec0c6806d0842085c119898680db085c12382af083205fc0c3844f059e0b540b188a9089e23942c180eb089e114446d87b1034201b210bc18d048e113c213841b042e0b5416788ac842f091c16a8247055e35ac0c8838317ea085a0c6c247055e10640bf8187089e06341678163113a03ac22788cf0b1206a422888c700da1ea20c6c247055e10640bf8187031a08fc13782cf02c6228c22888cd01d60e9c2f585a70aaa1eba137c2d5048d08fe16a88d6831b091c157841908a205fc20e88c919160b3c448889f0dd62204137818d04fe08fc5dd85db0bce328c3d5426f84f208261048920848f10640bf818702c908ce228844f11c223941d288d6842f114c10b841b083a22ec1c68762842f113c2298215071a348a10ac75d084e1db2104cd1d133507d64aa892104c2266a0f9c97307f6261a0dfc10b0c9906e60dc890911f2096c47e41b99222254412c892683670fa468183e0834b140c22982e70c310666203856882eb16046214151947e099453240ef871a0e3c46a40c3846208dc4034043894218ea004c043001213dc061851709c6010a061c04307320022045c53d1b0501b6085861680d704ac104404380da1a1c00d80190022022c33c806b045e03bc7088042811701b433a801b0d0e13bc142828d0cfe068404588e68183281450b825b1441010e0e081bd008501b6060828d00320044036801b01de018406140ef83820222061c6950d1a13bc0d288e7072e1a4a060c2850129022e045868707261bca045c39507221a12044c9bb1922273a021cad71526096c56e4009808600241c980091a86010e0048681070a1a12004c04308d2002400d82350b0a13bc0448c268087010c6f8868901160b4433f408b8012006c2348df1055e0302021c4690012006c6f882af0086022c060c2331881022e33f869f0cee1b3c2d6867c808700240d384690036010c045823509de2ee2045c08b003610ac11a84ef0b2d022e00d823509de026c2c2808b184e13340d3862f0b3e183c65b80c30182009c5ec807b1745022e6f8869b059e1b52044c62f1875010e00d8469046a1b24004c01b08d213bc6f882af0d0a08d400480430db500260048df1059e1a72004c6851be20224168801b08d208d40048143038200640de847301161b3436a826f01de292412086c70cda0c8436b8313149d03be078868c8117006c11a84ef1be20abc021408988d2002437186f5089a066400d823509de0b7c0e081bd0afe1b44094853516ce132c2e7850d0b22193c0ba810704e209fc365404794ae292412d8a32808707cc71f400988d237c4157800900860b0c15386df03761b9a021cdf105961a22004c4690afe27c4144801b09de141c6f882af05be0b0c14689cb00121a04341867f089a027c0958533084a311c17783ff099e17bc2f385e50c1e2f5431b83fd09e208542488046801327c46f882af0012109436c81bb0dc1002600d809b0afe27c414484ef1be20abc00486710daa1b640df844d02560ffc197804306ca022464a868c811315fc00d84ef1be20abc16f85ab0b622f5430d86370cc62f8c1fe84910cb2011e28e81b8808704ac00d809b1be20abc16f81b30c1618443068bd10c3a174c2db857101de05441fe8217008e124c138808b0a3a0fac29740098036026c2bf84ef1be20abc0d98e3f048e38ec2668089011617bc2f385b10b3e183c5ea80ef0be6) (q (ReplayFast.packedGroup 6 0x80a072c0e503250e7668a839d09c6083a1d2ccf90c8a2eaa1cec4e3074a0e7400c43a589c6082c5388c131bd6336c14b8085074a2d9c253829d073a353c20086a28c9f0a1416b464d8492231412543ef907e0b043df429385260fba31bc65f07ed18d60f78d1489c337c435984e08103020410146218546081a201c40307d118762bd820a81c7038c197461b853e082a30cc6b303e9086607582188c2f13e471146119432384a206c40d1569183e14d82f8864f2c8c551826115fd08965a389e5064e2d0a0eac1c503aa23ec11244c583ea0d9417781990989010e021866c806f00dc208460d995e1ef21dec3bd0799182e17281130046064c072827e819b03340c945478b022df2153c2a70a8d180e44d889f0eca228c52c889c8bff10a421387c28be72a74583825b15e1165e17c828d01ba165a20dc41b0ff1179e5608ac6898b13142a5427384e619b2201c40307c9179654d8b0304ca292a2e9cb17160a0c8c58545cf8312135c11345cb80c21c3207fcc9901fd16ee40c8535107d121e241848719f62b522dcc2ef07c916de4d387ff1451151e05086968a87150c2a385448b6b34b406a45ab89320fe20c5c18b07f1033600a80cc8b430bbc600418f867a2e520bec17d031e032a2cfcc110efa1eb22cbc6c50a95164e40587b5054a201a2c8c06d063d15f602b81d28af30a6c13f45758ab207d22b8c05303b115a610d827e8a5f08940ec44bb8976150c23c432b92060cac6d58ad28663068c198452b884222a228ec5810c99085610a841b083a1d8a28cc1a30e010e2e3ab838b0ebd1436686843706bd13de21e835c89e305740d843d787ae0f545ab44df98361f7a08ec4c503e9046608e8d74819b007408c40bf86a2033a05ec0bd017e0332267cdd7044d13360848db4897f35141c2874a88c331fc1d042e785ce087424d80d4881b10345a4445d9b7a1a821adc0dd0045086622e821886770cec07a80f70df10cee38180f10e2504be33d855a81a311d412540af82fa063c068404b86b60214105403d96ea099456540258282064a00cc33b004a03ac6648d63091607bc655803d002a006400b804b009a11841fc8d4b025e34ac25f81ef007a32ac0258d4b1a56332400c812f067611840268015041e082c14f80af0999105620a83fc899b07bc14382d71aee082a25fc3550696138c27483e3095a11bc1e08c2305ae16e225ccb231546096c57b44958e7608ac3a8445d84ca1bc2012c1ef0049111624a845d088912ce5d884d2892b02f401889b9036d111605e807b192606da1ecc4ab0eb506de0188cf8821712c42224025804a01ca04fcb0b15b612540db402599560064664803d0972012c0278461002a122c6958025013e1054271820b041e145c27a8de1052e37143518d4f07b2390a04fc03d19560064664812f0366294a012ccab007a33240128a53003212ca012ccab1ac601341fc84b91956012c00c8cc9007a04bc6958ae51aae013c2308d63091601741838025021622bc04f84a309c62f1c1058c0d06b5042e0858391070a13a44158d2d0a2d12e601e8073150632ac00c8cc9007a12ce09781b289272b1c5b8825b1665123e6db8b1688c303fc2e38226882b225c457822b04720e14430440d84ca29ba1ffc26516990fd6146824c813f027c2268828870f0e1c3f542fb898a0d02010c40d00410b8e2a08414807b00f4039429d85c629040fa41b796422c745878adb163e06dc591403d9956006401e804f002e0e7c2e386b9091612b4236835101920054107820b04060b8c14e823e836f06dc003c47d09620bec1fd851b0c6a1184301858f000d0cae481831384ca096459c40af891e156a037c48b05b200f41ff834307360e04057806e85b313dc6cf4025871233241c18019025e013c026830700ba009424783d908660fd40688195035e042c414809f070e03fc41e410b870a20744168d3d0f75027e3df8823100e1e1c414883710720b64085809f062604ac19585ff0b690e263918389072620a2248cbb303d9123e21e8cc8811b009c046447393ca0c945a1439d873a0412234c3910b41114e1c989b088a302ac05083a0889f188435e8a3687ff357471b43fd87fa0e441c387271aba20a21fec83d0e520e146ae882a80ef0c6403b8d0c87d7303425f8358877f12246ff43bb852e196a02bc05700a6064a1dac0e90a4a33ba087c27f021e0f021d3c19b02d50e961cf84e306bd01b603686c2874701b4360438f80da39521c6c06d09710d960368996865f01b41df429580da0a5217cc06d1a710bbe0368e5085bf01b472b42a780da34ea148c06d1aa50a360368cc284e301b461a426f80da3282071c06d01c5099e036868a848f01b462c423f80da19aa119c06d0b2508960368c0481ab01b406a421780da2ea2104c06d173507d6036857c832701b40c9412f835604ba0a6c19b0576053414841f380da1b0c18e41ed809e07b46184191857e2f7a0c6c46f08ce12b20c3c12b0ea901b60f9890503ea01b44c8815f0322347c0d983df031a061c4b4419183ea0644036899103e6252c48280dd02be04f20f9c99b04ca24820dcc04f03d626f20dacbf301ea33820d9c00b18e90646490825b133506362288453063501260f28048830f23cc1928960827b00ec07e406d80da04f40f585790322082413c8c85172608940fa406d80da) (ReplayFast.packedGroup 6 0x1834418452b969a0f4459f450d913e1fc415f88d6882304d420845098a5622c226fc7fd08421fda073c3471131020e0738082881b229c67e865a84af2edc0634253881a094c12b866484a72ce41298ad2881b2d34593825b156d098e1e38b5481cb10340728acd04c628ea216c42d0f7d113e15f8bf08683005c6674247848e113c1a0439d873a0e4c0e54341848e0d02262c823057a20fa260c061034e17346ba42a385460e1a259c72b0e4e0a94386404989620122248c0610f05123e3908d6b0e4d072e38c81cb0e2111ce0d3819d0df111b62d5864508f10ee617783b8889f07fc23c441b88e62cfa20ac0f90d31101e2458cca8807120425981c28543005c1504387898e152a1b2c4990b210d066288478865f0f941f4843317ad0a8600a814100ad0a3e245817e84f706846fe426d884a1da2133c39b1ab909562458dfe847f013c12741e9849a2edc45e41b9943e109c20d4149910e194a09ec7651a66137a072c2611bf5038632d80c681a7379455d40c990fa22a445280d31115031e12a844e815f14341ac4071849e36f417c406f829219a2028ce2103d21e5c11587a0809f0384072404d809a0b84037804f00e638a46538e2b0192099c057813c809b154c028826d00de00ec0278073018e03240c68ca71c563414038813d009a09bc68c8491050d01be204806f037107a611c8e08837306e42a9818d1c56093419541b983d2013c03980c9018e01442a98281031a38ac204863b18020f34342832b037209ec11f824f0542358211fc279077a1d64342411d823a1e1a0f4c073009e154c0f48281073638ac197411d823a1dd20f4c553050e0b94204863b1c56100c3cc868703e904763c085ad0f15038e1058415041d014665380551c5604f40278073019200ec038805105c208fc057c15305e9014602a8e2b027a013c03980c7019200ec038804d04de04041e180511a0a38a41438d7903d2196c0aa83e106a20d0c04f40218042038a02aca5316460994551402585c20bcc1618024809f1a4c039836500e63634057828705ca04741c3805506be13046538341051e18d4203808b08da013c24788708983102464e833d0cbd11b61e1807512cd0e1e0578553050e01cc6c682e50912329c7158e0d070e12b40fa8e4509361a72205c91d0f110ff6274820b041e0b2c66d404f809e07b42f48416870f12247068dff1ab90156039805506cb38a471582e11b1a355c0d78d37194e099c2a98281065f0cbc195411d89820472197c2e107ea0924346824c85d71fcc38983970fe104b6167812c80ab02bc2a9805d050e0d940398e29194e38ac6ab8d8d03d2015420480b307fa0bac6388c9d1bb622bc71081210722169c41285eb1b750bae44b867f1a9e1b141c385fd0a12162441e4055850e0bac2e480af067201cc7148ca71c56355c6c681e905ca154c2f180551bfe102c70b83f7091207d4262832e863b20cc1c8883085d70a1c0398e29194e38ac6ab8d8d03d20d9403980b3194e02bc2a9805d063a0ff426082ea863b01cc65380af0aa60174028831d08da0baa1b2c287015e154c0398e29194e38ac3458d571b1a07a41b284090ba6357464e8e0d0cbf07b433d45d3850e102431d806f00e638ac65388970cfe1a5432f82390d8a30446d1436586ca172603785d286cb01cc2a980af194e0a1c7148e2b1aae36340f482e50bc601546ff840b1c2e0fdc24481f506ca13161af843d098a0a2402382a30b91197e478865e8d3b2e9c13f469585f6353c16f42eb912e0d043628ae5070e0aec17585eb0b4e048433fc7a50f4e0e143d9412181e204820f4c2e503d1175612489c282c306ac0b0452f8242068c60c41e983d219fc13f441785be14ba20ac1f705ad02be349835900e6355c0578415035e34ac14080a11c5238ac706826707ea0caa20ac0730d2a10246f380b30aa61a747068759082a2b8c5a98ac714562dac20b85d48d3b154c244817e8d2b174c2a986951bfd19fe01d867f0b191a6e54f8af304b62c4a34ac48906b11a4e2f1806e8d1b2e7c6de467b89e609fa33cc297049d046e2d3811a897b2a845288265163508661dd83e4808f0864023418b831607d2232c4bd193908be33c822f0472376a01cc0390cf50fae236846507d51a2e236846509591a260fa8759053d1a1e2338d9e8d0b1e7470d46798cf21f8a341c5730a4e13ea264c4c906b90f161e28b788d0310ac3bc467f8356099a1c3c7ed070e1fea136c67304d919f65918b0507a22c7a27ec2351001089e27e82268cf700cc50246799bb608ac3e8422f9bb608bc3e24553848a01ca1dec3c3077901de23780768a2316042a9445d8a22117233bccc70d7119d623286b68a1f161c28745018ce61402037c06f00310ebe08883ae8ce736a40044537858214da338c23d1c7d19ae11b89b08cc72d5c5ad83d514f1197e31a84750f3108c63a9823087d711d41f54659960e2a741328a4c8b932c845828ae90b922872118c81f0e4a08c4402463586b20d04305c43306bd12466bc860a873f04a464a439d8cb20af432f424589c60e7c6c6839d048a09fc24880ce89eb07944f94245873e0912279c20b052e080a122c1c1073a138c28b84a709ea09142798bb30c6a033c1058ca704050a5e1058297041d197e16087e08cb31ff415d88b08ca7228c16087de8c8b0bbc1fb44018596))))) (q (q (q (ReplayFast.packedGroup 6 0x1724212859081b3004c274834b024600e4265835102ce036409b819501c904de103814b07c62d1c3ad837d026e189206cc18f076e03640cac39d0bc9063e103814b01ca1d6c1be81b4826f0a0c12b412386aa004a06cc0d915f904365298b2307aa2c7a06fcb830d22074a06cca5116362c6406c83d50fe9037605584fb1729036658d8551163102f62ef88b3108101465448b6f07922dca022ca8d16f60f3c5bb4039802612341aa803f0072063c1e183dd00a203e4026828705ca0d441a584e9082238340bf84ad077e07d433b837917de18943ad82c90c420112028c013007200fc246828701fa163406c817f04fd00e626d84e900260d2c0f5803f06a207bc1aa80eb0012123426580df199600e4157820501ba043420880f902a60b240ac82830a8a129464285270a6215cc05e812307e636c418b80508247149c2bb83c3001207241b280ab07b2011205ec31b17e61d9c27380bd03460e442a3841d0ed5043607e82d7026e151201cc013091a002426d8ccb01be13a41a581eb007e0d440f7835501d606fc20880f9170227f4141854507ee072467283f50492148c27582ab04de11740ca837b06220c9c18d8bf30ece1cb4091873700720184223856b07220b74296810d0ed5072625283c30a4e15cc33b8b951c6a0f640918044837f07bc00480fd0b1a06cc2a283af094a149c66784bb052608920dacce106362fcc1988766831f346c00940d7842a1082022c9d315422c2458c8af5161a286c58a802b008a035a009c01302fb07bc026401f803e011a0adc29905ad052e14981f7039504ce0078d9082471d9c2b581be818f14841f940b383f20882028c0230156063a01ccbf30e5a1d9c0918736803f0b0c1254013803e383c2448149003e00e4702856d00260e34102839b17823584099401f8072033c028838309d200e40be84db06a60d1c2448bc1029208146b0839b026635cc1fc8d5f0166007c70681f5029606bc14082c306e235cc2db86110e9e121412d80c682970a1c2bc827f0b2e0b5a00fc489029202cc0ee84a5050a14140fa814b0022007c00d85b70e9e084c0ad8485028e050c4fc80fd148d056e2db844b0e9d052e157847905c612ec17782d707c2154c0d5816301d6180c6b58644826712646e18e1f08da0c62063c9f915d9014627480130072357c1a9839b197a00e40be838d1abe2f6c2448149018e38343ac822f00a222bc2b585b70836052c0a28b650a5e0c945ab40c79be205240ee84a50a8a35cc10389a5018e141410881f70526271c29581c90759031e6f88247051a0bbc14983e1075a01d43284013807212646f8848902fa2f046af838d06a60e6c0098cbd01762ff4156846d1b6206cc70f840d018d02b64ef8b2d064a2cc201cc0391c0a00e42e880ad040a0abc00484cb0506129414289ef03b62fcc39684e909b6004c3b3856d0ad631e43b782a506623384099835707c20dcc1774133883210fc5808710807312240a480ad040a09ac01c82e105a20b0c17982cf050a0a041b883bf1ae6383c22d813303ca077c12d89cc807302b4102826b001206d4274856d06a619f47078347071a199c24483bf0932387c0ad8545051a12ec34d85f301820b5c03d8d590072147a0dac0ad040a09ac1c180090c4a129427484db002606d46b984e704ca1d3a0dac3831c3e139c07581b50ada16e2135c127074105260f5817e815b05242e881eb09d20a0c1428e0513de002426580ad0ece2fcc396856b04a6042463c856d176e0e342a2828d09d6142c3b982a519721c5c1358ce0815b12940048c7f0cea02b45fe8db10a8a2314156800b176e040406341c9890a070c2de85c10b8a17ec0e48ceb16790f061f084b307810eb65a08b45064a27a20a4c3a1068e05241df8e0d0cbe0e040bd82f50c4a383a0a4c285074207ac63f84db09d20d4c1c1848900120a0c252854507ce383c10383a106da05241f083ad05de333c00a8630829300242378167029111be03a85d308de080c0bb824687cf139c07583e703690c6e3a0876e83b7049c0ed40ad9bbe02b4058831a89cf18943b382830ad62fcc273872c83b7076c6b884631b15116e09d840b0b26116c27e8235021205d442045ff93da096c4ed41e1954e2b740f089d68a03078c0ef89be86e70dcc28244b39bde0fa21e5c9fb079627da22dc4b30df50ece2ff854a860b14041d98221860a0882210c4210ebd06760ce845a88431dc4210876889fb13f440841cb8e8a072a237c16517ee0202087c46f17ae043a32fc3a1068e1a4220ac0fb0829194e15887b68c8b2ac46bd413d9ad604f2306c889056a1f7a0edc1271ae2140471c822083af076c14181d68293385c0a48afe837f1d9c5f981bf0e6d08a62c882290c1a227c46a823d0ebd18366c3860c845322d43ae889d04522342306c79b0eca19bc3d440dd844614041108573060a03745134509943e06e428487150ce21fea2e8c3bf13dd0a4e2e887dd0525074e25081d31c46014c1c044258856109447188a9118208a43b445e387260e4439443e784ae0f9a055c0ab0d75056e1c68e1f03e905560ad81550325174e00689288a5714ac5a545c98fe61f7c38982290fcd16ae089827e8b23228c46c88bb04521d8a1b8c249071e092c02783711b79154e13189a2878b38f445182b11129098e1e283d104c50f161e28b5a8a97) (ReplayFast.packedGroup 6 0x5562b6815487b315b423643b98ada0ee21ebc56d0b410a862b682a080e315b403843d58ada105a1e9c56d0c310f3e2b6857483e715b40f9406d8ada01b21d1c56d07450e3e2b6838e852b15b414a42f98ada0be2177c56d05dd0a462b68290851b15b414642718ada09c2119c56d046503562b680d4841315b410441f58ada07d20c9c56d03250f2611e839718810ec61228105076212ac02683c9176612ac1e7880300c627ca1e7c3c909560f3c3c1806113e50f3e116806313a50f2612284ab0e420134380806513e50ec625f83931a89037606e8cad143e234c21588ce842f0f4c10b4353856a00621a6c19f18890cde2f18727072a20f2059c00d003a02ca0c8c42b03210b3603082cc866b0aec2fe8d6b00ba0e0c067433389f23782191c55b0a7a14e41e040198032083a10bc3d1151d006600c821706a629ba10bc21714d20f2400c8a03042e29a4525834d14da0c8c5358d6307b2102210bc35500330f3c1ea856d14960f3c5018019136612346f88383019e0ec41b0834b14da0cdc03d808d0b2a2e4419a8333095e198423c8521042e382c0ee83d68033280c525835106961a4c00c8a6f14da0f660ee836107af111451b43d586a229ba1e7c01307aa0f3c53743d594d20ca419189b30956102453543cf8a2a004a1e4c32913650ede01f858c852700fc1af4207833e16a464b41ff85260abc10381f703fe12721dac1c701ee1dd21d9c1ef0d250eb6066820e87530bfc1e18d1e873b357c35f438d8172211a1c5c2450f110df61af835d073234321b8c04507aa0f245bc402b8cc60f5c1e98b7a805300ac51d8029137d061602689ae8043061401042e388fe2eaa155c1a105c5076e21383708397072c0ed411b85aa046a072c57701c905de26e82aa819308e40644025859e0092010c17700410dee24c8e34825b10e40964373821a083a034c1a1057601a45f5416583560dcc16a816486e71a9c6af437183461ab21b2c2c30c390d6e01f83dd02050d5e0288286821b05f40c780ce805b02940164035881e0432015c02b006a26d21a3c20f0802082a19bc4ff185d09b6215826c86631a0c1c0432789fa1c72192cbc104fd070610f820a81b7036c0e043199b9e1f6218bc0f11b41079e03281a10b0e079c171430583d60a3a12bc649090212c403d83050b7a095c5c88ca480af015c7274311848a00243594305806224bc6ad42f1878630042a942eb8d4e0132173c46708c62f9216dcbb70826323a11fc26f047d097612e8bcc82eb16040ba817105b50b9635982de85c708e417842e1809a275216ece4b183d0b1e03a8a52858b0134067421387222712100c1af05ea00ec142828104260b141708bb5001a082c1008300858b0914156c03f00250a9e009807c8403130c10086888517082c10781fd05ad06d60da854a8493126432e41958a0607d2028c0cf00a209140ca4051841e014460182c904910146028840f00ea033c6af839b03d6129410582ad0d123694124413d9782357c0d582a719e501f6167820e80a301f41428245019e06545b3839b0706357c15781eb094a12a414182ad04920b542da808b08320d3c21e824506562edc32683cd1af60a2c09e8050855b082c122829703fa07dc37785050d1109261058bc10c9e06ac67985dd0af609240fa42ab891a004a152c3e3069e0f9211fc23f04fd0a8e14682a303e90a6627b808b05f6156a145cd6b0b0e22043d584cd0fe10596220816484d715cc2ae425d8a02272212bc48118521922124c0a10c3502fe05f801282a3054459d8ad504b22a42123c487157908be21482d28453333c4f74227999e383a111c9f5137e096c4ee42218026082a10acb3716f6096c567421385c2357c5da857c81a30a5c06884f2840b107c45541cb87da072a0edc3ed03b6067c3a841db87da072c3cf41d3839a31fa0e5c1a70a31072652a8af904ba2c920e0c15301f906fe5d78571044506e64fd89df04b627020c5ca2f1446096c50740c7818e062a0dac3b3085a20fa0cac3510025063e1a880cc829713e470c413793ea28b405c8b1a819b138c00940818406020403f80cc8247279c05c8a24823704d4145402d8ce6089a013c58508ed001e1628c56800b0b1c67840038ce619d2000c02b004e00b4503805d133e282c2038a1507ba283428d83c300060d0c50483df14220fec1d4858f000200141a88a13000e117c3028336821b07041ad40fb8012091437440f98012091435840ef837a0b9a003c3c7000d03962b9860e81bb33fc0dc84de81b334a41c5839701dd008e07d80f90045035e0d18472809f013c124407d80fa097c6d68a3c8193161c1788e470bd605c408d407d94e60ffc55b40518192227a01cc03901b2004c274834b02460d4402880e5097a1d6c0238009091a01f418683e30a4a03a406e407d802600e406c84e900a2048c072810d040a0d2c1a884bd0eb6011c2468b8d001e01f416b8a6104920dec14183be80fb1d6c1b082890592308c03e82eb01ae32b41c988ce81cb0abc26581b50c4a0a0c1958bb707c50146009803901b213a409184cb040a0d2c09383a10eb60144186848d01ca0f8c1da830481cb00e44e1407d95d601f45884051897a0abc0da81271a62039416489c30cb61044114805107aa0f1c54040e5855e0b5c61181271a6203940dc8509143e1fec27687ea81cb)) (q (ReplayFast.packedGroup 6 0xa7c0fa4261850a01345e5425d8252321a0e7c75b162d07261d0833d0701071e1ef8cca8207050c081407780ee30320dfc049095905ee0a98159032505de6088075003105565f78290823b07d414d82f881ff0de45ca837b075e02aa06ec2d906f102a62ad853d06f9012606e83c309c62ecc1c184a7094612ac27c82450012141c1e981f5053a15040548281009a32d40df838f098e05540d98e4f18fe343425c8177023a01240dc8c6300c20854130870c8153091400484f9053a0f4c271898509f207d406e8245001203fc0e7841502aa131c5d7818302f602a434b4155848a002427c80dd09c62ecc35782ef054903fe255828681bb13e4122800903ea128c25580ff037e131c35782ef053a0f4c25385410546055465a844301ba01d402281c704ba00940e4425d902a20d43de82b91019076615081d882ab12ac14380ff8946129c122800909f207d42a0829d07a6173c271827503f20a8c07f821b065601d4203815506f907ce15f826883c714a454740e78b120cd206fc3cf06b9029e27a8ac6804b07cc053817703ba0a040ff81e318fe119409380b10b9e393c06f8b83010a039c00b8339004907fe2718b9c83e705dc28181e383ba01341408b931431029e0bb81dd009a029c0d78d6682ef07cc2538245001205dc25181dd0502078c30b8b931c9e135c2b881f51ca6005c2a08025804a083a0f1c1dd009a18420efc1e31356077c4d641f383ba0a0402681f3176a2e4c30841f383ba01341d0875b04ba35c418289ee82ef138c0c781dd009a07740bb82c50eb6052412e40c38186125439341c5891a2e12052c24502fa0144345818d092e382c5e08295073614145da8357014a07142f4827e838b09e40e288eb0cf10716108832f077a0712052c17d092e0914028868b073614145da8357014a33cc6cf8e0b17820a542b9805d0366139469281ff0bd209fc0f9841a80bb01d40d5805c852b09140be80510b8d03fe62982a301fd0a261f082ef078109ee255804c809317dc17f8b5116b201244f5426d841e08b610582c902be24fa0f9c29705ad06060c08179031208b40f94217842e0bfa130c26d0eda107c3b842438362064a116c3991cbd07962418e1c83c707940f18a30836f312c312417382e61ee415a881282e70aec3294131803a090c10140b5801a04c2019c033016905b65a38ac704c22dc2046c279008d00ae331802b042e2a3203dc4991b6202ea019c8f7065a266403d847d045a023401982f706120a542fc8623080a05b44b68345131105b6116808d133201ec23e829502da0d144b8416d806611f418485f90c4610142fa86151246098412d8957129a196c1dd828919ea24e2046c16d011a0d0c4b8408d82da2564116807b1332244c0b9895b07e202320b9c34512c61014311864104c2195412d8953126a0eec4a0416d845a266403d847d0ade11340b681730ace12c467b86091722166c2e1863d04f6244c0db864908e2134213dc34f089a33dc3028623080a163c17e89891246113467b86090b3600c41328cd7120e050c1ad422d80f62664226822d04f6263c4b1834305c625d213dc07b133209ec1a782eb068a2562175c44d05c711f423d427b8ade11340b681730ace00cc1a2897119ee392413d860908e2170c2d7891e845b266403d83d10a9e11f4226895f06862e3c4b8407b80f6264a046c34512c501ee4cc822d019a0d4425b834b096a0b8c2a6807b085e2e8404642e3891a1124223830f06aa0f0c21784d50c0a163c31182fd086210ec0a383dd0abd0a5621786011ab108b60c785568187030c411822d10b109ee67b860705c508c6342874d04220712039c0730036079c14280730036079c65a87c9046221ac16080750f2203c400c82c310961cd4402804d00be23a405a828102122112118c01b00e6079c39a82d1050a1384402823b10d1079e11884ab19c101ce00d873510ce0e4c433801b0e6a1e44030819f187621a4255807313a9067e030819f0c5618b42d3859d18f9032e009820e8037091400d82e905d607143c888690d0a032c13d41c5852a0294175804d19e60c7400d8245178a357c1cd8bf90c22071417a81e70f5a1e8c11c8a6683cf071417a81e711721f6c6b442f591aa1eac0f3c23903cd0aae3d580f10fe10a5605282eb009a33cc18e801b048a0bd41e3823905561ebc3bc82950722113a155c58902ca0aaa1e3c2e912010bd617a82e9048a23543d5850d047230842f6864b0472079c28781c518fe22da18ec2eb0036201441880a5009a33cc1e38245063a35aa1e3c2bb0f790bd60d481a10f550bae00d82e902fa0a0c1ab42958d021eba065c5ef0c5e032a0b2c5ef0c5e11a2065c46910cd006e00d8285009a059400d824510d206bc14082f501962f0442280a70146217c5fe84ed07f2219469782c310d61764425416580360294142804d02d1017614a803b0195006e00d8853014a1d9444f83c707060fb43ef8cf30356017402682eb02ca064c45181070b150fb63b28245114216146ba862b0b4e35bc43d83ed0506207a1f6c06502410e7e15a839e878f091445080a517ea01d4699889f07222a0a1b8c0b90cad01161b88045151e0f1c54543578ada0d5a1f3c56d1b3108fe2b6823e80af15b402b40518ada01420cac56d032904f62b6813c854715b4151404f8ada013a040c56d0101) (ReplayFast.packedGroup 6 0xe5c16640fb85d21d9465a80df0ebe1c4c2c2810b0ec610ac03a833b01f6006416181a30e91042e085853f196a01d419d8285173e1c94039803905021d0c0ea8a42821732d43a4871300ea0cec15a82d1003103ee160871281f300e407d40df81f2037c00280b50ec200e43d6859f00ea03ee02f818481bf037c14288a081bf03ec46c87ad01f21fcc14180750b3e220c15d80df00320b2c44940fb81f21fcc6c785eb0b4e1eb405a876100c20a0c4418109074d03e63d680b5196a22843b08c0311b2160c65185ef0c5e32cc46a40e7834e0e4c6ba8171023102d60c787ad114202d446880e711b223542c48c030fe6107c60740e7816a234445087ad057a328c2f785b100d61fcc63888b91ad2235205ac0b50fe622843d680e711a902d645087ad01f606ac36281350872046c65e82c901d623641e280b5194617ac2d388d50aaa03e46b588cb11720e0c08840f99ad21eb206fc12903360aec084824104ee0bb42b1856506fe070201cc025046100de01c84ab021a00da05fc17d00a100e627180bf006f00dc01c40bf848a013405f40dd87d200ac00d40cd8142377203fc07f00ca018c381407f8e4a01843c2407980fe02141c04037819a138c142818f06960d442468037004a054c1df80dc806f063c004828509c60d4465a84e906aa0d2c19b8079061a037c54181c5036600dc705816d0586055206fccb5009a35044f980df0df501e665a807503a206d45424077893201da036c06d06ee0c82003cb75145a2b340858b6c800b00143c48007106601e44088109197220f203cc83d0f120014003883303b618cc2f88ca305022092002c841000e300c3c488330f82001441285b31079001642082d11082300c3e080070f1205dc15a881b09d20012003c14f108220f403c882501f21f0421f812d035a0b3c0038b8113fa20ec140881b0396107440882b7165103e603c8825029e210441e80f90e52050c2158163189a18a43168bd10b3a060c2d6881b05862e7c40487890272026c35580191076302421981230699060e0a782c1108101e641e814f1082160407c8729034e0af403c861e82c703e419b414f907a04f441280f902c60abc16a82cb0f82206c09484e9066e10d441d841f029e2f4c1034163887a38ca09ec4e905a238ba07cc0f9031e209207cc13d01f220ca051c1ab03060284051802302c504f641e838b0b6630cc3e08c03108103e61c5883d0b1203e40268335027a1f020a7c7c1033604e40a742078336107c67442038006319a100c24500120a720fdc1fb07260e543d941fb8e120e4438341d382f606ca0d1c1a308ae2f4c1cf417182e217320e8c3170769073e0218056839b0f2c4f541cb84de013a0e0c2b504b901ae160806a8043060c01041af887a0c620bac39302e903260d080c882230f9c08881ab07462d720cec1af0bc1065615e8c4083130e54030830302e2081a06fc0f10b9500d60d9800b00690176242848116e900ee1198346801700fc06680df0092082c0fb805d041e000c005803b01c6193c14082011c9e31fc0a9c3a1039d00ee06f8049041e00ec01f815302be05642ee829306ba06241d0836b0b9e064a06fc00b041e082c006829f023e0c040fa80df001e0654001803b007e004403a818907b6149c2a28287174a089a0c4c03f05260d7428980a506d20e8206fc20f007e08b202ec20f0416380c165800d031207ec02e8c03007e003c00680df0b9e07d41e7853d05f6050460e80b104ce090a06fc5030116353a02ec03f001a083c0c4804901be140c0e084f706b201741d0418984160d1c08fc4c3098e07d2057c71f102608f440d407d86be09241ae404384fa086c0c94013831215a2001c07d002600fc001804904d9000e08f80af01c6083c105800d053e004c02180030a260b7a08fc20b041e004c0018011001a0b2c19982e48027000c141811f033a31fc0e980af007e004c0718221000600ec007818d0cf20c9413a419d83a602bc01f8013023e038c06580430006004400781cd0bd20f3c1ae868f033a119c31d82f1064608c20cec1d101a9047e01f8013015e000c01d800f001a002c0ca811f1862000c006803b015e00fc009800f032a07ac08fc325023d065633c847509e5047e1418624815f0a040014043807e033401d8003007e0034005820f06be057c140820b041e02bc14b81f7008608a40f5866c8087010c11440af87d60d7c16b8203015e15640ca407d807e0332001c26900fa00ec01f800d01d60a140e584ab03d6004c065822103a601d4001829f0e5a2fcc3b380d103ea0424261811f0372034c0c583470b4e0e34194856b0c560672001c00318fe09e2134c26900fb00fc0668287041e0b0c105800d00fa0a7c6f081f480fb002c7278287041601f4100803f001a07ec63f8075009209e61d0863483a700ec01f82a703a60a8413c41d3807e0a9c1528295002200340058023007e032c0098d1f04da0d7c0e983a0854b00ec01f82a0852b00ec01f829505431774009826c852b0044006800b004608c4601803f017a14a406580131a3e0d741af829506ce0e8214ac03b007e1d3a13cc287007e09e414a815f055a0d7a14ac03f019509e601f82ad04da07ac2304275874202ba134c03b00a109861c9819f196506be3178cb6831f2f6c142804d035e09840b48bc1176a02840c783650416))) (q (q (ReplayFast.packedGroup 6 0x25428982010946001c66d82ef00720fdc0c080c68073025428980d10402138c0fa820f023e020401c84a70946058415182af04f60e0c0618d6b0159020614082f3010102b605681b881a3138c10580950a26138c02481f5041e128c13d829f002a075c50c409589c600045d98105012a00941d8822b046e03441c280ee812b138c08281790001020e1e6865b0655002600480948023004404140238012008a056c011015900ce0088032837b00440fd41538022054a057c011015d06de00881c8836b00440db40c38022030a0d9c01103cd06c60088460835b004419340bd802202f20d5c0090661068e0048542833700242d5419380121a0a097c009025d04ce0088132831f004418d41878022102a09dc011027502ae00480aa830b004419b40d78022035a0c1c011091d05e6008838881b3004406c4177801218da0b9c01109e105c60088c7682db004419d41698022237a0b1c0090a890586004854082b7002435a4155802218920a7c011187905360088bf2828f00443b3414580222ab20a0c0110eb5035600480d482270024089413980220e8209bc011036104d6008870282630044384412d80221cba091c0110e35046e008870c82330044390411580221d1a088c0110e3d043600886fe8217004439c40ff80221c3a07dc0110e7d03e6008873081df004439d40d180221cca067c0110e1503360088726817f004437d40b780221bf205ac0110e0d0296008872a8147004437c40a180221cf2047c0110e0101de008870480130044004403d886a0ebc0a040318b0a08ec11e87b905061f5463c8776800f0914004811f0d5d00062718507000e28ac13d803d15962b244df8acd0002134c32185990bf607940188371162d00f613d8a2b09c601dc02e80a71ab617042cc803d0062051c0478265026d00f603b80dd000e34c2018c4e309562d4c34980dd0052029c0038507150a28ec5438403151d001e01e800709c6141c5158077006201745a980a701ba070c54385bf0c7e2eac1a48a7e807b09ec0038a3b01ba0c1c6c0400784f6138c01e84e30a0e01dc5a980a70692001c132847d16fe28ac28389bf158603bc1d24077860e129c13d84e3020a082c1ac807713dd025609a80b7067e05e41b14017802e0ebc18f408380120e0c18680ff0eb5014612681e906810116068820b03fa339a008c17d0022033a00ec19302f6056c13f4011814a0114008817d0872007412281f5010605840aa8bed00a212b2041c045002200dc0af820e80df1e3407887c48023004401b817d008a33cc2ee80cc80d300ac118404582fa00740c7803706e6082c07180a1053e02940fa4011806e0044264820a803b0e6c601804500de0abc60180bf00d2063c03a8dbf1a66020c40f801d0ec9020e601806f00ea004401580a5079d01be01b8561086e10641358e2f180602fc034818f07060914016806f17be05cc18a8aee80df05f40c7835700ea004469980190c1a0f344538273077101a601b817d031e0144601824501160114034877b0f3e1ecc3c387ab00de1ec2034c18f180600dc0be802d00a2011400d80750116091400e806880df08e40a64069800a208c41887bf1072205c2c3842300d100760be803700a2091403289af003a01bc0ef4045806e00441cd843d0532103c1f4402d859633c200dc083055500460be8245005a0044052848b00a21a2c00d8bc107b1006e0c7817d00a20254572802d19a2003c20380a5069e0e0c12283d7008a006c05a823109de239c6a4889e802300442358b8c805b0c2c0c7835102fa09141828051031a1a2c01640958916091404a818d051e0d3c0be8bc1073a06ac0c78ccb014608fc1ab402d86ae2f04105802d04fe03d60988678814302840b4828a81cf018407340dd96a6029c06e40ef81722c5a06ec03f006e0ecc58b8ac700ba124c2c681431a7e278451540a796a62c5c0ee8693014d02b6248872080ff0af43c5407181ea078a037cb67093617a4037401d8416047c10782cb1c0601fc312834702fa0d5c0678bc107360074038827e80df01bc06a4033879a0f9401940a9806e083a02cc36d12ed008e0bd80590045020e07a8dd080ff00ec24d84ad00df01fc244806e80ff01fc244820a80ff0844041848b091208741e780a9010607ac17382d109161224601804d015a037403f40ad80ea002c07e83af064501fe0f5802b07d208c403f808880a7014c0e940838912083a037c08303da06f424d805b00de300c0f584a118620b9c6b980ad0366096453e408380760522037c48b069e04ba02dc03b060a016a02fc4a901dd016e0f5804d180627bc6248b830942045402d849f0c4e0f5429f820f05a22f1408b81b10326020c1fb403b807200dc5d985171aca00ec1fe8358807733440068bb3007500e6289824500120f4a019ccb500ea03ec174876500661fc4078828501f220c2019c0fb05d21d9465a80df0b0a00cc14287bd00720982019c03300e603ec30980de806700cc07d8cb500ea0ba43b28285173e017c0e883531029017e02680df0072017c07c89d1028a01ba019c0fb196a0b0c06f858500ea0ba43b2803318f20a043eb40338502037c1748765021600cc168889480670abc06f83970b0a0ba43b2812901e20b4c0c3841900660b44442403385d21d9407882af02120904019828501f2292416d882e8217) (ReplayFast.packedGroup 6 0x4bc5c2807b18fe00bc0c980ab06c2023407581f5041e082c0d1817b0046336c083804b002200a400389a88053015c050851d00b5001e5908007018200a434d402f89162e1403d808d18fe00dc017404f9bae0dd41b78358808b018c032800c805f0a0c022402988fa153c5c740198032004c1704027806e182c219809e8033006403180288033208c00c80270286001402788270afe1e0c00986a50d52046407384c1018a00bc04c809701da024200cc00502320064409804f104e1ee44478822809f006c08c40198032013c0458826809f00142bf8823023200141ca80190f06004c07384c10136200c0788d510f71006600c8820804f04641ca80048033208c00281191876184c314880317a207dc01b80190f720b2410640198f0601ac35580af104d003605a80b10146006404782bb00ea00345ef4019804e02d400c8077026a278c0678533009e15fc05880a30256035c29b4075803201dc05880a3083e02d2013c0b500ea006403b80b1009e16145cf80b70146003422c862d0c96009c14280be80eb02d408680b1014604f4067800d0b59006600680b50162028c04580cf017601d42d6810d027e0b0c63685490552006409a80370866371405382da80eb02c4051808f00b607ca00cc3c30116033c05880a302da01d416085ad00320b0c08640bb8176033c045c037011502ee05a800d0162028c05d8191011d02ee05880a3173e16b408640b1816a32d4047800d1806033c15e8d6a815f0abc62a40ad81ee08ba053c0f50415028633b8082813f0d7419c8014803b068416e400180020072008c001002100160008004812b000406c408d80020952041c001031d0206000817e80e300040c2406d80020632034c00108a1017e000856a80bb00042e3405b8002053202bc001028d014e00084ac809f000409840498002216a021c0010f2d00f600080a0807700044274031800221d2015c0010fa100960008878800f000455383b3060a0d3c1a181e1000e288200ac0010271003600081bc800f2c4c12b8b24800312ac0ff827b000e144c00081790c2202a425580130c2e009426b80530119001e01884ab094e128c51c81bf000e0d3c1a1802b0026138c105820103ea314c006801519a2075c1e1809e806300ac13d84ab0026383a003c2ef09c6001c105402b894e128c0ff84e301aa07d4100816100560bbc1c3820a805702ec2518db080530464032808e804b12ac0a5401b9806009403a803700363154157808b005200ec018802b079900c63bc87ab0f521d9406f841f187100ae01d81bd02fa300c09b8c550056259c1e78139034a0db40a68e0e8053009400d803b037a33440078c0300ea00dc62a8ded06560d3c072855a804b00dc6018435087a00ec2ad8d2d0a7214ec0b1828700520c34185830504aa035431d810f004a0f8c207819a8053300c0d7800b0fb1006e01d8043006201846018037009204e400d843d1a5a315401b8c03059610f409b808b03ea14e429d8163050e00a4207804f0512362408b803d197d013e1478c7f068d00a621e87d907c60a3c12a830d0cb600a40cd401b80360b1a024c153006e300c0be80491a5a10f400d8075136d012601b8c55079e07d429d805b18fe012c1a34043802612ac018814718aa0b2c02180611806013c0a0813901e2012402b803502e2088a02bc9b502661752027c01318fe017c09340438062010a024c2830025010e60187e1007608f43fd403198aa0abc1c980431ad600c2021c0370726300c0a78c55055e310402480f301e2039c2c2819f0076115402180de809301841708c55055e0e4c6208c03009212ac3f140498726067c61d40319806004c02484ab00621f8a024cc55055e00dc1c980611806053c078812118b616942d3858517a218ac35584550832156c04583111155010e21a82048083065c0b5403980c205d2019c20b009e0112014c451036d00961f083b707c5008621f83e2803b050409c80dd060e27ba009c039002605540128187050206b4084801d01e20014109813a803b00e40098155004a001465a87b5046a046a009c039006e0084009820b03f2300c0148003041e0a1c02e80db02b2044c0ad8043003900a601c8029004200cc01b8013041601a460180bd00ae01240ae8157039e004c01c80370052008460180bd00d2015c024804d006e082c0fc8041050e017410c819a80d3004c010803700720b240da405790fe0adc15e80af04760452009c021002600dc071401380ae004c014803900420b2c3ec80830461015e014803901950126634823107ca06d4070403387d201a2009c021026e00840018037050e16341048013041500860148039196a02a41798021092e140c02480330006103c06d820902ee01b40404049996a01241408b9f04a2008428180250072015c69389c280af008428180948093000c6e6402181520bcc1408b9f196a00a401c81f50b9e01c40538c7f01621a4424d804900ae076401981990041029e1408071010300a4026809513dd01c65c1849918fe133a02ec28702d2300c05e8037046201c40018203041604040098271041d00a601c848b029200e41088037060e02041d980ad193a05042f380a701ba00a402e81c30b7a2d846c98ae2815b0c140d84095807204e2040c03904a9013e027821f071d012614081d31c9d00e602484e30416)) (q (ReplayFast.packedGroup 5 0xe5c2c280a9055e1e34008885d000e0b243e2806f08560b4c0b78c428023002400f801b01f1003e004801f10b10026007802503520e4401080091cb218cc2f882bd194630e40064009804a00842138073083a10640088c03000e0b2400480270215002601082bd004a10740088c03000e003c2c3800903761e4c033878e8043004401282e9180603ec04184528023009401b8021005a00a4008841d083e1f4a008c025006e008401680290056003c01787d30f9a109c0398c250756004404e87ca805f009401b8021005a00a4015800f1cb610a44398073184a0eac008809d10dd00ae07d842b01fd00a60128037004200b400783910352396431985f1005203ec651800c805300940078037004200b46ec8c388043003c0128391006e161c1748021000e315400d82af01fe04a40568073086a042c20f8bde804f104c0b383dd004d009600780ef004a1e5411e8188804b0ba443b801b01dd004600787c71cb6218a007c2e9007a003c00d8024801f00c40218583001200f2003c01f0042001c42e82b1003e001c42e808317f617bc31784690049001e0108007001e00a401e400f803e0084007802b111e1f12007c02101fe0e442d64007803e001c07c800d007a05946514007803e017c003801f0092010c004cdb91965001e010800700e6109c00482b3187100260038073084e2f743148647004214d400f8df70a21001e1cb81a7004230ec31585d70056007c010800f000e0a0c00888430012374c42a402b872e0acc11e8c40805300ac1c985ac804300a401088508053003c0038285003604b2010c03b025a213400f8849057a0f2200fc00f050a001a008c8431092215c0ce8638801f07740078045000d003e054800f009a0b3c0098055006a0222007c011001e03ba008c01f001e004c0088c0310ee00640c48794803f00440038019001e0e543e7879501e20322008c031001f0064003800f007a0e4c335400f800e07c400c4007900e001c4f1880b0246004c01c877e800f048c00283970026006400d819510150006000832b001e00dc00380010916083c1058297023e0eec00883e300da2e341418dd4801f00dc0038001001e0a0c107832b052e05cc019400f869e00041d9808d00ba0cac2f3825f044a0f3c000848b00a60174148811d0536003c07482d700422e32008c24f0496196c0078b8d07c610f421f80e3014d001e0008285050202a4009806d003d0006245800103d60202000c0370916001c10581c7170a02a41d9800118fe0044025808500d201e404381ab00ba0a0c6424011806e082c08f84f3053e064c0fa40078932101c00b803f01fa32d424581c7006e) (q (ReplayFast.packedGroup 4 0x5c07e800d000e008a001c283000207bc0018009065601445db805905190036108826c800f02cc003400380063602004cd730007000c009800c800b011400240038012094c00781dd00020034001800902fa00442ff82ff078633340e6401183ba00040078011075200240694011801e077401b8001001a000c12380091bca062c10a82ff0172098c1e1810313c1003e000800f006e0774004817d062613640a88125151e085c194825b14c6297c5008093068a2972007c009008d003625c8009800202a40068035001a002c633803702be0024105400d801a00dc02a801303ba082c1dd83cd05fd003632c8013050a196400981eb006e082c1dd83e5079a06cc63f8095002a2d4a004c3bb07c10016009800d000a002441f858500350026004801900c20044026800f001a00142bf801b0f7e0a041f7880f13ca042416180410b7620642d185db0381006e00c82610011006600780710022003405280cd023616b408882c30151004665a800f8026003400784c5003201c44d8400f80e2001400c80090b0e060c030801c801b00244f18019000a0514009800d02ca37f2006c01b019900260048005001a1e1c1cb89e30f16003c3ba8c4d0b5a1e045cf8be9000d003e65a800980321e1c0068005003601fc1e44007801e002400f80f90092) (ReplayFast.packedGroup 1 0x2004c00282e08003000c00081eb03de129400483ad000200dc02780071a3e337c03e40078016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18075 : (runProg 6 (evenMask 217) (s18075,get4 s18075 0) p18075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h76 h82 h86 h88 h90 h92 h100 h102 h112 h116 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u116 (R u92 Z3106 92) 116) 124)
  have u128 := (R u124 (R u116 (R u92 Z3115 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3117 92) 116) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18075 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5209,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1059 86),(R Z6888 u70 70),(R u86 Z1059 86),(R u86 Z1059 86)⟩,Z2326,Z3661⟩,⟨⟨(R u65 Z237 65),(R Z5634 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z7152,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,(R u49 Z2548 49),Z4018⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6150 u44 44) u108 108),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7518 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2850 127),(R Z4740 u76 76)⟩,⟨⟨(R u79 Z747 79),Z6639,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2029,(R u63 Z3267 63),(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z6958 u70 70) u88 88) u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2354,Z3745⟩,⟨⟨(R u79 Z328 79),Z5735,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,(R (R Z7208 u82 82) u88 88),Z1490,Z1490⟩,(R u113 Z2636 113),Z4194⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1817,(R (R (R Z7559 u44 44) u88 88) u108 108),Z1817,Z1817⟩,(R u113 Z2955 113),Z4773⟩,⟨⟨(R u15 Z764 15),(R (R Z6714 u70 70) u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R Z2081 u100 100) u112 112),Z3399,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5311,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1236 26),(R (R Z7052 u82 82) u122 122),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u102 Z2394 102),Z3814⟩,⟨⟨Z377,(R Z5828 u112 112),Z377,Z377⟩,⟨(R u26 Z1519 26),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2738 113),(R Z4354 u112 112)⟩,⟨⟨Z669,Z6411,Z669,Z669⟩,⟨Z1923,(R Z7696 u122 122),Z1923,Z1923⟩,(R u127 Z3162 127),Z4827⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2135,Z3495,Z5070⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5485,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 Z1306 26),(R (R Z7102 u44 44) u108 108),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u49 Z2524 49),Z3875⟩,⟨⟨(R u65 Z446 65),(R Z5859 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7344,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u86 Z2794 86),Z4630⟩,⟨⟨(R Z718 u70 70),(R (R Z6552 u44 44) u108 108),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1977,(R (R Z7777 u44 44) u108 108),Z1977,Z1977⟩,(R (R Z3229 u122 122) u128 128),Z4886⟩,⟨⟨Z973,(R Z6817 u122 122),Z973,Z973⟩,(R (R Z2183 u108 108) u122 122),Z3595,(R Z5144 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5219,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z6909 u70 70) u82 82),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,Z2338,Z3670⟩,⟨⟨Z249,Z5656,Z249,Z249⟩,⟨Z1447,(R Z7157 u122 122),Z1447,Z1447⟩,(R u116 (R u113 Z2568 113) 116),Z4046⟩,⟨⟨(R u15 Z518 15),(R Z6168 u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1737 u38 38),(R Z7532 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2879,(R Z4748 u76 76)⟩,⟨⟨(R u79 Z751 79),Z6659,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u36 Z2037 36),(R u63 Z3274 63),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5288 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R (R (R Z7004 u44 44) u70 70) u108 108),Z1181,Z1181⟩,Z2361,Z3759⟩,⟨⟨(R u79 Z340 79),(R Z5743 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1496,(R Z7216 u82 82),Z1496,Z1496⟩,(R u124 (R u116 Z2688 116) 124),Z4211⟩,⟨⟨(R u15 Z621 15),Z6242,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1831 36),Z7584,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u26 Z2984 26),Z4781⟩,⟨⟨(R u15 Z768 15),(R (R Z6730 u70 70) u122 122),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2108,Z3437,(R Z5037 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5443,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1282 u90 90),(R Z7082 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u63 (R u15 Z2417 15) 63),Z3826⟩,⟨⟨Z397,(R Z5839 u112 112),Z397,Z397⟩,⟨(R u86 Z1534 86),(R Z7274 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2745 113),Z4438⟩,⟨⟨Z690,(R (R Z6430 u44 44) u108 108),Z690,Z690⟩,⟨(R u102 Z1955 102),(R Z7717 u122 122),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3166 127),Z4842⟩,⟨⟨Z940,Z6772,Z940,Z940⟩,Z2143,Z3517,Z5095⟩⟩,⟨⟨⟨Z179,Z5491,Z179,Z179⟩,⟨(R (R u26 Z1311 26) u28 28),Z7118,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,(R u113 Z2528 113),Z3881⟩,⟨⟨(R u65 Z452 65),Z5959,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1606,Z1606⟩,(R u102 (R u86 Z2799 86) 102),Z4662⟩,⟨⟨(R Z723 u70 70),(R (R Z6584 u44 44) u108 108),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z2006,(R (R (R Z7790 u44 44) u108 108) u122 122),Z2006,Z2006⟩,(R u63 Z3237 63),(R Z4894 u112 112)⟩,⟨⟨(R u92 Z1004 92),(R Z6838 u122 122),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R (R Z2188 u108 108) u122 122),Z3615,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z6913 u70 70) u82 82),Z1129,Z1129⟩,Z2343,Z3688⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5689 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1468,(R Z7172 u122 122),Z1468,Z1468⟩,(R u49 Z2608 49),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z6184 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,(R Z7542 u88 88),Z1765,Z1765⟩,(R u116 Z2886 116),Z4757⟩,⟨⟨(R u79 Z755 79),(R (R Z6676 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u36 Z2047 36),Z3325,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5294 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R Z7037 u82 82),Z1190,Z1190⟩,(R Z2370 u38 38),Z3763⟩,⟨⟨(R u79 Z346 79),(R Z5749 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1501 26),(R Z7225 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u49 Z2706 49),Z4242⟩,⟨⟨(R u79 Z646 79),(R Z6292 u122 122),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),(R (R Z7600 u44 44) u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3124,Z4802⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6735,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,Z2115,Z3456,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5453,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z7088 u88 88),Z1287,Z1287⟩,(R u127 (R u79 Z2446 79) 127),Z3832⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5844,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u86 Z1541 86),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R (R Z2776 u22 22) u38 38),(R Z4498 u112 112)⟩,⟨⟨Z695,(R Z6448 u122 122),Z695,Z695⟩,⟨(R u102 Z1962 102),(R (R Z7743 u44 44) u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3196,(R Z4855 u112 112)⟩,⟨⟨Z961,(R Z6795 u88 88),Z961,Z961⟩,Z2153,Z3540,Z5099⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5499 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1361,Z7122,Z1361,Z1361⟩,(R u113 Z2532 113),Z3931⟩,⟨⟨(R u26 Z471 26),(R (R Z6011 u44 44) u108 108),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1631 u28 28),(R Z7491 u88 88),(R Z1631 u28 28),(R Z1631 u28 28)⟩,(R u63 Z2826 63),(R Z4696 u112 112)⟩,⟨⟨(R u15 Z735 15),(R (R Z6611 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2013,(R (R (R Z7826 u44 44) u108 108) u122 122),Z2013,Z2013⟩,(R u63 Z3247 63),(R Z4900 u112 112)⟩,⟨⟨Z1023,(R (R Z6858 u44 44) u108 108),Z1023,Z1023⟩,Z2230,Z3619,(R Z5174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5254 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R (R Z6948 u70 70) u88 88),Z1155,Z1155⟩,Z2348,Z3718⟩,⟨⟨(R u15 Z305 15),Z5729,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1479,(R (R Z7202 u82 82) u88 88),Z1479,Z1479⟩,(R u116 (R u113 Z2623 113) 116),Z4130⟩,⟨⟨(R Z562 u76 76),(R Z6208 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1812 u100 100),(R Z7548 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2912,Z4767⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u102 Z2059 102),Z3378,(R Z4984 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5303 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R Z7043 u82 82),Z1200,Z1200⟩,(R u102 Z2383 102),Z3771⟩,⟨⟨Z365,Z5820,Z365,Z365⟩,⟨Z1510,(R (R Z7247 u82 82) u122 122),Z1510,Z1510⟩,(R u113 Z2727 113),Z4326⟩,⟨⟨(R u79 Z657 79),Z6335,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z7626 u44 44) u108 108) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3151 127),Z4808⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6747 u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2130,Z3465,Z5062⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5460 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1296 26),Z7096,(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2478,Z3861⟩,⟨⟨(R u65 Z434 65),Z5851,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7313 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u102 Z2782 102),Z4534⟩,⟨⟨Z709,Z6539,Z709,Z709⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z7761 u44 44) u108 108),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,Z3213,(R Z4879 u112 112)⟩,⟨⟨Z967,Z6807,Z967,Z967⟩,Z2167,Z3579,Z5127⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5507,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1369 92),(R (R Z7132 u44 44) u108 108),(R u92 Z1369 92),(R u92 Z1369 92)⟩,(R u113 Z2540 113),Z3982⟩,⟨⟨Z492,(R Z6104 u82 82),Z492,Z492⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7497 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2841 127),(R Z4733 u76 76)⟩,⟨⟨(R u79 Z743 79),Z6631,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,(R (R (R Z7836 u44 44) u108 108) u122 122),Z2024,Z2024⟩,(R u127 Z3260 127),(R Z4914 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R (R Z6876 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R (R Z2240 u108 108) u123 123),Z3637,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R Z6890 u70 70),Z1075,Z1075⟩,Z2327,Z3665⟩,⟨⟨(R u65 Z238 65),Z5635,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R (R Z7153 u44 44) u108 108),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,(R u49 Z2549 49),Z4030⟩,⟨⟨(R Z510 u90 90),(R (R Z6151 u44 44) u108 108),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7521 u88 88) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2852 127),(R Z4744 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6652 u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2030,(R u63 Z3268 63),(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5264 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z6966 u44 44) u70 70) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2355,Z3746⟩,⟨⟨(R u79 Z331 79),Z5737,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1491,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z1491,Z1491⟩,(R u124 (R u116 Z2678 116) 124),Z4206⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z6219 u82 82),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u36 Z1819 36),(R (R (R (R Z7560 u44 44) u88 88) u108 108) u122 122),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2956 113),Z4776⟩,⟨⟨(R u15 Z765 15),(R Z6718 u70 70),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2083,Z3432,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5432,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R Z7054 u88 88),Z1273,Z1273⟩,(R Z2397 u112 112),Z3816⟩,⟨⟨Z378,Z5831,Z378,Z378⟩,⟨(R u86 Z1528 86),(R Z7265 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2739 113),Z4358⟩,⟨⟨Z671,Z6412,Z671,Z671⟩,⟨(R u102 Z1951 102),(R (R Z7700 u44 44) u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3163 127),Z4831⟩,⟨⟨(R Z887 u22 22),(R (R Z6763 u82 82) u122 122),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2136,Z3496,Z5072⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5487,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u26 Z1307 26),Z7103,(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2525 113),Z3878⟩,⟨⟨(R u65 Z447 65),(R Z5863 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7378 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u102 (R u86 Z2795 86) 102),(R Z4634 u112 112)⟩,⟨⟨(R Z719 u70 70),Z6555,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2001,(R (R Z7782 u44 44) u108 108),Z2001,Z2001⟩,(R u63 Z3232 63),Z4888⟩,⟨⟨Z976,Z6832,Z976,Z976⟩,(R (R Z2185 u108 108) u122 122),Z3596,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5221,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R Z6910 u70 70) u82 82),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,Z2339,Z3682⟩,⟨⟨Z258,(R Z5659 u112 112),Z258,Z258⟩,⟨Z1452,(R (R Z7158 u44 44) u108 108),Z1452,Z1452⟩,(R u116 (R u113 Z2570 113) 116),(R Z4062 u76 76)⟩,⟨⟨(R u15 Z519 15),(R Z6170 u82 82),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R Z2880 u52 52),(R Z4750 u76 76)⟩,⟨⟨(R u79 Z752 79),Z6668,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2038,Z3321,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5289,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R (R (R Z7017 u44 44) u70 70) u108 108),Z1187,Z1187⟩,Z2364,Z3760⟩,⟨⟨(R u79 Z341 79),Z5744,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1497,(R Z7217 u82 82),Z1497,Z1497⟩,(R u124 (R u116 Z2691 116) 124),Z4224⟩,⟨⟨(R u15 Z622 15),Z6244,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7587 u122 122),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R Z2986 u60 60),Z4783⟩,⟨⟨(R u79 Z786 79),(R Z6731 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2110,Z3451,(R (R Z5038 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5447,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),(R Z7084 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u63 (R u15 Z2420 15) 63),Z3829⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5840,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u86 Z1535 86),(R Z7276 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2753,(R Z4454 u112 112)⟩,⟨⟨Z691,(R (R Z6432 u44 44) u108 108),Z691,Z691⟩,⟨(R u102 Z1956 102),(R (R Z7723 u44 44) u108 108),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3175,Z4851⟩,⟨⟨Z941,(R (R Z6774 u44 44) u108 108),Z941,Z941⟩,Z2144,Z3524,Z5096⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5493,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1341,Z7119,Z1341,Z1341⟩,(R u113 Z2529 113),Z3884⟩,⟨⟨Z459,(R Z5975 u88 88),Z459,Z459⟩,⟨(R Z1627 u28 28),(R Z7407 u88 88),(R Z1627 u28 28),(R Z1627 u28 28)⟩,Z2806,(R Z4678 u112 112)⟩,⟨⟨(R u15 Z727 15),Z6603,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2007,(R (R Z7798 u44 44) u108 108),Z2007,Z2007⟩,(R u63 Z3238 63),Z4895⟩,⟨⟨(R u116 (R u92 Z1005 92) 116),(R (R Z6843 u44 44) u108 108),(R u116 (R u92 Z1005 92) 116),(R u116 (R u92 Z1005 92) 116)⟩,Z2205,Z3616,(R Z5168 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R (R Z6915 u70 70) u82 82),Z1130,Z1130⟩,Z2344,Z3701⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5690,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1470,(R (R Z7174 u82 82) u88 88),Z1470,Z1470⟩,(R u49 Z2609 49),(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z6195 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1770 36),(R (R Z7545 u88 88) u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u116 Z2891 116),Z4761⟩,⟨⟨(R u79 Z757 79),(R (R Z6683 u44 44) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u36 Z2048 36),Z3326,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5295,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R (R Z7039 u82 82) u88 88),Z1191,Z1191⟩,(R u102 Z2379 102),Z3764⟩,⟨⟨Z353,Z5751,Z353,Z353⟩,⟨Z1504,(R (R Z7226 u82 82) u122 122),Z1504,Z1504⟩,(R u49 Z2707 49),Z4250⟩,⟨⟨(R u79 Z647 79),Z6300,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R (R Z7613 u44 44) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3127 63),Z4805⟩,⟨⟨Z811,Z6737,Z811,Z811⟩,Z2119,Z3458,(R (R Z5051 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5457,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1293 26),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3842⟩,⟨⟨(R Z404 u88 88),Z5846,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1542,(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),Z1542,Z1542⟩,(R (R Z2777 u22 22) u38 38),Z4502⟩,⟨⟨Z703,Z6495,Z703,Z703⟩,⟨(R u102 Z1964 102),(R (R Z7749 u44 44) u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z3200,Z4856⟩,⟨⟨Z964,(R Z6799 u88 88),Z964,Z964⟩,Z2154,Z3543,Z5101⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5502,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1362 u28 28),(R (R Z7123 u44 44) u108 108),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u113 Z2533 113),Z3943⟩,⟨⟨Z472,(R (R Z6012 u44 44) u108 108),Z472,Z472⟩,⟨(R u92 Z1644 92),(R Z7493 u88 88),(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u127 Z2834 127),(R Z4710 u112 112)⟩,⟨⟨(R u15 Z739 15),(R (R Z6612 u44 44) u108 108),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2015,(R Z7829 u122 122),Z2015,Z2015⟩,(R u127 Z3254 127),Z4902⟩,⟨⟨(R Z1046 u22 22),(R (R Z6864 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2236 u108 108) u123 123),Z3620,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z6952 u70 70) u88 88),Z1167,Z1167⟩,Z2349,Z3733⟩,⟨⟨(R u15 Z308 15),Z5732,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1480,(R (R Z7204 u82 82) u88 88),Z1480,Z1480⟩,(R u116 (R u113 Z2624 113) 116),Z4158⟩,⟨⟨(R Z586 u28 28),(R Z6212 u82 82),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1813 u100 100),(R (R Z7551 u88 88) u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u49 Z2920 49),Z4769⟩,⟨⟨(R u15 Z761 15),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u102 Z2060 102),Z3380,(R Z4995 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5304,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R Z7046 u82 82),Z1201,Z1201⟩,Z2384,Z3774⟩,⟨⟨Z366,Z5822,Z366,Z366⟩,⟨(R u26 Z1512 26),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2731 113),Z4338⟩,⟨⟨(R u79 Z658 79),(R Z6348 u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1900 102),(R Z7632 u122 122),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3152 127),(R Z4809 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6750 u82 82) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2131,Z3467,Z5065⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5461,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1297 26),Z7097,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R Z2479 u44 44),Z3866⟩,⟨⟨(R u65 Z437 65),(R Z5853 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u102 (R u86 Z2789 86) 102),(R Z4538 u112 112)⟩,⟨⟨Z710,Z6547,Z710,Z710⟩,⟨(R u102 (R Z1974 u70 70) 102),(R (R (R Z7762 u44 44) u108 108) u122 122),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,(R (R Z3224 u122 122) u128 128),Z4880⟩,⟨⟨Z969,Z6808,Z969,Z969⟩,Z2169,Z3589,Z5135⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5601,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1370 92),(R Z7136 u122 122),(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2541,Z3990⟩,⟨⟨Z503,Z6106,Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7500 u88 88) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2846 127),(R Z4734 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6632,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2025,(R (R (R Z7845 u44 44) u108 108) u122 122),Z2025,Z2025⟩,(R u127 Z3261 127),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u86 Z1053 86),(R (R (R Z6877 u44 44) u108 108) u122 122),(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2300,Z3639,(R Z5187 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5215,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1111 86),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2328,Z3666⟩,⟨⟨(R u65 Z239 65),Z5637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z7154,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,(R u49 Z2550 49),(R Z4034 u112 112)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z6152 u44 44) u108 108),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2855,(R Z4746 u76 76)⟩,⟨⟨(R u79 Z749 79),(R (R Z6655 u44 44) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u36 Z2035 36),(R u63 Z3272 63),(R Z4930 u76 76)⟩⟩,⟨⟨⟨Z35,Z5265,Z35,Z35⟩,⟨(R Z1179 u88 88),(R Z6988 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2358,Z3756⟩,⟨⟨(R u79 Z334 79),(R Z5739 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1494,(R (R Z7211 u82 82) u88 88),Z1494,Z1494⟩,(R u124 (R u116 Z2682 116) 124),Z4209⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z6228 u82 82),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u36 Z1822 36),(R (R Z7563 u88 88) u122 122),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2958 113),Z4777⟩,⟨⟨(R u15 Z766 15),(R Z6721 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2084,Z3433,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,Z7055,Z1274,Z1274⟩,Z2401,Z3817⟩,⟨⟨Z379,(R Z5832 u112 112),Z379,Z379⟩,⟨Z1529,(R (R (R Z7267 u44 44) u82 82) u108 108),Z1529,Z1529⟩,(R u113 Z2743 113),Z4366⟩,⟨⟨Z688,Z6420,Z688,Z688⟩,⟨(R u102 Z1952 102),(R Z7704 u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z3164 127),Z4835⟩,⟨⟨Z917,Z6766,Z917,Z917⟩,Z2141,Z3498,Z5091⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5488,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1308 26),Z7105,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2526 113),Z3879⟩,⟨⟨(R u65 Z449 65),(R Z5865 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7388 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2796 102),Z4638⟩,⟨⟨(R Z721 u70 70),(R Z6568 u122 122),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2002,(R (R Z7787 u44 44) u108 108),Z2002,Z2002⟩,(R u63 Z3233 63),(R Z4890 u112 112)⟩,⟨⟨Z982,(R (R Z6834 u44 44) u108 108),Z982,Z982⟩,(R (R Z2186 u108 108) u122 122),Z3613,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5240,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R Z6911 u70 70) u82 82),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,Z2340,Z3684⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5660,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1464,(R (R Z7163 u44 44) u108 108),Z1464,Z1464⟩,(R u113 Z2573 113),(R Z4078 u76 76)⟩,⟨⟨(R u15 Z531 15),(R Z6172 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1756 102),(R Z7539 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2883,Z4751⟩,⟨⟨(R u79 Z753 79),(R Z6672 u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2039,Z3323,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1188,(R (R Z7021 u70 70) u122 122),Z1188,Z1188⟩,Z2367,Z3761⟩,⟨⟨(R u79 Z343 79),Z5746,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1499,(R Z7220 u82 82),Z1499,Z1499⟩,(R u116 (R Z2696 u100 100) 116),Z4232⟩,⟨⟨(R u15 Z634 15),(R (R Z6276 u44 44) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R (R Z7592 u44 44) u108 108),Z1871,Z1871⟩,(R u63 Z3037 63),Z4800⟩,⟨⟨(R u79 Z787 79),Z6732,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2112,Z3452,(R Z5039 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5450 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),(R Z7085 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u63 (R u15 Z2421 15) 63),Z3830⟩,⟨⟨(R Z401 u70 70),Z5842,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1536,(R (R Z7277 u82 82) u122 122),Z1536,Z1536⟩,Z2755,Z4470⟩,⟨⟨Z692,Z6435,Z692,Z692⟩,⟨(R u102 Z1958 102),(R (R (R Z7726 u44 44) u108 108) u122 122),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3177,Z4852⟩,⟨⟨Z948,(R Z6778 u122 122),Z948,Z948⟩,Z2145,Z3525,Z5097⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5496,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1355,Z7120,Z1355,Z1355⟩,(R u113 Z2530 113),Z3885⟩,⟨⟨(R u26 Z462 26),Z5980,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1629 u28 28),(R (R Z7418 u44 44) u108 108),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u63 Z2814 63),(R Z4680 u112 112)⟩,⟨⟨(R u15 Z730 15),Z6607,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2009,(R Z7802 u122 122),Z2009,Z2009⟩,(R u63 Z3241 63),Z4897⟩,⟨⟨(R u116 Z1006 116),(R Z6847 u122 122),(R u116 Z1006 116),(R u116 Z1006 116)⟩,(R Z2212 u44 44),Z3617,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5251,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1153,(R (R (R Z6916 u70 70) u82 82) u122 122),Z1153,Z1153⟩,Z2345,Z3703⟩,⟨⟨Z300,Z5692,Z300,Z300⟩,⟨Z1471,(R Z7181 u82 82),Z1471,Z1471⟩,(R u49 Z2610 49),(R Z4110 u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z6200 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R Z7546 u88 88),Z1808,Z1808⟩,(R u116 Z2897 116),(R Z4764 u112 112)⟩,⟨⟨Z758,(R (R Z6684 u44 44) u108 108),Z758,Z758⟩,(R u36 Z2049 36),Z3372,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5297,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,(R Z7040 u82 82),Z1192,Z1192⟩,Z2380,Z3765⟩,⟨⟨Z356,Z5818,Z356,Z356⟩,⟨(R u26 Z1506 26),(R Z7241 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2718 49),Z4318⟩,⟨⟨(R u79 Z648 79),Z6311,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),(R Z7617 u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3128 63),Z4806⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6741,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2121,Z3460,Z5058⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1294 26),(R Z7091 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R Z2476 u44 44),Z3854⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5847 u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u86 Z1546 86),(R (R Z7292 u82 82) u122 122),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R Z2778 u22 22) u38 38),Z4522⟩,⟨⟨Z704,(R (R Z6516 u44 44) u108 108),Z704,Z704⟩,⟨(R u102 Z1967 102),(R (R Z7754 u44 44) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3201,Z4858⟩,⟨⟨Z965,(R (R (R Z6801 u44 44) u88 88) u108 108),Z965,Z965⟩,Z2155,Z3566,Z5116⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5503 u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1363 u28 28),Z7124,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u113 Z2534 113),(R Z3974 u76 76)⟩,⟨⟨(R u26 Z475 26),(R Z6075 u70 70),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z7494 u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u127 Z2837 127),(R Z4718 u112 112)⟩,⟨⟨(R u15 Z741 15),Z6615,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,(R Z7832 u122 122),Z2016,Z2016⟩,(R u127 Z3255 127),(R Z4904 u76 76)⟩,⟨⟨(R Z1048 u22 22),(R Z6868 u122 122),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2237 u108 108),Z3632,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R (R (R (R Z6954 u44 44) u70 70) u88 88) u108 108),Z1168,Z1168⟩,Z2351,Z3735⟩,⟨⟨(R u15 Z309 15),Z5733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1481,(R (R Z7205 u82 82) u88 88),Z1481,Z1481⟩,(R u113 Z2632 113),(R Z4174 u112 112)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1814 u100 100),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u49 Z2926 49),Z4771⟩,⟨⟨(R u15 Z762 15),(R Z6712 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2066,Z3395,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5307 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1202,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1202,Z1202⟩,(R u102 Z2391 102),Z3810⟩,⟨⟨Z369,(R Z5824 u112 112),Z369,Z369⟩,⟨(R u26 Z1513 26),(R Z7255 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2732 113),Z4346⟩,⟨⟨(R u79 Z659 79),(R Z6375 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1901 102),Z7688,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3153 127),Z4810⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6751 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2133,Z3488,Z5066⟩⟩,⟨⟨⟨Z141,Z5463,Z141,Z141⟩,⟨(R u26 Z1298 26),Z7099,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2510 49),Z3873⟩,⟨⟨(R u65 Z440 65),Z5856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7319 u88 88) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u86 Z2792 86),Z4542⟩,⟨⟨Z713,Z6548,Z713,Z713⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z7768 u122 122),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R (R Z3225 u122 122) u128 128),Z4884⟩,⟨⟨Z970,Z6811,Z970,Z970⟩,Z2171,Z3593,Z5137⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5604 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1375 92),(R (R Z7140 u44 44) u108 108),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u49 Z2546 49),Z4002⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6120,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7515 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2847 127),(R Z4736 u76 76)⟩,⟨⟨(R u79 Z745 79),(R (R Z6635 u44 44) u108 108),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2027,(R (R u127 (R Z3263 u123 123) 127) u128 128),(R Z4918 u76 76)⟩,⟨⟨(R u86 Z1057 86),(R (R Z6884 u70 70) u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2318,Z3641,(R Z5189 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5218 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R Z6907 u70 70) u82 82),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,Z2329,Z3668⟩,⟨⟨(R Z244 u70 70),(R Z5643 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),Z7156,(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,(R u49 Z2551 49),Z4038⟩,⟨⟨Z512,Z6155,Z512,Z512⟩,⟨Z1712,(R (R Z7530 u88 88) u122 122),Z1712,Z1712⟩,Z2859,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z6656 u44 44) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u36 Z2036 36),(R u63 Z3273 63),(R (R Z4933 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z6996 u44 44) u70 70) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2360,Z3758⟩,⟨⟨(R u79 Z335 79),Z5740,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1495,(R (R (R Z7214 u82 82) u88 88) u122 122),Z1495,Z1495⟩,(R u124 (R u116 Z2684 116) 124),Z4210⟩,⟨⟨(R u15 Z619 15),(R (R Z6232 u82 82) u122 122),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1825 36),(R (R Z7583 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2961 u122 122) u123 123),(R Z4780 u112 112)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2104,Z3434,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5440,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1280,(R (R Z7077 u44 44) u108 108),Z1280,Z1280⟩,(R u63 (R u15 Z2411 15) 63),Z3823⟩,⟨⟨Z386,Z5838,Z386,Z386⟩,⟨Z1530,(R (R (R Z7273 u44 44) u82 82) u108 108),Z1530,Z1530⟩,(R u113 Z2744 113),Z4426⟩,⟨⟨Z689,Z6424,Z689,Z689⟩,⟨(R u102 Z1953 102),(R (R Z7713 u44 44) u108 108),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z3165 127),Z4838⟩,⟨⟨Z922,Z6768,Z922,Z922⟩,Z2142,Z3510,Z5094⟩⟩,⟨⟨⟨Z173,(R Z5490 u112 112),Z173,Z173⟩,⟨(R (R u26 Z1309 26) u28 28),(R Z7106 u122 122),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,(R u113 Z2527 113),Z3880⟩,⟨⟨(R u65 Z450 65),(R (R Z5935 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7404 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 (R u86 Z2798 86) 102),Z4646⟩,⟨⟨(R Z722 u70 70),(R (R Z6583 u44 44) u108 108),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z2004,(R (R Z7789 u44 44) u108 108),Z2004,Z2004⟩,(R u63 Z3235 63),Z4891⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6835,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R Z2187 u122 122),Z3614,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5243 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,Z2342,Z3686⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5662,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1465,(R (R (R Z7166 u44 44) u108 108) u122 122),Z1465,Z1465⟩,Z2594,(R Z4094 u76 76)⟩,⟨⟨(R u79 Z550 79),(R Z6176 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2884 u52 52),Z4753⟩,⟨⟨(R u79 Z754 79),(R (R Z6675 u44 44) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2040,Z3324,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5293,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1189,(R (R (R (R Z7030 u44 44) u70 70) u108 108) u122 122),Z1189,Z1189⟩,(R Z2369 u38 38),Z3762⟩,⟨⟨(R u79 Z344 79),(R Z5747 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1500,(R (R (R Z7222 u44 44) u82 82) u108 108),Z1500,Z1500⟩,Z2700,(R Z4238 u112 112)⟩,⟨⟨(R u79 Z645 79),(R Z6290 u122 122),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1886,(R Z7596 u122 122),Z1886,Z1886⟩,(R Z3042 u60 60),Z4801⟩,⟨⟨(R u79 Z792 79),(R Z6734 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2113,Z3454,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5451,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),(R Z7086 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u127 (R u79 Z2443 79) 127),Z3831⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5843 u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u86 Z1540 86),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2764,Z4482⟩,⟨⟨Z694,Z6444,Z694,Z694⟩,⟨(R u102 Z1961 102),(R (R Z7736 u44 44) u108 108),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3194,Z4853⟩,⟨⟨Z960,(R Z6793 u88 88),Z960,Z960⟩,Z2146,Z3536,(R Z5098 u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5498,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1356,Z7121,Z1356,Z1356⟩,(R u113 Z2531 113),Z3886⟩,⟨⟨(R u26 Z465 26),Z6003,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1630,(R (R Z7479 u44 44) u108 108),Z1630,Z1630⟩,(R u63 Z2815 63),(R Z4694 u112 112)⟩,⟨⟨(R u15 Z731 15),Z6608,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2010,(R Z7822 u122 122),Z2010,Z2010⟩,(R u63 Z3244 63),(R Z4898 u112 112)⟩,⟨⟨(R u116 (R u92 Z1016 92) 116),(R (R Z6851 u44 44) u108 108),(R u116 (R u92 Z1016 92) 116),(R u116 (R u92 Z1016 92) 116)⟩,(R Z2214 u44 44),Z3618,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5253,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R (R Z6946 u70 70) u88 88),Z1154,Z1154⟩,Z2347,Z3716⟩,⟨⟨(R u15 Z302 15),(R Z5728 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1478,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1478,Z1478⟩,(R u116 (R u113 Z2621 113) 116),Z4122⟩,⟨⟨(R u79 Z557 79),(R Z6204 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,(R (R (R Z7547 u44 44) u88 88) u108 108),Z1809,Z1809⟩,(R (R Z2909 u88 88) u128 128),Z4765⟩,⟨⟨(R u15 Z759 15),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2050,Z3375,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5299 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,(R Z7042 u82 82),Z1199,Z1199⟩,(R u102 Z2382 102),Z3769⟩,⟨⟨Z359,(R Z5819 u112 112),Z359,Z359⟩,⟨(R u26 Z1507 26),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2719 49),Z4322⟩,⟨⟨(R u79 Z656 79),(R (R Z6332 u44 44) u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1896 u38 38),(R (R Z7623 u44 44) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3140 63),Z4807⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6743 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2125,Z3463,Z5061⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5459,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1295 26),(R (R Z7094 u88 88) u122 122),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R Z2477 u44 44),Z3856⟩,⟨⟨(R u1 Z426 1),(R Z5849 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1549 u90 90),(R Z7307 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R (R Z2779 u22 22) u38 38),Z4530⟩,⟨⟨Z707,Z6519,Z707,Z707⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z7759 u44 44) u108 108),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,Z3203,Z4876⟩,⟨⟨Z966,(R (R Z6805 u88 88) u122 122),Z966,Z966⟩,Z2156,Z3575,Z5120⟩⟩,⟨⟨⟨Z194,(R Z5505 u112 112),Z194,Z194⟩,⟨(R Z1364 u28 28),(R Z7127 u122 122),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u113 Z2537 113),Z3978⟩,⟨⟨(R u26 Z478 26),(R (R (R Z6083 u44 44) u70 70) u108 108),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2840 127),Z4726⟩,⟨⟨(R u79 Z742 79),(R Z6628 u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2022,(R (R Z7833 u44 44) u108 108),Z2022,Z2022⟩,(R u127 Z3256 127),(R Z4910 u76 76)⟩,⟨⟨(R u86 Z1051 86),(R (R Z6869 u44 44) u108 108),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R Z2238 u108 108) u123 123),Z3635,(R Z5183 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5261,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1171,(R (R Z6955 u70 70) u88 88),Z1171,Z1171⟩,Z2352,Z3739⟩,⟨⟨(R u15 Z320 15),(R Z5734 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1482,(R (R Z7207 u82 82) u88 88),Z1482,Z1482⟩,(R u113 Z2633 113),Z4178⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1815 u100 100),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2932 49),Z4772⟩,⟨⟨(R u15 Z763 15),(R Z6713 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u102 Z2072 102),Z3397,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5309 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z7051 u82 82),Z1235,Z1235⟩,(R u102 Z2392 102),Z3813⟩,⟨⟨Z372,Z5827,Z372,Z372⟩,⟨Z1516,(R (R Z7256 u82 82) u122 122),Z1516,Z1516⟩,(R u113 Z2733 113),Z4350⟩,⟨⟨(R u79 Z660 79),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1906 102),(R (R Z7692 u44 44) u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3154 127),Z4812⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6757 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2134,Z3491,(R Z5069 u112 112)⟩⟩,⟨⟨⟨Z158,Z5481,Z158,Z158⟩,⟨(R u26 Z1305 26),Z7100,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u49 Z2514 49),Z3874⟩,⟨⟨(R u65 Z441 65),(R Z5857 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7343,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2793 102),Z4550⟩,⟨⟨Z716,(R (R Z6551 u44 44) u108 108),Z716,Z716⟩,⟨(R u102 (R Z1976 u70 70) 102),(R (R Z7771 u44 44) u108 108),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,(R Z3227 u128 128),(R Z4885 u112 112)⟩,⟨⟨Z971,(R (R Z6813 u44 44) u108 108),Z971,Z971⟩,Z2180,Z3594,Z5141⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5605,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1393 u123 123),Z7145,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u49 Z2547 49),Z4006⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6143,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2849 127),(R Z4739 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z6636 u44 44) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2028,(R u63 Z3266 63),(R Z4922 u76 76)⟩,⟨⟨(R u86 Z1058 86),(R (R Z6887 u70 70) u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2319,Z3654,Z5191⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18075 ok18075)
