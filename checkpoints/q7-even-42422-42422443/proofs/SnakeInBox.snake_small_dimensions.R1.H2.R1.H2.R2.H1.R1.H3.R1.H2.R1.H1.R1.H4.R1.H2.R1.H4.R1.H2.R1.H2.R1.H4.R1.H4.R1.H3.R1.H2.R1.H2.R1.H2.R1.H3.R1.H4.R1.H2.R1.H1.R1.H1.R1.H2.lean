import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 9002902902068126203924) (lf 57349)) (node (lf 1237135) (lf 1008923977362178134) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 9298167921729048674362) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266164902) (lf 1062957277017636932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756683911430455428) (lf 3260743) (lf 8707746006181656166450) (lf 756683911430455428)) (node (lf 1400875) (lf 963856087935844376) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 945830694914506760) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 1099008066416705644) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 3252619) (lf 9002902924058358759484) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 819740901605031964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354476007636) (lf 1004410478975811604) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775456473) (lf 7748524298456525225992) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 107212853608476) (lf 1044953874899468370) (lf 6107144219)) (node (lf 4094124061) (lf 100063074762796) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 9002893890470824935436) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597575) (lf 3440927) (lf 9003056024455457079316) (lf 1597575)) (node (lf 794657) (lf 1135043458626453624) (lf 794657) (lf 794657)) (node (lf 15906611397) (lf 963886876006727764) (lf 15906611397) (lf 15906611397)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3227987) (lf 891820483057057848) (lf 11476885643)) (node (lf 3020251149) (lf 117653515894808) (lf 3020251149) (lf 3020251149)) (node (lf 134704470319301) (lf 1004384090159480844) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 6936642379230459625480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 3441023) (lf 8707908141265799938108) (lf 14161436819)) (node (lf 16443138197) (lf 9150539909450900865052) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 1098959680724262932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 8707854069482969071624) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 113262784528428) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1008922871206674476) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 115461539381304) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 9003001976861882023948) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 972886382303821862) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 954842291477250064) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695889) (lf 9298167939321234718810) (lf 1695889) (lf 1695889)) (node (lf 68727060930667) (lf 1099000918181838922) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720901) (lf 3277149) (lf 118760812396600) (lf 86321394720901)) (node (lf 11142328842320922066958) (lf 981897974504865816) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9002984002601856041108) (lf 891817738975625228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114389) (lf 7305676339897124077576) (lf 16712114389) (lf 16712114389))) (node (node (lf 117108525670547) (lf 878304191582781456) (lf 990910678431400004) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 837761893560320040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839366271999406669852) (lf 122610043371558) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727731888189) (lf 7305658327697637818380) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 103914654638229) (lf 1116999921649516590) (lf 103914654638229) (lf 103914654638229)) (node (lf 14295801989) (lf 1135043453861691436) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 891816086688284732) (lf 7047258181) (lf 7047258181)) (node (lf 1056881) (lf 9002812830075578630164) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 8560136020396645777450) (lf 11208351879)) (node (lf 3825541159) (lf 927820695592353808) (lf 3825541159) (lf 3825541159)) (node (lf 133605092925651) (lf 860280996443275272) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 129756868477023) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3228009) (lf 1098999263142838328) (lf 13892706443)) (node (lf 385041) (lf 783712100156801052) (lf 385041) (lf 385041)) (node (lf 135804116164759) (lf 1062926485121916940) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 1098953083654176776) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 116561319460888) (lf 1062968272603676742) (lf 14429642899)) (node (lf 11585104750433446281258) (lf 819750793317302316) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101304989) (lf 891817740988891178) (lf 15101304989) (lf 15101304989)) (node (lf 139105067049149) (lf 1062926485121597452) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778273) (lf 1135014320964337722) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 9150422830154240180278) (lf 7047012421) (lf 7047012421)) (node (lf 7047274567) (lf 1098983325056270396) (lf 7047274567) (lf 7047274567)) (node (lf 3449251) (lf 8117414150532183326740) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548869) (lf 3424537) (lf 8117513229723985657876) (lf 548869)) (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 1810635) (lf 954876378217087054) (lf 1810635) (lf 1810635)) (node (lf 8121098345) (lf 1098986069003329604) (lf 8121098345) (lf 8121098345))) (node (node (lf 1138699) (lf 3539273) (lf 1044953872751984690) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1116978477548142616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 122610043125768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 3506553) (lf 8707773033276978577468) (lf 5570207763)) (node (lf 16308953267) (lf 7822257242551085383708) (lf 16308953267) (lf 16308953267)) (node (lf 51133398212635) (lf 1004413777510744084) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 9002902895471056437256) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107389979) (lf 878297596123529256) (lf 9003002015344788996178) (lf 6107389979)) (node (lf 68723570860061) (lf 954865381221548076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922144) (lf 122610043469874) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 9002902897670079692812) (lf 1007735) (lf 1007735)))) (node (node (node (lf 873778601320824964) (lf 3162407) (lf 882796790993584166) (lf 873778601320824964)) (node (lf 123156108116112) (lf 1008885487810838544) (lf 123156108116112) (lf 123156108116112)) (node (lf 1062970471896088716) (lf 9298140914424935563348) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3424597) (lf 990899676335603768) (lf 1155085)) (node (lf 59926403964941) (lf 136347495268376) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007239381) (lf 860280996711710732) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936103172250566740) (lf 972858892499451912) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46730922074131) (lf 13086515224) (lf 7748524331441874059332) (lf 46730922074131)) (node (lf 2007189) (lf 8265123215508996046876) (lf 2007189) (lf 2007189)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 666609714423037964) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 119859854393388) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 1008923970718318636) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 120959097602104) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 747678905762365460) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 1098997067475222566) (lf 13221666949)) (node (lf 96218610196615) (lf 79172353753104) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 1135030259722092640) (lf 1728595) (lf 1728595)) (node (lf 13429734148749317144620) (lf 1004423677276291154) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 702640716170477700) (lf 3408225) (lf 1098989367538040888) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 1008922871206674456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 909804096918732812) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547861) (lf 972875385174114312) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474325) (lf 981891930814890000) (lf 8560280149878373056580) (lf 14295474325)) (node (lf 8120639543) (lf 1008898681950535720) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 1044926379995160614) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 8707628891700623392780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 981891933365026870) (lf 103914386137229) (lf 103914386137229)) (node (lf 6912860231) (lf 9150404811357684154414) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 945860937725395004) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 909808493555810324) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 57728185999399) (lf 9298113855443775946768) (lf 57728185999399) (lf 57728185999399)) (node (lf 133604958691475) (lf 122604673761288) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040714415) (lf 134155385634932) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7305793462074738245692) (lf 7600842263877932630150)) (node (lf 3020234769) (lf 954848888547016732) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571222) (lf 860278798225293332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 972880882732335112) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 13087146008) (lf 9003002008747719229510) (lf 963870385950048390)) (node (lf 103916399648939) (lf 963865983540641836) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 118760074985514) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 7453331359479384997900) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 180324605132808) (lf 9150539923744552026166) (lf 180324605132808) (lf 180324605132808)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 990910675210174484) (lf 286739)) (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 9298122896727891165262) (lf 13624713357) (lf 13624713357)) (node (lf 136904835915945) (lf 945864779774967878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885804043) (lf 3260747) (lf 882808885621522488) (lf 2885804043)) (node (lf 129204361715851) (lf 981877083783626776) (lf 129204361715851) (lf 129204361715851)) (node (lf 12544308438262509879316) (lf 1044909887320743944) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 3375485) (lf 9002956967253887303740) (lf 10134659219)) (node (lf 102816619585683) (lf 9150422815860589019164) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 118757188689940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933528) (lf 8117513223126915891208) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550643867) (lf 954870334661230632) (lf 1098999269853921372) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 102262098051116) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15101272225) (lf 105015977410616) (lf 15101272225) (lf 15101272225)) (node (lf 2105595) (lf 8707809035685718540300) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 1044926379994841126) (lf 4630585349)) (node (lf 1384581) (lf 702640714223419408) (lf 1384581) (lf 1384581)) (node (lf 12322920488879339945998) (lf 1135023662652325972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 122610043666506) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887580933094851559428) (lf 3473751) (lf 909835981346619448) (lf 9887580933094851559428)) (node (lf 59927477723149) (lf 95665028186136) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704738771093) (lf 105012756152332) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 9002677715489687502856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46730922074117) (lf 13087146019) (lf 8707755023276515573828) (lf 46730922074117)) (node (lf 31339772698647) (lf 1008892085954936860) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605909) (lf 882810541465698342) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 7748299120674179547148) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 13087146028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1008926169741606956) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 129755190755384) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 6936741465019331723284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 846770192461004842) (lf 2617319431)) (node (lf 100617059360903) (lf 783705507516235792) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 860264503768612872) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980484331) (lf 1099000918718709842) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723147) (lf 3514795) (lf 1062964968028782648) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 119854284357656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 118756651819020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 846751500763332616) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 9003074065242245660740) (lf 1677910035)) (node (lf 8120639513) (lf 783718701655769128) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 1098983323579875366) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 846753699786588172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 954858786031042606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 118759873044540) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1044916484390191124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1677795333) (lf 3178821) (lf 1098997067743658026) (lf 1677795333)) (node (lf 7046766601) (lf 9298140877041540218896) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056162730178) (lf 882780300131205128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8657969261) (lf 1062972122370768988) (lf 8657969261) (lf 8657969261))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 8560172059089269456956) (lf 10035172900632860393480)) (node (lf 7583670289) (lf 85769423519772) (lf 7583670289) (lf 7583670289)) (node (lf 136903762043093) (lf 1004396185324437524) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306077753) (lf 9002857859474782650376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338296188937) (lf 878297595318222876) (lf 8117513259410799607882) (lf 31338296188937)) (node (lf 138001260109995) (lf 1116988373152940076) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1044940128319766570) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 8560136003903971360780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319063) (lf 963886881576763476) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 1116992771199991862) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 8560172037099036901396) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 8560280123490093989908) (lf 1204357)) (node (lf 270361) (lf 1135030264486920288) (lf 270361) (lf 270361)) (node (lf 1613965) (lf 1008919573745631310) (lf 1613965) (lf 1613965)) (node (lf 128108541542568) (lf 990900776048754758) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403029131) (lf 3440975) (lf 990895278289027128) (lf 10403029131)) (node (lf 128654538793098) (lf 100059182366744) (lf 128654538793098) (lf 128654538793098)) (node (lf 119311307530389) (lf 1098983321566609416) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 3539325) (lf 1098997068951617596) (lf 12013723795)) (node (lf 1548467) (lf 9298086840443081441308) (lf 1548467) (lf 1548467)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 990910674404868104) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 107213658914856) (lf 8707908158857985982556) (lf 12550627467)) (node (lf 16980091037) (lf 113257214492716) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 122608700391480) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1062968268711362572) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 8560136018197622521894) (lf 9463472261)) (node (lf 1368103) (lf 783705503087034384) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1008923971792142422) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 1044946171204460618) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 1044943972181000248) (lf 9887652997286160605188)) (node (lf 3154468879) (lf 1135007169977434136) (lf 3154468879) (lf 3154468879)) (node (lf 134704470204565) (lf 1004406080392364044) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 8707610875103090622472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981044251920580612) (lf 878294295977984016) (lf 8117513256112264724548) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 1134992876326748188) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 909818390569893926) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 8707529812508821061644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186389) (lf 954870335063883822) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 134155384815672) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034801) (lf 8560054943508725055508) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 1062942977796014122) (lf 9597689991)) (node (lf 1035923583082487942) (lf 9297996761853464100880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102158438002440724053245970) (lf 1004384089891045384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211023) (lf 127557845901416) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3260771) (lf 129756868476984) (lf 9731956871)) (node (lf 7583686701) (lf 136347495825432) (lf 7583686701) (lf 7583686701)) (node (lf 119311441649815) (lf 1044940126306500620) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 118756383064072) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659603) (lf 13086588952) (lf 8117513257211776352326) (lf 5838659603)) (node (lf 67624059232307) (lf 981877085260431400) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305045) (lf 860290894329774122) (lf 15101305045) (lf 15101305045)) (node (lf 139105067245789) (lf 945832893065134092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 981891933633462330) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 963883583311200390) (lf 1116988373153480750) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 1004423675799896124) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 7305757411287486660628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 990889780730855474) (lf 92918464454791)) (node (lf 15637749927) (lf 85764859985944) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 1004411577682149384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1062977062656868447) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 3178869) (lf 972886383780216892) (lf 88520417976457)) (node (lf 925713) (lf 783712104586002460) (lf 925713) (lf 925713)) (node (lf 123159866687700) (lf 846758100181942292) (lf 123159866687700) (lf 123159866687700)) (node (lf 13872528070710259417144) (lf 8560172030501967134728) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345582600) (lf 954870333855924252) (lf 9003002010946742485066) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 954863182198259756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 105015306289202) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 7748515293456293724172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269911) (lf 116561319690324) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 963872582355566650) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3391763) (lf 972886381095862292) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 8117477200926966628372) (lf 90117)) (node (lf 1564823) (lf 117655261069347) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 1135009369001164858) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 1062957271447494724) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3375433) (lf 972886383109128242) (lf 92368171745412)) (node (lf 32438747504683) (lf 981870486713761816) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 3375481) (lf 972888582803505212) (lf 1204243)) (node (lf 11289920815357025861650) (lf 9150404801462079504412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 891794096455729172) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 972886380290555912) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127827) (lf 1116999920441557020) (lf 1062968273408983122) (lf 6107127827)) (node (lf 8389107771) (lf 1116992771199516716) (lf 8389107771) (lf 8389107771)) (node (lf 1585337444088922204) (lf 1004410480989077554) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 972886380558991372) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3473695) (lf 9003074038853966594068) (lf 1204363)) (node (lf 10805813393) (lf 702640708586242064) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 8265123246295321624660) (lf 14832672909) (lf 14832672909)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3277139) (lf 909834881834975288) (lf 13624369291)) (node (lf 7315234859) (lf 119852807585816) (lf 7315234859) (lf 7315234859)) (node (lf 117112149942421) (lf 860278797688422412) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681428) (lf 7231790284410349322248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 9003056046445689634876) (lf 7748434236364146507923)) (node (lf 1548437) (lf 9298113862040845713436) (lf 1548437) (lf 1548437)) (node (lf 9224371956933029675162) (lf 1099000914557960212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 9003001974662858768392) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 116561319460908) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 116555749425196) (lf 499769) (lf 499769)) (node (lf 106994141370981130044981282) (lf 122609640030264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8707908114877520871436) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3178801) (lf 8707755006783841157158) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 963849490866208784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101190289) (lf 1135026961187209306) (lf 15101190289) (lf 15101190289)) (node (lf 68727060930661) (lf 118761350226002) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 3342685) (lf 990902974870536248) (lf 9731940485)) (node (lf 96218744414351) (lf 1008919572671741976) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 891789698409218060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 8560054936911655288840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408787) (lf 927848735286345744) (lf 1044953873959944260) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 927833887449907240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 990883183862710310) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558125) (lf 8560036924712169029644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506840682645) (lf 1135014320159031342) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1004411581171810364) (lf 7852630117) (lf 7852630117)) (node (lf 1056865) (lf 846758097833099284) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8707709972986590625834) (lf 13355835527)) (node (lf 2751782921) (lf 8043735258429244735504) (lf 2751782921) (lf 2751782921)) (node (lf 118211795902611) (lf 1004396184519131144) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 129757339123820) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 3260777) (lf 1062977062656868408) (lf 11745222791)) (node (lf 925743) (lf 819740897712635932) (lf 925743) (lf 925743)) (node (lf 135804116066455) (lf 1062972117002059788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 7231970428395444469768) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 117660831105048) (lf 1098997069622706246) (lf 12282159239)) (node (lf 11585104750433446281242) (lf 837765192095219756) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218653) (lf 909820589593149482) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 1098955282677432332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 954876383787122766) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 9297996782744185028662) (lf 4765294601) (lf 4765294601)) (node (lf 7047274535) (lf 1098981670956818492) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 8560136008302017871892) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 3473689) (lf 8560235087493820203028) (lf 90119)) (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941707) (lf 9298113889528636407886) (lf 1941707) (lf 1941707)) (node (lf 66528037642281) (lf 1099000917779185732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3162443) (lf 1062968271261499442) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 1134992876326060056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 990866691188293640) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 7231754255613330292744) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 3539321) (lf 972892980850081852) (lf 3422773267)) (node (lf 12550824083) (lf 8043618171436002656284) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 945837291984273428) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 8560199052099731406856) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85232590957988797898440714) (lf 878301994170105896) (lf 9003056058540317540434) (lf 85232590957988797898440714)) (node (lf 4094009373) (lf 963872580610506796) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 1004423675128807474) (lf 15101305049) (lf 15101305049)) (node (lf 1007711) (lf 8560199054298754662412) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1089541) (lf 3211559) (lf 891803990382542886) (lf 1089541)) (node (lf 319523) (lf 79172353589264) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1008922872280514644) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1004418179181199434) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 3359063) (lf 1044942872669356088) (lf 15944059559941)) (node (lf 4094009357) (lf 138546786959384) (lf 4094009357) (lf 4094009357)) (node (lf 121510599237781) (lf 765688908842614796) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104933028083) (lf 8117233999950018412552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190509587) (lf 107212852977692) (lf 972886384317087812) (lf 46731190509587)) (node (lf 134153036513428) (lf 981870488190664732) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555817045) (lf 105014500982822) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 6936642381429482881036) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 123158389325868) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 117655261069356) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 122610311200824) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 6936723450620822208532) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1613957) (lf 3277107) (lf 7231925411090868355114) (lf 1613957)) (node (lf 127005338443943) (lf 1116971880478507024) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 9298276029010826690656) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429788193594314407980) (lf 1062964968028889170) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3440993) (lf 118761349333048) (lf 1171471)) (node (lf 1071961176664260774) (lf 116555749425176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 945832893937762316) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513108) (lf 8117369107938839773192) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 1008913528579162128) (lf 9003002007648207601732) (lf 14295408773)) (node (lf 66524279136281) (lf 92366493286440) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 1062954526560845862) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 7231925394598193938444) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 837765195719196718) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 945859282216828988) (lf 16443580645) (lf 16443580645)) (node (lf 141304157634784) (lf 945837291111645204) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 972886382572257322) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 963849492611383312) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 860290892048072712) (lf 133605361377491) (lf 133605361377491)) (node (lf 1076488969238724782) (lf 1044956072647655516) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 3260781) (lf 7748515319844572790844) (lf 1187857)) (node (lf 7583670313) (lf 963856087935975452) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061472918) (lf 747678908379611156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 136352529055768) (lf 8707908146763358076998) (lf 31337759301653)) (node (lf 103916399583387) (lf 981880382318559276) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 122610043404330) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 7748479264659274694668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 113262784806990) (lf 778263) (lf 778263)) (node (lf 180326886850568) (lf 981884781841825846) (lf 180326886850568) (lf 180326886850568)) (node (lf 7986798631) (lf 1004411581708681284) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 7748515297854340235284) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1044953870738718740) (lf 77978150488493595035746308)) (node (lf 270365) (lf 1135026965952036954) (lf 270365) (lf 270365)) (node (lf 14832722061) (lf 8265123242996786741326) (lf 14832722061) (lf 14832722061)) (node (lf 136904835899561) (lf 1004418178912763974) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033385995) (lf 3293515) (lf 891816085010481208) (lf 5033385995)) (node (lf 129205167022219) (lf 92366493253656) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510599237843) (lf 1062954524547579912) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727597867123) (lf 972854494452875272) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 3391869) (lf 990910677894529084) (lf 10403094675)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 122610043224084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186392) (lf 8560235080896750436360) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698127515) (lf 963877533915988008) (lf 1062977069904658536) (lf 14698127515)) (node (lf 12685107357) (lf 1116994970222805036) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191840) (lf 122608163455032) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105591) (lf 9002956940865608237068) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1062940778772758566) (lf 1409392645)) (node (lf 1876137) (lf 756683905188560912) (lf 1876137) (lf 1876137)) (node (lf 12322920488879339913230) (lf 8265123247394833252438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 990902975072010314) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 945864778902454328) (lf 9887652990688889487364)) (node (lf 11068532865973856059404) (lf 1116988373152940056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134705007206597) (lf 122604942196748) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 747672308692598792) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509573) (lf 136352529055779) (lf 9002902928456405270596) (lf 46731190509573)) (node (lf 11437233557518980268054) (lf 9150593952646429409308) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133398294557) (lf 882796792805621798) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 972858892767887372) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 136352529055788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 119854284357676) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 129757338239032) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 7231889370199221420052) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 882798990016839722) (lf 4764803079)) (node (lf 127005875364007) (lf 819734304535265296) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 630578720997998600) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484325) (lf 120960776134748) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3539297) (lf 1098993765584617528) (lf 5301723143)) (node (lf 3154485289) (lf 1135026961187029016) (lf 3154485289) (lf 3154485289)) (node (lf 119311441748167) (lf 122610043158540) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 882780298319167496) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 107212852920344) (lf 972888583474593862) (lf 3691192343)) (node (lf 66524279021593) (lf 819747498674798632) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 1098969576328912934) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 882782497342423052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 927848738104918074) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 9298113871936450363438) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 122610043551804) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 1062930883168108564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677860873) (lf 3227973) (lf 8707908131370195288106) (lf 1677860873)) (node (lf 57728185999369) (lf 1008885488885170192) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 1004410478170505224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969257) (lf 1098999263142862940) (lf 8657969257) (lf 8657969257))) (node (node (lf 79724190736521) (lf 3441009) (lf 8707746011679214305340) (lf 79724190736521)) (node (lf 335889) (lf 1116978477548273692) (lf 335889) (lf 335889)) (node (lf 136904298930391) (lf 1004400583371014164) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259515496) (lf 7748515291257270468616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 878301993364799516) (lf 1044953874362597450) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 1135002771930857516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 1062942977796333610) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 8707709956493916209164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 981901280086278228) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 9298276005921082507318) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 8707745989688981749780) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 8707854076080038838292) (lf 1597573)) (node (lf 6509830169) (lf 136352529055856) (lf 6509830169) (lf 6509830169)) (node (lf 1941725) (lf 9150593980134220103758) (lf 1941725) (lf 1941725)) (node (lf 1117020816129425576) (lf 1004423676470984774) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3457359) (lf 1044938474622779448) (lf 11476770955)) (node (lf 128655344099466) (lf 102258474057752) (lf 128655344099466) (lf 128655344099466)) (node (lf 121510330785989) (lf 1098953083654496264) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306045013) (lf 9002641686692668473352) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161207443) (lf 3359103) (lf 8560280145480326545468) (lf 14161207443)) (node (lf 16443220147) (lf 8043735265026314502172) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855771) (lf 1062930883168428052) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 1044953869933412360) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 1135014319756378152) (lf 9003056064037875679324) (lf 14698111115)) (node (lf 138551150198940) (lf 1117005965339246636) (lf 138551150198940) (lf 138551150198940)) (node (lf 827427) (lf 108864469516344) (lf 827427) (lf 827427)) (node (lf 2056439) (lf 1098997065730392076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 30239724199943) (lf 819734300642869264) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 9298167937122211463254) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 1062960569982378058) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3490139) (lf 1062958370958917688) (lf 86321394720907)) (node (lf 7449468971) (lf 102262098051096) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 882810539720867852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980582645) (lf 765686707202113544) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046450943836164) (lf 107212047745040) (lf 8560235113882099269700) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 9298275991627431346204) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057693) (lf 1004413778718703654) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 9002677717688710758412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230805) (lf 981891932828155950) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1135030259721961516) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 882810542942093372) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 9002776801278559600660) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 7231970447087142141994) (lf 10134560903)) (node (lf 1035927981128999046) (lf 7822347307946563190800) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102158438020455122562727954) (lf 860278797419986952) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584210991) (lf 127557845188703) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3309923) (lf 134154915053624) (lf 11745239183)) (node (lf 385065) (lf 138546787516440) (lf 385065) (lf 385065)) (node (lf 135804250415255) (lf 1044912086343999500) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 990866690986672136) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 107214597963800) (lf 8560235114981610897478) (lf 5838659591)) (node (lf 67624059232283) (lf 1008898683024703528) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218709) (lf 882810541734133802) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245757) (lf 118756651499532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 1008913531397734458) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 1135002771931398190) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 1044940129527726140) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 7453331363877431509012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 1044932977064607794) (lf 92918464454789)) (node (lf 128104447402121) (lf 819740897712504856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 909832137216704520) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 3195253) (lf 8117459208518689669180) (lf 9731940489)) (node (lf 11216124825265393434640) (lf 9297942725255005323292) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1117015867454570708) (lf 1004406080929234964) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872528070710125199416) (lf 8707745983091911983112) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 963877533110681628) (lf 9003056054142271029322) (lf 1269787)) (node (lf 9224227823600260169882) (lf 963870381587218476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 122607492333618) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 972885281047347212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269903) (lf 1117009268907638868) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 981886980865081402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1004423676336767044) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 8117459186528457113620) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 9002920916466635718676) (lf 155653)) (node (lf 1826967) (lf 117660831318102) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 8043735292514105196622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032807) (lf 1062972120760156228) (lf 8121032807) (lf 8121032807))) (node (node (lf 92368641532038) (lf 3424585) (lf 8560181060790966075442) (lf 92368641532038)) (node (lf 58827026571307) (lf 1008892084880637976) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 118760074706952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 6567671468958578475016) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 3424633) (lf 8117477222917199183932) (lf 1812111379)) (node (lf 12550856883) (lf 9297978754052024352796) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283609) (lf 8117459179931387346952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959644171) (lf 1135014318951071772) (lf 1098997070428012626) (lf 3959644171)) (node (lf 33539064438813) (lf 1135007169977434156) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 8560181039900245147660) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597579) (lf 3490079) (lf 7231889380094826070054) (lf 1597579)) (node (lf 15100813469) (lf 79167790186512) (lf 15100813469) (lf 15100813469)) (node (lf 15906414733) (lf 981901274516242516) (lf 15906414733) (lf 15906414733)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3293523) (lf 945863679390810168) (lf 13624500363)) (node (lf 33538124898317) (lf 123151745122328) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319253) (lf 747674510333100044) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 7305577260705321746440) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 3506559) (lf 9003074060844199149628) (lf 1220629)) (node (lf 2007229) (lf 8043744272225569259548) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029609626) (lf 860280998456541222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 8707908112678497615880) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 117660831105068) (lf 33537050976269) (lf 33537050976269)) (node (lf 1056825) (lf 1117009263874179116) (lf 1056825) (lf 1056825)) (node (lf 1892581) (lf 14497079352) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 9003056020057410568204) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 1044953871946678310) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 981863889644126224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 9298276025712291807322) (lf 1843345) (lf 1843345)) (node (lf 68727060930605) (lf 122610043732050) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279629) (lf 3318163) (lf 1044946171204288568) (lf 10537279629)) (node (lf 131403384971431) (lf 1135020364117164056) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834291348) (lf 1004411577950584844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549861) (lf 8707628889501600137224) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 954870333050617872) (lf 1062968272469459012) (lf 10537312389)) (node (lf 3825655849) (lf 954855485616783400) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 1004423674323501094) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558109) (lf 765688906225369100) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914654638221) (lf 927848737836482614) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 909830485197799484) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 882786895388934164) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 7305793452179133595690) (lf 11208417415)) (node (lf 7046766631) (lf 8265096187314162008080) (lf 7046766631) (lf 7046766631)) (node (lf 133605361361107) (lf 1004400582565707784) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 134154915668084) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3178861) (lf 1099005860212703288) (lf 13892706439)) (node (lf 7583686673) (lf 837755296490553372) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 1098955282677751820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 119859854393368) (lf 8560280150977884684358) (lf 14429642887)) (node (lf 11585104750433446215706) (lf 927837185984806956) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980353237) (lf 945860936517435434) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 7231970430594467725324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 7047012361) (lf 8265069186607118663734) (lf 7047012361) (lf 7047012361)) (node (lf 7449927751) (lf 1099000917242314812) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 8707709960891962720276) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 8707809040083765051412) (lf 155655)) (node (lf 1318945) (lf 119859854573658) (lf 1318945) (lf 1318945)) (node (lf 1663117) (lf 8265105228598277226574) (lf 1663117) (lf 1663117)) (node (lf 8121032745) (lf 909835989198389318) (lf 8121032745) (lf 8121032745))) (node (node (lf 2885787659) (lf 3195211) (lf 1098997068280528946) (lf 2885787659)) (node (lf 102816082649227) (lf 92361929850904) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 1004423672310235144) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 7305541231908302716936) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3187075) (lf 8560235109484052758588) (lf 5570453523)) (node (lf 16308986035) (lf 8264979100320919928860) (lf 16308986035) (lf 16308986035)) (node (lf 67626072629275) (lf 1004418175557320724) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410315284712) (lf 8707773004689676255240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361555) (lf 878304193193394216) (lf 1044956074325377116) (lf 10537361555)) (node (lf 8389107757) (lf 981886979388424236) (lf 8389107757) (lf 8389107757)) (node (lf 123709890961569) (lf 1062972119552196658) (lf 123709890961569) (lf 123709890961569)) (node (lf 974959) (lf 8707773006888699510796) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3260711) (lf 118758396330022) (lf 872488965)) (node (lf 352291) (lf 1116971880478343184) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 9150593983432754987092) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 118760813355082) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 3408215) (lf 1062957271447273528) (lf 24740957921293)) (node (lf 7315365933) (lf 819750793317302296) (lf 7315365933) (lf 7315365933)) (node (lf 134704738771141) (lf 801717705861644300) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641320661) (lf 8559955857719852957704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15944596496389) (lf 107214597963811) (lf 8117459212916736180292) (lf 15944596496389)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 122606687027238) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 7231790286609372577804) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 7516553251) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1117010363385823276) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 127556167467064) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 9002758786880050085908) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3309875) (lf 7305712387385840779306) (lf 1105927)) (node (lf 100616656707719) (lf 1134986279256424464) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026200147) (lf 1135043453861691504) (lf 63228026200147) (lf 63228026200147)) (node (lf 13429788191944845590572) (lf 1062972121699680338) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 3473761) (lf 990907372917112888) (lf 3154255887)) (node (lf 1071961176664260750) (lf 1135024762163740696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12617996332616565440534) (lf 1004418175020449804) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 8560090965708674318344) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 107212048302096) (lf 8707908145663846449220) (lf 954848892909928580)) (node (lf 3825541145) (lf 1116985074618040360) (lf 3825541145) (lf 3825541145)) (node (lf 14832853205) (lf 1062940778773078054) (lf 14832853205) (lf 14832853205)) (node (lf 68726792364093) (lf 7305712370893166362636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 107214598438966) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630151012359) (lf 9297996778346138517550) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638241477) (lf 1004418178241675324) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 118757188370452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8560181056392919564330) (lf 1122313)) (node (lf 3825541129) (lf 8265123208911926280208) (lf 3825541129) (lf 3825541129)) (node (lf 133605092909203) (lf 1004406080123928584) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211053) (lf 1044956066809110620) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 3309933) (lf 972885284268572732) (lf 1140973581)) (node (lf 368657) (lf 981870486713892892) (lf 368657) (lf 368657)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 8560136001704948105224) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 138551552344088) (lf 9003056051943247773766) (lf 18143619751945)) (node (lf 138001394393259) (lf 1008901980485435436) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811344028) (lf 990896932791222314) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 972880883000770572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960966120767406094) (lf 1117005970372755534) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 180326886834184) (lf 9298140897932261146678) (lf 180326886834184) (lf 180326886834184)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 972885281584218132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1062968269248233492) (lf 1106053)) (node (lf 6509830173) (lf 123158389456992) (lf 6509830173) (lf 6509830173)) (node (lf 1810629) (lf 981897975981359182) (lf 1810629) (lf 1810629)) (node (lf 136355080093924) (lf 118760544919622) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033517067) (lf 3342667) (lf 909830483788398648) (lf 5033517067)) (node (lf 102266259726474) (lf 1116985074618007576) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311307530437) (lf 1062924286098661384) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306159701) (lf 8117197971152999383048) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 3416479) (lf 1044953873423073340) (lf 12013707411)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 990873288258060308) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968664) (lf 8707809033486695284744) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12550627475) (lf 981891932425502760) (lf 1099005866923688040) (lf 12550627475)) (node (lf 16980091067) (lf 1135009369000722476) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 107764957872184) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 990910674673303564) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 972880884745601062) (lf 4630618117)) (node (lf 1876101) (lf 6420223621556246741008) (lf 1876101) (lf 1876101)) (node (lf 13893198023) (lf 981902374027870294) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 1004423676739420234) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 3539287) (lf 118760543928376) (lf 9887652997286160605194)) (node (lf 1433647) (lf 100063074762776) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 860290892316508172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 972868788104249352) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980732527781374738436) (lf 107212047581200) (lf 8117477227315245695044) (lf 83418980732527781374738436)) (node (lf 11437512781245968695318) (lf 9298167905236374257692) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 8117234002149041668108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 138551552344108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1135026961187029036) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 134153237332024) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 7305676346494193844244) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 118758664765482) (lf 2617368583)) (node (lf 819750800968704134) (lf 9150404794865009737744) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438020456222141603906) (lf 1004379691844468744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554371817700) (lf 120960775348316) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 3162467) (lf 120960775323704) (lf 5301985295)) (node (lf 385069) (lf 123152819290136) (lf 385069) (lf 385069)) (node (lf 135804250415315) (lf 990868890211549196) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 891787497708126216) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 2953076760) (lf 8560199086184591867974) (lf 5838675991)) (node (lf 1531963) (lf 9150404808059149271080) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1099000915765919782) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 891789696731381772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 954870335869190202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023044231) (lf 981880383795314734) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 990896933999181884) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 1098959680723943444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2751668233) (lf 3260741) (lf 882803388063350834) (lf 2751668233)) (node (lf 10920940896786378440712) (lf 1116971880479064080) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8929188018558074372242) (lf 891817738707189768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242088) (lf 1099000919389798492) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956877) (lf 3457393) (lf 9002893916859104002108) (lf 9731956877)) (node (lf 925737) (lf 1134992876326191132) (lf 925737) (lf 925737)) (node (lf 136904298930389) (lf 105013293023252) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872528070710259515448) (lf 972885280778911752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 878304192388087836) (lf 1062968272872112202) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 837769590141796396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 1098971775352168490) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 9002857861673805905932) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564833) (lf 1008922877850550356) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 8265096210403906191418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257831) (lf 118760409915460) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 9002893894868871446548) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 9003001981259928535060) (lf 1138823)) (node (lf 270353) (lf 138551552344176) (lf 270353) (lf 270353)) (node (lf 1810573) (lf 9298167932724164952142) (lf 1810573) (lf 1810573)) (node (lf 136355080093864) (lf 1044943978019749958) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 13624254603) (lf 3490127) (lf 1062952873400696888) (lf 13624254603)) (node (lf 1053944579064422538) (lf 113254932512792) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206611) (lf 1099000913752653832) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329300565) (lf 6124985639985762959368) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 3383707) (lf 8707854098070271393852) (lf 12013756563)) (node (lf 1466517) (lf 8265096193911231774748) (lf 1466517) (lf 1466517)) (node (lf 138003407790235) (lf 1062972117538930708) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 1062968268442927112) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 107214061027372) (lf 9003074078436385194076) (lf 14698373275)) (node (lf 1564859) (lf 1135020364117164076) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 122608834625592) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8560280119092047478796) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3391789) (lf 972885282792177702) (lf 1122437)) (node (lf 56628003266567) (lf 837748699420786704) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 1008926170815397978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1062972121162809418) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 3178845) (lf 1098987168514752568) (lf 9731940491)) (node (lf 3154436111) (lf 1116994970222805016) (lf 3154436111) (lf 3154436111)) (node (lf 8117540287063797563540) (lf 882782499154460684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 6936741458422261956616) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10182981046451145187332) (lf 878297594512916496) (lf 8707809066472044118084) (lf 10182981046451145187332)) (node (lf 1107989974220161190) (lf 783718697226567720) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718556701) (lf 1004418176765280294) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019293) (lf 6936723446222775697420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386186381) (lf 1008913530592428078) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 136347495825452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 882808887433527356) (lf 7315726437) (lf 7315726437)) (node (lf 1056889) (lf 801722101290909716) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 7305757423382114566186) (lf 11208302727)) (node (lf 1035927981531652230) (lf 7896134284241535614992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222074355730) (lf 747672311309844488) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449960495) (lf 127558315868264) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892722831) (lf 3342691) (lf 1044956066809086008) (lf 13892722831)) (node (lf 3154452497) (lf 756690502258327580) (lf 3154452497) (lf 3154452497)) (node (lf 135804116164807) (lf 1044957718492545036) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1044909887320424456) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 107214866432024) (lf 990910678565617734) (lf 5838921751)) (node (lf 67623924949035) (lf 1116985074618597416) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 882798991828877354) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 990868890009927692) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 107214866874426) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 7822257256844736544822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1062954528037240892) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 7748479269057321205780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 3211591) (lf 972880885550907442) (lf 756683911430455428)) (node (lf 15637749897) (lf 927827290380009496) (lf 15637749897) (lf 15637749897)) (node (lf 51132995625029) (lf 909801897895477256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896979) (lf 1099005860212703327) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 3277173) (lf 8560181066288524214332) (lf 10805715085)) (node (lf 1466419) (lf 6863008536317934354460) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 882810540257738772) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905775554793) (lf 9002893888271801679880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378251) (lf 981891931620196380) (lf 9003074068540780544074) (lf 1946378251)) (node (lf 1548349) (lf 981884780365135916) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 860290894866645042) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 8560172032700990390284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564827) (lf 1135023667417153620) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 9298140900131284402234) (lf 14698537163) (lf 14698537163)) (node (lf 16577781927) (lf 1044942878508122180) (lf 16577781927) (lf 16577781927)) (node (lf 3227925) (lf 8560181044298291658772) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 972892978165727252) (lf 286725)) (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 1663173) (lf 8265096221399022469198) (lf 1663173) (lf 1663173)) (node (lf 8121032805) (lf 1098986074036666436) (lf 8121032805) (lf 8121032805))) (node (node (lf 92368641532036) (lf 3457353) (lf 8707755013380910923826) (lf 92368641532036)) (node (lf 90068884532267570048622626) (lf 85769423388696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158293) (lf 118756383383560) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 630578718380752904) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3449251) (lf 8560199080687033729084) (lf 3422724115)) (node (lf 12282388627) (lf 7600896313666168111132) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 909808494965243924) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238745) (lf 8707754990291166740488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107127819) (lf 107213658357800) (lf 8560280157574954451026) (lf 6107127819)) (node (lf 68723570860077) (lf 927843783054671916) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 118760075051058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3522847) (lf 846767993437749286) (lf 1597587)) (node (lf 15100813457) (lf 819734300642705424) (lf 15100813457) (lf 15100813457)) (node (lf 15906611341) (lf 9150566961834990714964) (lf 15906611341) (lf 15906611341)) (node (lf 7449960523) (lf 1099000917913403462) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 118760409694264) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 7516553240) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510599237829) (lf 1004393985764278284) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724936101522781798484) (lf 7748299118475156291592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496403) (lf 3539327) (lf 7453376426261984362564) (lf 15944596496403)) (node (lf 16443220117) (lf 9298122869240100470812) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 860285396503117862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 9003056017858387312648) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 119852807585827) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253529727008) (lf 1135023662652096556) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925349) (lf 14967046200) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 9003074034455920082956) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1220741) (lf 3162419) (lf 1062968270456193062) (lf 1220741)) (node (lf 100617059377319) (lf 1008885487811002384) (lf 100617059377319) (lf 100617059377319)) (node (lf 15034073232) (lf 1117015860944175200) (lf 15034073232) (lf 15034073232)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3375457) (lf 1062960569982206008) (lf 10537246853)) (node (lf 131403384971407) (lf 981901273039798296) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 909832137485139980) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 7305712368694143107080) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 963877532305375248) (lf 1098997069488488516) (lf 117108525670533)) (node (lf 3825655833) (lf 963862685005742120) (lf 3825655833) (lf 3825655833)) (node (lf 15101305051) (lf 1044940128051331110) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 6936741460621285212172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719763613) (lf 954870335600754742) (lf 121508719763613) (lf 121508719763613)) (node (lf 5839118407) (lf 819750797209681966) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 891794094777892884) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8560172049193664806954) (lf 13355901063)) (node (lf 31338833174537) (lf 954842293356625936) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410819158163) (lf 105012487716872) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 134154915053663) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 3195245) (lf 1099008059235991608) (lf 13892968591)) (node (lf 368681) (lf 927827290380140572) (lf 368681) (lf 368681)) (node (lf 8191327264458147414166) (lf 1099000914021089292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 7748479262460251439112) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 123158389325848) (lf 8707854103567829532742) (lf 14429905047)) (node (lf 11585104749883086422042) (lf 954858784151683116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832803997) (lf 1004418177033715754) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719037) (lf 7305757406889440149516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 981897981551394894) (lf 778267) (lf 778267)) (node (lf 7046995977) (lf 954863184077553718) (lf 7046995977) (lf 7046995977)) (node (lf 7449927719) (lf 891820491177246788) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 9002857866071852417044) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 9002956945263654748180) (lf 155659)) (node (lf 2214830105) (lf 1117012562409111587) (lf 2214830105) (lf 2214830105)) (node (lf 15906463941) (lf 963883577471844430) (lf 15906463941) (lf 15906463941)) (node (lf 108807751488355205487820840) (lf 909835982755938374) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033271307) (lf 3244363) (lf 8707908135768241799218) (lf 5033271307)) (node (lf 129205167055019) (lf 819747494782369816) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 1044940126038065160) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7453115184498247565320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 8707809062073997606972) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 837755300114546716) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961290) (lf 118760074805268) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284696) (lf 972892977360420872) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361547) (lf 927848736896958504) (lf 1062970472834891868) (lf 10537361547)) (node (lf 8389107741) (lf 1008908577555300396) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 1099000916571226162) (lf 17248821465) (lf 17248821465)) (node (lf 14093889000144529899614) (lf 8560235083095773691916) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 990883183661088806) (lf 1409359877)) (node (lf 417827) (lf 702640709660016656) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 9298167936022699835476) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 118760812568650) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 1098986069003108408) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 1008901980485435416) (lf 7315234829) (lf 7315234829)) (node (lf 119311307415701) (lf 1004400582834143244) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114419) (lf 8707529810309797806088) (lf 16712114419) (lf 16712114419))) (node (node (lf 46731190542357) (lf 123158389325859) (lf 8560181070686570725444) (lf 46731190542357)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 860290894061338662) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 7305577262904345001996) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 7516741676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1135024762163740716) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 127550328922168) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 765693304271880212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 8560090984400371990570) (lf 1006706695)) (node (lf 127005875314855) (lf 6715398548333900709904) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033483997203) (lf 14497079391) (lf 50033483997203) (lf 50033483997203)) (node (lf 13429788193594314358828) (lf 1098993765584724050) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301739535) (lf 3490145) (lf 1044950569250865208) (lf 5301739535)) (node (lf 1071961176664227982) (lf 1008926169741606936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 118760074739724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 8707664918298619166728) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 9003056050843736145988) (lf 1237015)) (node (lf 8120639529) (lf 1134999473395957800) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766869) (lf 1062972118746890278) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 8560090967907697573900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6936696433977169445004) (lf 1116999922186387510) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 8265069182209072152622) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908965) (lf 118760075132988) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 990873288056438804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677795335) (lf 3547567) (lf 8707755008982864412714) (lf 1677795335)) (node (lf 7046897705) (lf 981863891120898064) (lf 7046897705) (lf 7046897705)) (node (lf 133605361344659) (lf 882810539452432392) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584194665) (lf 1062970465587028060) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 3342701) (lf 8117450201319434911804) (lf 1140957193)) (node (lf 925741) (lf 1008892084880769052) (lf 925741) (lf 925741)) (node (lf 123709622509781) (lf 860280997248581652) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 107212853051420) (lf 9003074066341757288518) (lf 31337759285257)) (node (lf 102816351084699) (lf 95665028186156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1004423674591936554) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8117414146134136815628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1008906379606097974) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004413780731969604) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 8117450179329202356244) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1098997066267262996) (lf 1138821)) (node (lf 2214797329) (lf 1117015865977405536) (lf 2214797329) (lf 2214797329)) (node (lf 1941701) (lf 9298140911126400680014) (lf 1941701) (lf 1941701)) (node (lf 1117020816129425576) (lf 122610043633734) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9597722763) (lf 3359055) (lf 118759872757816) (lf 9597722763)) (node (lf 128655344124075) (lf 95660598984728) (lf 128655344124075) (lf 128655344124075)) (node (lf 134704738771155) (lf 1062972116733624328) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329415253) (lf 8559919828922833928200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 3441021) (lf 1062968271932588092) (lf 14161191059)) (node (lf 1089973376620322962) (lf 8265069172313467502620) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 1004423673115541524) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 9002956938666584981512) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1008913530189774888) (lf 1099008065946943596) (lf 14698111123)) (node (lf 139100906021021) (lf 1008919572671741996) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 107758515421240) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1044953870201847820) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 8117414160427787976742) (lf 4630683653)) (node (lf 15302197380) (lf 756683909751963664) (lf 15302197380) (lf 15302197380)) (node (lf 16040714443) (lf 9298140915524447191126) (lf 16040714443) (lf 16040714443)) (node (lf 16846250187) (lf 1044946177043005514) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 990900775847247928) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 1116992771199516696) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206549) (lf 846753702135431180) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 8560036922513145774088) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046451145187346) (lf 878287698908119056) (lf 972892981386952772) (lf 10182981046451145187346)) (node (lf 11437512781245968597014) (lf 1116978477548830748) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057749) (lf 1004411579695415334) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 878301994572759086) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 123152819290156) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 134148203995192) (lf 1990851) (lf 1990851)) (node (lf 1056893) (lf 972870987932844052) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 1044928579018096682) (lf 4765048839)) (node (lf 1035927981531660455) (lf 837748703044780048) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102157552558725185994768402) (lf 666607518017028104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1957999) (lf 122610312216668) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3228003) (lf 127557845188664) (lf 9731956875)) (node (lf 3154485265) (lf 1135030259721961496) (lf 3154485265) (lf 3154485265)) (node (lf 119311441748119) (lf 1004423672578670604) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 945830694041878536) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 4496654360) (lf 972892981521170502) (lf 3691175955)) (node (lf 33539064487979) (lf 8265069178910537269288) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 105014769418282) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 909804095509299212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414155484147122316) (lf 963877535123947578) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575865442498) (lf 1008901981559586862) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007269) (lf 990895278490615868) (lf 2007269) (lf 2007269)) (node (lf 3252619) (lf 7231970434992514236436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 118759201636402) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 1134986279256981520) (lf 11342766217) (lf 11342766217)) (node (lf 8929206032956583854226) (lf 891787499385962504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 1062977068226936936) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 3482023) (lf 7453376421863937851452) (lf 9731956873)) (node (lf 7583637521) (lf 6862972507520915324956) (lf 7583637521) (lf 7583637521)) (node (lf 1117015867454570708) (lf 860290892853379092) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872496543863466164280) (lf 8117450172732132589576) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 1098997069891141706) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 927841584031383596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 7305793435686459179020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826977) (lf 116555749425187) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 9150539925943575281722) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 122610043617348) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 7748524305053594992660) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 8707908119275567382548) (lf 1204359)) (node (lf 6509830161) (lf 1135043453861691459) (lf 6509830161) (lf 6509830161)) (node (lf 1941645) (lf 8265105231896812109908) (lf 1941645) (lf 1941645)) (node (lf 136355080077480) (lf 1062958376529264710) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 11476787339) (lf 3162451) (lf 1098981670956531768) (lf 11476787339)) (node (lf 4094009387) (lf 116553870049304) (lf 4094009387) (lf 4094009387)) (node (lf 121510330785941) (lf 666609717040283660) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 666607515399782408) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 3408255) (lf 9003002003250161090620) (lf 14161240211)) (node (lf 2007219) (lf 954848890426392604) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675210) (lf 1098983322371915796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 8560280116893024223240) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 107214597963820) (lf 9003074085033454960744) (lf 8043618171440365453450)) (node (lf 1564855) (lf 981901273039798316) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 122609103093816) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 8707854071681992327180) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 8707745999584586399782) (lf 13221568645)) (node (lf 56628540137479) (lf 927820693310373904) (lf 56628540137479) (lf 56628540137479)) (node (lf 1843407) (lf 9150593986731289870426) (lf 1843407) (lf 1843407)) (node (lf 1941613) (lf 1098989367538212938) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3244381) (lf 945866977925742648) (lf 10537246859)) (node (lf 61026049777679) (lf 1135009369000722456) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 1004410478438940684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114405) (lf 7231889363602151653384) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 878301992559493136) (lf 9002956971651933814852) (lf 10537312403)) (node (lf 1107989974220161174) (lf 819747494782402600) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492374438441861204) (lf 118758396649510) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019261) (lf 7231871351402665394188) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521223348365) (lf 107214061568046) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674949) (lf 138546787516460) (lf 15369674949) (lf 15369674949)) (node (lf 7852597349) (lf 1004410481660166204) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 8117369114535909539860) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 972880885014036522) (lf 13355786375)) (node (lf 1384489) (lf 8043708236831480463376) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 1004393985495842824) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 129756869156972) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3211625) (lf 1062970465587003448) (lf 11745222795)) (node (lf 7583686697) (lf 756690506821730332) (lf 7583686697) (lf 7583686697)) (node (lf 118211661586583) (lf 1062954524816015372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1062924286098341896) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 113262784528408) (lf 1044953874094161990) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 1134999473396514856) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16980386013) (lf 1004410480452206634) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 1044912086343680012) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 1116999922454822970) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 837769593765707830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 1062972120223285308) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 972880883537641492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79174032212100) (lf 3227975) (lf 972885283597484082) (lf 79174032212100)) (node (lf 127554691580040) (lf 954848888546885656) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 1004413776705437704) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 1099008059235991647) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715081) (lf 3309941) (lf 8707755018878469062716) (lf 10805715081)) (node (lf 11289668611578869858322) (lf 8043600157037493141532) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136354476007638) (lf 882786897200971796) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554777) (lf 7453376393276635529224) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 990910679370924114) (lf 3959660571)) (node (lf 4094124077) (lf 1008906378532012076) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 1004406082942500914) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 8707745985290935238668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 15772377291) (lf 1008908578629353530) (lf 15772377291) (lf 15772377291)) (node (lf 15503777959) (lf 1044942872669577284) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 8707754996888236507156) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p35986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f606d807c903f207c0f64831920e20c2459c8d11165214e4838852a54f1a9443b88fea54b200447f52a38bfa17d438643df80d217fc1ef52a18e521c8c18b529f81c6037c014529d803616ac11b529b8b62008412c52998ae21f0c2c252978f8614e40978eeb245a4a3a803d007090e120c7f65007a00e123c89b5295807a49cc949c5a5046d4a462fa9237002a096a947c21307024a360bf81aea273121c89c528b891e121c89d48ad8336035c10541dd8f7615d4942844b116e22e448e8915118e22b42c281dd099d4a2646981af103721bc40d5287a50e28cc1778a36a50f0bb417c8b4aa50b0624390844b0a214a0e39483748b1315c42c443c3807e0f0a940c8cb120b241c4824eeb8ae2085429c8584951f0d3c1a88349151d3a567758e95035206ac7414e959d56069474a46178bea185a775cea11d12069c77552498bb249228c4d01d229612148c44ab78f261e6c3bb4a95956e2a5293fc3b907661302588cb9316220dfc57951119fce444424290f4957b2af41bf8aa8a4fb0edc31d85b897270e2c1c08b9286ef0e741bb4b55807a017403e483b90c620ea55bc34d068e2d5254acab7068a2a5293dc11708ed49e69379272a4ef15f42bc84faa4eb0c5c014828d03320de2939c05d04b549c62bd857d08e149be2fe85f90f590c061178300a4db121477a4bf796420e045fb44758772045c23a526b8e520dda934c3b908e91f9e46287e6a4cf263c1a6895ea4cb16e43158778a4c70ed42f983daa4c317d412b525f84460e5c2b5925c86f30e741bc525d832207527a4c63b014a0a6a167c3a1059d3d1e7a48f4705463dca7a4c2ad053e3d22831c2ab20c5496e16592598cce198c2dc428b845a02341455257a4ae450c1f2912aa4af0f9c1f1915ea4ab3d6c0b78f32a4a71e6c3c88712a4a300d4926524f845a0254145524d8b8a0ef243bc8c510ed20064628800a4970eac0d391f7243e21e4401c863100549260258236a48f3c4479184831ded49162d685af0e69490e17e9241824a0caa8d8c5ff236148fe3db83a68b0f15c43df858691bf170c46f523d8fc61fea91dd2290f8a1eb2423c09505111f8e48688468fc315c445588af0fc61f8446388990b0e077c2195239824211e291bc5cf046d48d61da806301ce0f7a919c043046d48c62be91b500520634105483f923a20fa917c5710b0e06b4916c8c92457245440a52298e4a1c8c2dc52278302144a912c86b119f234446752238082044401452218af215742c941d98d721dea0ebc1d703de0762908c5a32422193290fc48f020e04ea902c0a10b6216b414e819500511f9648787e48e2b1c5490247cfa4323b6238ac7cf1db2176490c47118e2a1e4c388521d880e429a90dc8ab123a201290cc3e7214d222e3a3864c8f9f1f3c2ec888aa42f16ac2d283daa427168c908c8e5121a2352903c66f0c9141de3a3848d0d4d23a6075807e8faf188c32447cfa40e16ac01e80290bb2429c2eb90db0b7648447ad8035242e1f3c1d591f7077a3f34241811721951f3e2e990d90b5600f4014810321b616ec2d3887110e61f3c3eb884711d2484c18c9077045e19ec18183550536415431282a90c91484e2e990d921b6425c90987490c95485e2e992158cde4362909d0970ba60ab486c5211a40e00f48fc520f819206dc0df820aa41b0f84853520b90e6482648088e8a40f017c85a83e10bb2429a8ffc7490d4d222e44590a68fb31f6447e86a6a3f71bb40b3833e9117222c8ff90c0911748148fd920710e21f3c44583ab0b4a0224012801d07c242d41ed842b07ee188c2e990d8a3f700d401891faa40f481c2eb90daa40f0eac2dd83bd08f647dc24484831f9a43548659209240e42d28fdced923f63d6a904c0250b52008c23b819b08ea169400e80171b4a369c1ed84df01c2082c0e1814ca40f0f84902c5cf21ad480e445890d10e148060778ed8a3ff1694012801d0b9e435c1f090b5086a0f6a8fec01d002e01fa8fdc01d002e47e607d807ea3ef171c01b848f077947d62438109027547ce376816709d147c610a81ed0b0a207448e88c6a3df0ec433c810908b51ffe47887fea3db222c48687e8a3d71bf438187aca3d3069c05c51e782aa1b448f2c17723c71be48f0c80d11a224228efc1530da60cdc37c91dd90a2247448151db8e4e148a043c09b0191021604380150109476630a91d78e021c243d6464f80ca096a325c64f0b2e192a8eac6230c99474e7e183251fa93f0619283191f8146fe0038005237d044608981110415472615191c8a3a3211c48688f8859b0e8416651cf953a2a5c3c0c57f0cd210f23bfc77f0f221e028dfc67b060120ce8df8832a39b2434445487b8f9e21ea8e5c90d1065472600380030c4a0a2246fc7490c99228e3ec88a28fa71f4c46f484b8fb2212a43ec7d310f9471e4478901114120ae415890f109147163ee8838a38719348e0c88b237f243447251bd921e20aa449c5cf0bb2174c8a642c987420b223eec7dd112546ee25791b89053243441451b987660f0a8dbc8cd0fef23dc3fb51b582c2059401451b382c6057c01451b180d2096a8d7c07900f600a28d6c2c30529418e15782a120c546ae0f881f903a946a60f981fb03a9469e244847d21a546961f083e71e0524f649e89bf05c2253249ec2e305f224f28d1c06100ca082a8d0c221074d) (ReplayFast.packedGroup 6 0x6441bc537380e64c3a0a3c567028e050401453718f7e191438d852d0ea94dbe12382d0a68705749a1536d81364dae3188298a6d31c840c4885906c94d9e2b5877c9233158c112925c8c3f4d040ce891906f1187630e85a50c3d4d960718251059d4d8e22f84e8a68f19a49a3536180e605da9afc63905354d7638d8754a6b7203442a5359807601fa9abc89b119905060c6814103a14d5629b821b26a14d4e0b384eaa6a34acc8f88752a69f11e4261520f8f6a483a9a6d29f059d4d2e1dc83b70a414d263ce82cea68f039c16753458322074a9a1c6db06694d06200819b0a494b9e9738898a67f1e4c3ca9336a67b20243fc481b90361d4a99dc04101914ce642c87df06c6053c17e833ea66b091c16582c90f464cd299bc247059e4cd61008340a66717fc03483dca45f039c91753318fe621e2997c669088d4cb603682390c0609fa995c7a10ef94ca601d907700514c9e2fd83dca5871c9c9614179842a04bc0bc8eeaa64b12e48dc53238326152c0ea491985320a5431d8918a64322bc465531f9172232298ec81910d54c6e4559319918e1622188c251062200a298bc05d00514c560c6818f235d4c4e0609230a5e705fc9795311831a063c01452f387124bca987c15302ed4c362c48179a55205e2985c7930f361df2984c7f311dd4c1e3e387290ef94c1637287aca607197c218530190d6233c2c452ff8fba208297ec035016d4bee02f807ea5f305fc1c081b0a5ef1ed495952f58f3a0de2979c71d06c94bc63188296a5df17548dc52ed91fa219a975c8630a21221e44388cca5d3235c973c8af09a14b9606581e525794b8e10f807325c316249548176828f031c0a381d0a5bf0b2416786630535496e1d3925b02ed4b768d98340a5b7035421952d98e66149a96bc3c725ab1b6c969c15d09a10c563968195062a0dea48cc19d0a49206e40d8918a5a30624967c72106c94b36188833aa5970a641bd52c982aa05da963c1930a494b1632c84308a27060429a871b0a254b0e1fe8524a58306743998524a57f04bc0d752bd86ca0a0416652bb81b60b3295cc6530d861dda95bd22d0361186e2e5861aa50b19641e38432a4b72034435524d878e0faa925c1810e36112c288522f8cd20b32913c8a310e9487e38d8510a41f4acc3aa91f191fa23228f4c877104120ee41d8822a3bf2354463507780b2016c1054fc18fb6208254ac1ed11b12a3e47885a2918b1c6c46249278f6a14ec9594925810e032406f82c890bf217c46949238ea6170c3aa4815842a2052490c041241d247e2b891f083bb1b440ee491d8742496a48dc215245d245680391468b0b1eec2c24913806647a2487c34b23bd24362e190769117170c44548ad8af622b2483c573250924065478a9491ef0eac92648d1806e492a423c629108d23162b99226917700dc90f41d98f8a0762437c3231f810bfe11782fe850f08b41434289845a0a221fdc3af07f509161158244848308ac12042438456090a1fbc3af07ed0c0e1178302877b0eac1de4459876211621e8c3ad07a111561d8845488bb0ec422e44578762115a289c5730a2510c62bb84308a1f15cc287481190de2042436c86f10d9217e437885e90af21bc42b480f90de203a0f6c8d103d920664688818913b234444e486391a222ea406c8d11019004e43180128fe7218c3f9484f90c6213a3edc8c50fb51fc646287f0914b231445248f591ee23d244dc8f71135221e47b8886908323dc42048a9920e22a2457c907115d22164838884821f245408748fd922a244a45cc915117120f648a883c91ab247446a47df923a1f7a45bc91d116d22ae48e88aa912f247444b4859923a2162428c91d10a123c647888fc918323c4460486191e221820c5c901031522fe48088be911f240444747ed92021fb2422c90f1089209648688248f9b24343e6489f921a227a3c7c9230f1d2376493878e91b7247c3c748d9924a1e3a46bc9210f1d235648d878e8b4723642d1482791ae168a412c8d50b45208e46e85a29043236c2d141ed904a07b240ec82303d9204641381ec8ff320840f647df903a07b20c5c8110315043e3fc810e80271f7c00947db8fb6004a3eac7d500251f463e880128f9b1f3400952b5886a1012288c5730a21133e2ba84ce899b15d426644d18aea1342219c57708650fd61d783f487f30ebc1fc43f3875e0fca22dc3b108b54ace2b885848b0715c42c152b184424a6294ac27725294a4613c9290a5070e7494143c387660f0a8edc57b23b52d5613b8b54a4d70e74935525f818a497a93dc3b924f5493e314924ea4731a3491c51f7875647da910c2252441485e02f9216a55f17348dd42cb87420b2a168c3a105a110f62bf843c8a3f15ec28f4405876e101219ec39f06790d061cf834086870e7c1a14471877211c21bdc39d06f50dd61ce837486e70e741b951ad813e46b223cc3b908f111ce1dc847287bb0ed41ee44ed8afa13b2275c57d09d513a62be84e886770e7c19d433f873e0cfa1edc3b507b50f5e1da83d687b30ed41ec4477877211da272c57d09c9139e2be84e68b2715e42c945278af6149a291c57b0a4514862bd85208a4b15ec29243df876a0f7a956c5d3246549c61dc9270a3e715f48f951fb873e47ea40ac5710b0a232448a881502fe47c40d880cb01520402955c1752553232c404c9071011)) (q (ReplayFast.packedGroup 6 0x2dcc2b48ae095674ab41d18cf71b9200dc2478679021233dc12a839f07420adc5598c6b02de4fd45564ab38d221e641cf87a7074209f43868ddb0de22acc5e44e1d9bc2171c706c3191b76379e1d18d949bc30c7c6b0c3191bc20e8c6da46498c4a192266fc3bd198f482c3244cc189060ef2654c87723ed32662e48614992701440b78076991f121c33c91fe98f71bc43524c7581f60212628c6770d492af6312888a91cf023c28283f884af125c3894255a4c22af412a825711ce3364a08802d191d239e55e941104aa095c55e91f911ce00b466048e7957a095412b8ca90bb231448fc8c750776239c015820703ea0404a0b866f193223849048d610c4631ea473c255157a50444738c93082e32a66548031005a32ea654cc6f006a3142649ccdf005a324a473c419157a504493088e700624a4c64748e7957a504493091f911cd095612a82579c3a095a473cde71bf9095e4738abd0832095a473d261083237f212ac2551c3a498455e94212822239c6fe8c8f1cee336402585d901de0abc20a84071cd638dc311808f01661fcc477888b1cf646e42568e5891cf2af410381f52822040470688e70c4a188c654866f18f532a66549401198d31ee55e9411055e29240778c6f080e31ea706cabd23f2387c1f28c9291cf239c6b0c5bd157a50448fc8cc10cde0abc3244c998b7a17848dc8c990cde183a473cabd2822097c8fc88ed11ce1fc43e982570096176466094230b7a19bc1578d610bc2183c64c91b89ac32af48fc8c751ac203bca0080b3011e383264cc3e5193212b4642542391da1fc447291cb011a0aa414482e10165508670e92612842105c6fe5421882e5082660cc5107ca3302a10c2571579379e63783e51bcd095612a8abc9c3b2af4a088e1ca82f09bc6334e1d957a49848fc8e1d282e323a70ed261157a47e41f383e31c39498655e839f074209e4930541f8b9612b48dc541d868e28eaa0dc39f07422a5c1a38b60a8331c1c30a483b8c5220ec9274257a3f2379ca0883e518dd09561cf83a104aa005412b5293a82247e4a0b4257873e0e849498256a82f0f841f38c74a82b005411b5413873a0e7c1d08d51852e354414a541184ee4f62a07c0fb26b150360aa938d281747840ba540991e21a9264ccc990de2319aa02c08d016550061ce83a1053b18ec052829ca7fb22cc46c53f18aee03540f64a278692289a957c7a103fa12542538522a3f30e7c1d091bf8bfe01a412e4d518b5a007412e4d4b89a6351e02f83dc9a63025431483f89a5f023c05b4d2b8b1613e2693c775039a0e6a692c05f23f133a621281d099471a1c3654c5b873a0e7c090868d062d2f8602492ae957b2af46518043246e09f462d8d2b074634bc18c8323064a4ff46938ce91aa200bca024abd99464ffc6928d2b073a1e641cf87a71a8e34c46748329063a0c8c6a8870d1a4e34bc378835717c20d1c55e4d319a5634c419283a31a5d34c66a38d2b0f321e9c6a8870d0b7e1bc469882331946010c69583a127e20e8c69783191a4e19ec9fb86a511f21f8c8df8ab3868e2aa416a8ab29a63354465193ff1a4a34ac3d0879924924ab46988d4b006e123c9fb8d27063234bc3bc82a70e922f029ffc39d07424fa29fec5cf064a5002651cca327fa0c8c6748033064a354418c8d271a564ffc6a385bf27ee11ec2478d31280f012ca01c5d923714ffe9fe8ca3064633a401983251aa20c646938d2b0b9e500c9ff93f6a80b4fdca01c3251aa2171c2e18d31082e352aa00cd51064633a49ffc47b091e34c402591b8a7fb34bc1d18d2aa7f70d1c5c153f9873a0e8497853f78cf6041c9fa8301109a1f8c40088f902720d4435253f586920d1c09c92a50d494fc623d93f0a7e716f490353f1891e46e469853ef91164c2405b53ed811a02da145c3570c4a0a2a992c04926494fae2e691b8a7d3026c14a53e789a611d29f2c4d327c717cc1ee53e18baa12b41e153258baa4c929efc04923714f762ea83c2a7b71a1c93d53d9873e0e8402e8254a7af1c7446a53d590a221929e9c5af07b611b427643678e4206241b353d18e3a1d52361c6b10d864962981c0d526054f3e062822303a91e1606788b11156226c46384330f0a4ee29e6c19d0e66148a9a8c7b526a14f2e3e4870ea793035c06c8028a78f1f249df53c582fe4f0e38e8362a7831ed429692b2a77f08942c953bd8f9215642c953bb8422231c46687df0fee068c07853b9843e16229dbc6db02ba0cda9dac53b03614ece0aa86d1099d4ec610d93af8b124e949d6c85711a54eae8d98029060e0cfa9d4c5a72465077629581dca447026c91153a788822e5a95bc215030214bc95b92b2a7130d2c9c451cf88820f6a3f0d1cf154229e454c8aa7155619641e392d70a761f829d2c34b02a61b4c19b53a3954a2edc5bf8609121d4e860d481ab1e654e7e87c90ed07c244529ced39d176a14bc57a539d8a5a14ec576539b9e92149c0508197053616d4014539980ba4e5e01e8082a41b435c90690b4a72b059c27653938a5a2a2a9c8c71b241d4e3e10d8176a71b1b4437a538b82a605545bd538982a64df29c3c11f0236082a9c2c03f01054e0e0a481cea4bb075492e818f05354e0602e92730b5a0a6c00b8082a6ff005c00e8082a6fb1eec970c21b25c14dee02180c8a6f306441c981cea6ef0e740c8820aa6eb) (q (ReplayFast.packedGroup 6 0xabc663546d8c4638c2663c1590c0a12d423d8e5d0b7a3144a368e2b1bde0ec43378cc724a151b60ac8605095612d423d8e5d1bee19bca125465a41202dc32681a10e6e15b2a31c5e300a209ac121527786520c8c3bc4ced8da62352660c6310535314624f9434984f1e5c2bc857d0f4a309c27c870a984f0ef423d92771bee39a46608e448c0b056430284151a020f8472e460582b23974682945d18b210541f38d0082b33974a3a81591a2e34243028d01184e3414616d45d07ce3162613c3e11a012c862be857f0bc6178467683df1a09283e5078c268c0b348c72e86051a25283e616852f164118162df856f1a1a19e423f8a0f1a0a17843024a0f8afa15fc1eb85db0c0b004420b86231a3915be2be857b092a518a0acd475290e3144a36860525d2515c72e87970f4a1c2c2b7857b1cd239142828a0f291e0562302d48728ea3144a3694571cba51cca328e690b7e391433c847b1cba1814008948f8c46105c73154659cd21e7c3cb857b1c8a11fc28284170eee51947315449a89239a2a39c6ef0af215f425784f6a8db38c4974c4af2895114e22983cb0f993146a3a947318a11d162bc857d28d9004628283af11ce22443ee88a31042004422d473b8afa15fc2f185e10bbf34d41ef8dea82b311fc28286790b7e0ebc47388910fba23c445188210d3e115422d85dd0bbe178439d874502b24ba2628cdf70f4a51d43cb870b290e39747348c5128931bc46d352a78afa15fc6a083df1c2d167e01a85c10af215ec2cf85e30bc25234953848909760ef46138c2d10ea14b4a2452a7806a50d423d92a6a91b15f42bf8d5507be389a628cc511cd150e62be857b2871314601a85c10af215ec24483bd10ea23c462884bb184e30b429686a898a312242e0857d0af6045c6288478a90f521c724946f1cad521ea3a94871cba39d4a48948f1bf616fc23d83bd10ea23c4438867929321bbc34f87371c6a52241d780a90852523441286210ba61952a4cd475290e523c22484bb292f15e4a4ac57d09fd524ea2e8e1aa92300d46fd948f895e395aa46c22f29170c746c554898afa15fc2f185e128fb35141ef8e1aa8eb51d4194947ca90f512c72b548588fa520ea258df6a8ff18c432a547da896344aa3ac3291a2e3424a3e947f113e11ec18f8cf328ea3434a40c4971a2551fe04787e9064a33ec0d580b7006a34042568d12a8fb0ca419282ab19f551d62828e0ca89b1d3415891d49cbb51d4a268e5d28f715e42be86c109fd51e6379890511ad51de0d4813a95a719e456991f4964b141458a83c7164951d672e94738f2e15e42be87a5288951c694086f8a54f4a9c1de546f893250d2a36c6ef09fd51ae90188f6a8d3188c45088a3111e21d41fc800311ed519e02887cca8cb1d1c614546388e649c400c85a9237151862509432a8bf175425693dea8bb15f42bf942ca8b71f6443a5459820e04e2a2bc4a32869515624a83c2957b0aa455e54538b6611e2a28c5790af62c8c614852f185d2f4e61882e317a5513e2bd857f1c3b029431d8404899700dc70e91f68993132c264842f085a2a52a26ce5d289715e42be84f881a7034406987cca89323c434f4a7f8af215ec53f52a58afa15eca174ad78afa15ec2bf83d707b216b400e840495a74a943534ac9867e0d041848ac7849e16e2541ca83158e2b3c29d8ad2958f14bc29a8ad694ff2b1c564852f14fd511e1cc877aa88b1c3427f4e1d9c3a21e2a21c3290eed510608486791f8150fe0758446a87b0174041543b856e090aa1cc11708f150de47888e2a86b15f42bd943099bb50ac66e54338d0e49c2a18c11708e550be1dc9238a85b017c1ec542b8afa15fc1f08cc507ce0f6402f8c54a77f1f1c2b193bea8530f9437c4b1b8a5a2c6aa13c733033a0de2a12c62319bf171466f467f8cfe1c7418154238ae214dc34c858525021bd29c9c39524d52a0e54193931509508625083c2a47b041c33d8139247a0c0aa0bd387092e49a2a08c05704854fd62d0845aa7e304ec3ff87eea5273834426c8a510994986393851ea3ff1d2c59151f9811e02ca8e1c1930a4d39ee28086e109f10fde047862307ed323e64781a511fe20048fa4e6b87ca458270fd1bd0fa1229e4538e1d900604e26d0c6ed2729349e047862323860fda48cc39712312f763de83a71b421bd25e1c39d1a4d0a0e1ce839f07422f745e1828316f13836086868108b537869f888d89b934ffc6ad4db18c4a19326d0c86d12152ff65fe8c010a5e2c4a6b0c8f111d5213e181884f10452e561c78b94812304ec3ff887507790156115809100aa004a67bc11702992f8e2d986ca95fb0e741cf8be3071e2bf2630c50508b52e4e0838037027248f41804ab395660c7470e8c5b063237845c98d9519ea36846308d909727378418c8ab3063a387462d8b93074636ea5c9cb93074633da5c9cb931ac2318465a4d61a7fe35846b2c3a31ab135860848679091e00dc12a82a3056e4fd4654c39f07422d82630cc8f195223fa5c9c3a31b912ace18f8d611c1a2acc6d8831907463772559ce1d156632c418c83a319692ace9fc869118b60e743cc87a7255a0c7418c8ab319de35946ab8d59006e123c0848e1f23ea04e40b78c6104fa1c346b886f11725387e3ff887523ed2ace3488255073a0e845598cf51b22123c14f82b716ce2d8c26183830702) (ReplayFast.packedGroup 6 0x398e2f182429c8315fc06e820a9c7b08640ba4e23a72a059c24b84ea92c7258c2dc4a238426087410c8a229aef22fc4504d6b8a7240426b3c6610b71355604d829a9a9f1e543ce87769a831f143854d3d86ee07e419d4d3b8d821c4269bc17b03f64af25fcc04b27d61c325c5cb8b05de2fe2696c215035d34a610a81b099f7084c97c4cf385de0be45234cf1819e034c3f480b298a31eec9c64c318cf60c02592c7bb04364c6c9d940078bbe07dc0ff860318a230c4a308cf119a639140038125082a074430180071cae069c2be857b0afe101c5928e3099e310646184c6182123182671c89f08b132869ef89f698a33374618cc310022177c6288ca099bb12b4a254ccd9156240a653c7bb256d00462ef8ccd0c0600440038419194d00462ef8011199913ee28293f511cd004666e8d3d09f635045f48ce3095a129c6aa8d450b7e19e420c8ca7080e105c69d8d4f0c460042671d44b1a8133766a085df0ade33361f08d3499430f946394c3187c2177a27dcc310c06328423d8ccd09f637da666c47b091e13ec7344ca1994211ec2ef94331a7a175c62183e519053286618847b090a520a628c5d7188700f413b82369863310c23d85a924e2175420a8c30988711ec1e185df08f60f94a258c88986330c473a84871c9130c624684811ca12ff62408e449643073c3bc856c89f71e5c2bc857d0f4a1c3427d4a1f88f6501a2efca1f0b82177c02585bb2372287c2df948d0b8233342ef4a1f98622c84301802b17fa05bc50f4bfd98a232841d98cdd291a310c23d860300562ff46188b21005e04e440088ff0d4a1bc450f4cdd99423144666c4ad254d32866188b2107ce177a628c5790afa13e495345df8afa15fc2ef4c21892e50ca5fec109020e31445fe868d184131462be857b0206042423c8bfc986351746184c438afa15ec33c867b17fa48e46104c319a6e30b602e8277272d309e24386a4984315f42bf8d8507be34a25f4cbe90bc2178c9534bfd8afa15fc69e83df1c252fa63cb85790afa1e9430194450af215f427f86c109f12c862be857f18f20f7c62f4a1f8afa15fc6ce83df1a59280e04d829893ef39740038ca113ee1064680469fa86e183a015c02b083a1a7a39dc3e11bed1a7e01580071942397410287970f4a32cc34f8341194e0ca43868ce70de21cec25a942b197d1cee1948ce718a23334023873b17d20cbc18e8cae8e77120ca018cbe8d3f15fc2be83df198a32cc34f8ce31cba1e5c3d2826f0cde1cec13b83290e1a339c3788b5c8e770f9462a469f99ba108465f402b8f3e1e5c39d869f28861a7c39d802b0652287c7408e750e9a280a50fca1f0e8e1d2c9984a1f9ce21d241918dd880571a7c39d87971cba1e94194870d005619bc7408db30de20bbc5e0402b96421ea410485790af62efc6218c49189a00ac295944905aa30c4a3784af17b6287ca2782cc964339c473a8dab0cde1bc4626402b80562ce250fc4290e8a03145fe47459c7a1414726469f9a2e1cec68e869f1a461d1c3cf87970eee001c6508745143e14bc59080c51a3a39745fec66f177e0bb453b4b219a3a39743378b38943f347472e857b109f19bc62147459a3a39742bc866f189105660ac8b388d3f397439d8d1d0b7a345c590879f0f2e15e40fb81ff0af60c7c1928cf306ee074c67d877d045e1d3434f8bfd1a1a0d5c1d8868119e2513c6848623055a484239dc007083e337420b8cbe8d3f5204a194009821a1a044274007800e102c004459f835602da004ce5d0012001c4fb84071a01002661080070812101c72e85bd289e1d140048d6f1abe0eac6b5946f1ace11f4928887511e2167c33c84b68b3f513c1948d76896f1d1c34f4009880e397400484b70cee50e47208e22896f00243a284071cba16f43cf87970f4a0ca43bb870b096e1cec2cf94888e77398c72b44b78c4a0aa411685bd0e7637ec7058747143e4842004c2a9045a101c72e85bd289e51bc7208c27185a37cc1d884b711ca0022616ce5d080e51bc7208c270b7a30b473183291ca21a0418e8d8e984f309c72e4e63806a0eac31282a9045a209c41292110fda21c49f6853d24a13906312822d0b7a398c1d58e4129123924241867923d24942731c625055208b42de8df30e76481c6fd4745880e1d14731520787621d1c33c92109cc7513c7118d6b1bee395c720c3ab09122af490592509c470ca47344c2d865239d2610ce5d000e347456b8e2307c2398c9748e0493ef30b41f08d048c0b21e43f99404896f189441286810cf2360c1908e0a82b3310c015c52f189100267028d5f0c4a481a003c1590c0a27dc20d8e5d006a00ac6288e41000e10546f94007882a16f401a80090006001c2be8def0e76188c33782af240e23948e6882507f219e4228844d1c1612dc6104e419c0a12d4a0149f782b218144fb8e411cc65196255944aa6630c8c6ef4e4188360562715c3bd266202da501c3231bc927de3028e5d13ee280c31185bd0af215fc157920711da1fc4a1f91f8998f112c5d94c278bc61784194948c94070ca472049f79cba05643028c51198e0abc4fb8e2b0cde10546f78483174527de72e85bd18a2519420a8623011e0ebc3488e5d0b7a15f46138df30e7619e4337920711ca473441283f913ee112c50154658c46023c2bc857b10f221cc3f99464998f056430284ab28da)))) (q (q (ReplayFast.packedGroup 6 0xbbca8055098aa61dda5a8c2ef16a153b60ce837a96a30b9c16a8b5084b301a412c51e38da6478c9b954d981be53b2980c7bd04324c028d2c21929e93c268478c2a94a31e743ca94d8946f3c6c8d28ef4912707ec44982c885d33c2479383e11df9062e0c587d485a70ba451b82d314a10ba616b82e916a1541e03384d907b9541616a8bd6aa070bb416a8a50aa030bb41738a36a9c71e743ca94e2a9ff1ec4a7ec6d302a62a52a7dc05d00b60d0aa7cc7bb167b086c2c442df967a0b7c17b8a38a9a7020c3d587a9003a41dca6994b4967b28cc1728b3ca9e310e403483daa9a70dac96f54b9944a0b9454b53d585c62a5a441c3c7249a13444558882a6034e949ea83a6a5730d2454c507b85c62dc26d7c7950f461afc309870c910f221c2c44ced888a2dfa468c7b92971224e1b580a125bd0f7e1b5829a86a70f7ca69889306a62d4a2ddc21926010d4e2e785d70bb20df43ca87a304660c8c18c8b4b0e1a2ef43de835321ca36bc8558fd120f616ec1d38219154d16ee01b848f1746041c33d87bd0b761e743ca865710ca0ef495c8871177e1f8c39c8ced06010f7e44994d316a653c407585cf0bae1e8c3ca870d0ce217641be823306460c64a6883df11a20d44a7b48d1a1ca42ac7e8907b1ebe00dc24788d124a2437443c87f3081247e486243dfa9ca19a43d187950e1a53441ef94f785ea2a321efc35107be03ec76e43dfa1563f440b694f729e60cf48fd83df07c642e2a7bc6d329eb1be4485886d074d53ce17a8b3ea9e308cca6154ef844251c2a76c09b059153ae9558588a9d30f1c26854e785f22892a72c2e305ea2cf2a71c55f0eed423e110930091272d4ca69889286a70d4c55348938b9e175c8cf88930b76438c1918319203e423c01b93f7891e4fdaa70c2f91481534ea6982330f2a173c2eb87a30e1a2ef4a6fc60d169553761008100a9b70f941f39130a44b4ac491291a0a6031f0c98091a0a9b3156c3bb54d789ea111aa69c5cf0bae1e543d1870d29a5535620e8776a9a708cc30494d185ea2d32a67c6f1232d533617c8a4aa9970b945b854c580460322a26c5650eed4c5e17182f9147134f617c8a4c96bf4e1c23c4b5396be4c5ca2682a3055a0abc3ca85a70f3a1e8c2eb85cf0e1a426c7b890611aaa026c14c82c520720984177823329560d245a983051a7951365af944d262d51c6a388588a977091c1a0544d8f2a1e743d185d70b9e1de438694bb177e2ef4a6585cf21360d3ca2654bba98a175c2e794bb29971d241d190e4a97752eca62c233298952ee2eb85cf0bb216a432082f922461d1c88d841d1ee21024883808f21e200d4a5d91f90fd21fcc8e6887907f24944281847b090649ec88654c9919e160a05cc6d30df102d605c80030169531e02f9262a98b0bd45a754c385f20bd451954c181b652fe11180c5020152f60c88376a977448c8788fe30e8e00dc8fb911b10f2107420487f31ee247e4883531796be4c5c2e783a321c552e636986750df2241447954b7883a0402a5ac0db0591527e46688f50ce94c5e2e7912096bf175c98b949f0f3a1e543bc82330c061e8c3ca870d0cde2d7c1378b5d204f0d445494b5f85460ab4157866f213e3d448289287204e09945af8747083a4262a4fc5d7293d52ce1a88aa6a95f0b845b7549f8cde1e5430187a30e1a2ef4337860d289b08cc5a553178bae4c5c11994af053e1e743ca877905de527c137944d250e4162a58d0ad07ce3b7aa57c6030f461e543869125213a1bc41378233295552b616a8bd8a9570bbc5ae531784664c5aa46c2c50cd54c5e30187a30f2a175c386879d0ef252aca569317289a52345a5544d84ca09bc81953178bae180c3d187950e1a52ac3ce87790b564a1c1bc8199032a513413782711dbe00f498b54ada82e0bd45a78383168152ae892909d0de209bc5a654a985c62b82a53c1ef03f60402a52c223039d528e0aa92e0a89b2d3c1c18b4103225132a50c05f07b5527e1c68b5ea93b19ec0838302a93719a49055499888219aaa48c4392415523e3a38bbea50f169c2d29286a91b18245a6548987ce3dfaa43c13b001e02daa41c223020152060838c30a89b2d3c1c78adca82f2efc1c18b90a50f0b1412c801d05310ec6062928680130ec40044ad3890e2b4a610cc21282d4ef627a93bc90770ebc41d530d84364c3263dc5bf18f5508e2e2944c896f170c25b4c9384ce324a9ecc7b12845323e2e18c8ea72314b49c853b5842a4ed29aac7b526a94dce10b93728c3f1ccc30f5279a7b249e2938c5ef24e131862408c60a8eb00d41de54738b8a4752145c2a705154ae62b292b8a49714cc92545858ae21612a24c2a9289150de13d9436a3d3058c8f44e238dda388aa10c5d528414f161c493c4a7cf12649f35323844a4c8a493c215124d4b0e2a992c2a4a30eac9284847845a211a8d0c7c323414f4e01e93d2a8db049401553db894a4f6aa24c08d0c4a0a22a21d2df05294d4e3769352a86f172c3838616a85717bc2f887aca7db15449f654038da60cd29fac09b012e0b329f6c45f27294f4e13e9236a72b064c2915331807e01fa98dc5b10b561852974c72b25d14be603383d8a5d3064c23585550a454af600f816127a54a9e3198404a4e318ac2e485b8a473159c2aa8476a41717dc1ed520780c6082a8f4c24d06813a0611180d90415) (ReplayFast.packedGroup 6 0x4fec5c1953f0c12555c1be86f70c7e1a443a495d4abc356fcae085b92a9a182418983b9076a26946d0899eabbf091caec816729420d0cae28da0aba7091cae955dd848e545aaedc6d302a60d4410c88cb118e234c4048853120a2354436817502ee0cdc19a8313074e04a402883591cc620ac18155d9848e09faaebc239296957563bc8b84aba70c2419e55d185f2290aadac2f92b69573e230816589d213940b283daab9b0ee41da84e4ab9701b413f53fb86a24feaae4cb111aaa520aae3c309060a496401292deab8b0ee434685b8a65b4ec49c4932d0171570e4ac85b8ab8326cc2dc55bf934216e2ad9c9ab0b7153de184833e913b22749424313869202e212cc35305e60c4c12c460d8a8e147a12cc6670c322a9c4d89259088a2d2c1a680750f462edc3e192e1029e054c0aa8b811756096427686870c190c4e179844505ea0c4a1d8c7950f461abc3864313a9ee0d4c33386190f2a1e8c5a495b32b7e2d3418986ad0e190c4ea7b8b492b7e2d341a995b305e62d141d894f3062613e4ade431382ce09646d0868d23f5096633186670cd21e8c12c83db296a0d0c00e8313053556fe10c9547119624143ce87950cae537c1a895432b421bdc31f87492b7d1bee36d815d0f3a1e8c45788530df556fe1be86910ef22d3aabdc21b2b1255ec46552ab843604bc9558eeaab7b1e543d195bc87632d2c10c87c105e6036c1a3815325c253ac036812f15ba088c1d88100ab7b1abc3874b2582aa2c949c6848729d556ee39081890a2156e636888ab12061be2adbcda10772118492c54df8c12537a37dc4cf2686112417e868e8def1bec3c186f6ab6b24ec2dc55b3930e49628aac5651a9d3bfe77f915507ce449aad8c5530a4956be41d82c0a513085429c9288ab5b027c14c55ab8436054cac255a981aa4b9e0ae92e6ab4f0e3484755a5871a0d4491f55a3871a56861a885baa5cf0f1c36d92e6ab3f0a6404f8100ab3b1ed4970559b892a13b2accc38f15dd565e1be959590d20e9aac9c21b27b21a643c49354ab2304bc0d9558f86a216ec1be8383071e2d8c570819106ee0bf4182955916c1155e2ab92c6ab1b01ccab5558ba8161bd2ac4c7bb0b114a269449298ab0f008c00f80e8ab0b4aac94c5583860a47eaac0c3e11e9955fea6c92deaafb2e049c48bbcaaf7054c404890502ee09c405c522da45a4acaa51cbb9175a1efca5148d18c122342abcc7950f461c32abbc7b50a6e4aca306c34d04321e543d18bb70f8616eca96814f03c6054c0aa8b81175636849a9870d08922edc2c488c7116e232c482837d0f3a1e543d18bbd0a023aec30686fb08be1deca388bb3177e1e243a58510aaeb07bc29152e7a5ce10caab9c2ed145555c61a8834717e155be60c956b187155b61a885bb2a5a4e241bf814f2a922f7c11193769c83088c720556b82aa5534ab4d21b02ed559e2228bb6aacb2efc57895638a760e3c91255618ab61312aafc21b293d4c5ea55931683bf054c1e386db09a222c445a889b101e4a140ef8176aabb054c970554d82aa5532aadc3052725246e0f1891aaab3054ca0147d18fca1f42aabc6090442527aaaac79d0f2a0df41c5877b0ac628c2aa9c2ed14a5554656a8a87256e2b42aa7c7bb27610d4e2e98352aa9b0f1caa5c6d109a1552655a8bef16020e2c2dd55478f7e1622aa2c15302e9550e304949eaa831524292553fa11e2dfa51bd257146d544e3049512a9cb52ac98b94af149152c6a588b5129ca0b6c5b7553d952e0b8c5534ab185de0b54558553b9126082aa9cc3950ef154de0888168aa6b0f948375533818646caa98c6d306961be2a4fc7bf293e1622a97cf1b0cde3c72a96c7c325c154ae08e820aa3cb1b4c0a991e4aa531efc97055278e9a1d2487055258a02117c27f55239e7e50447bb4b6d85c62db2a90c351152d547e2f683d0aa3b06740ca8476aa3705dc8f0d1e10de95466046859d0511545e0b38340aa2b13cc38955138f72243aa4dcfa329363dfa51fc2f9147d3e1e7d18e9907ca3e1a8b5cf25229a0f8c8b551b7a0e63b141f39068843f087c2c491b701e150462f69410aa230be451d54d384260e3c91f54c39172219aa58cb5129ca2d2a0dacfff07ca407a0d9c1b303b606d2910c4ef24414a9e9538428a9370f847c342df83c606ba16ec53b124e48b40da42d385a60b7c5a58a4905ba2dba179d50129862d2c1798a48a50f0f6c07182c884b30964034949a86a708cc1a94ebb8a0213fc24984ec96a706548d743539d760d4c5a995110b9e1e543d185d7007a1c3418c9287287a0cf44805287807a54045a880db29624a1ca6980ff2a0154461a98ebb01f65402813c7bd05d53aee1a98ebb204d543e18c833ea04f08cc81354b1a9623d841509058aa1b3d8c15790e6a04f173c3ca87a30bb2175c386925b05de409ca85d0e3055e540e7438f5f07ce3d4aa58c2af05463d1275dc2331d7552ae1779502a04f0b9c8134eb3a9563b741328eb2a95709c413190309d77173c5a983530f461e542eb870d0632010ca8085ab1d76240419f80bd23653aeea8085d90bae03f43d187950e1a010c5a880db0b561eac3d48ebb250e026c449820b236a111427f8714a4b70b9ca554ebba1c60a8c82b8ebb07ce414a871d4b121c528d622284fe85d7086492d42d985da29d2169c2d305e20b641758a34aa03)) (q (ReplayFast.packedGroup 6 0x1ec434c86f4815719a40688b99019e0d4c4d8925904b2195c3d18aa7015613cc5d592e7144502ae06880ab1779042e36885770f3a195c09988990ff2235c218817b0a1a0fbcaa08bb281270d4c06889b124b2096434c87b10da2055410b86691732033c2bb89af135a195ca518b81069604cca0688990ff2235c082812f026210cc21880930e361c741e5818a8157085c33480d11732033c2bb8353136249644d789ad04b2097c15a86570f4601cc5758b9b17020d2c369815326e620144058851112e1f7c3fb8337066a10cc218809301e2504402b810b105e20b43ed886101561ef481388d506b60e425cdc9b11717528c92c4aeb8f621a64ae98b8106961b4c8f09372954715aca234a3fa55205ca511d5d3170126ae039957c83bf3fb47fc83e31d510346068844503bd25561a38b8492071eac3d48111029923ce2c58ffa83bf539c33480d103be0d4c33386632b6a1e743ca88f3044a15842c984f307ae240c35594469207096406881df0cd228fc27995d1078e05542bb83530cce198cada86570f46195469e87b312061c1cae995110db653a41a388af217a42ec39c88d691e703440ef83530cce198cada87a3121603444aa81df06a6199c33182592b6a1aaca71863f0cae1e8c27983b10c06574ca8882f914861f041a386fb11e619d24abcfd51f9e122420b8fc492ab0d4c333866303be56d435787a304b203440ef83530cce198cada8d3d12aa1eccae9951105f228bc5218a23068e0e3c37d959492ab13cc485c6af2795240e0ef866306a6199c1d895b490af4054337901286cf091cae3833c83bf034422281df29cd0d660ae94e883bf53343dc86090cd228fc2bb83530cce198cada82590cae1e8cae993fb2a220d0c0a986d311a202e431f89091206242c406885111aa21b49b9940314860bf410c95c9074e53841ac873f03be28f469e8a2f06c706449c94343ab7255320efc6d302a60d4410c87c10f3a1e540978e3d101220344348909074e1bd41be838f0d221de469e4133920a1bec348938c8257091c0b391f30d1a0d0a068c25906a603446798aa502561f0433386632b6619a45cb87a306c62ea4099806d2ba62dfc1a381de8267055410c86670cc656cc3348b970f46574c5bf83470db604cca7486ad116a215c436880f26860e9c71e82fd06fa49021b1c2190f8226ac33386690f3a1e5432b87a32bba493495e8b7f02a60d1c099806d235e0bac0bb837d101623d435783b10c0609ec33a94b50c7e0a343bc8b8f07062eea099cba10432036c3ce8795297e2bbc0978175101221a41d3837d07020e3c5c78bbb0d5e0c341bb877b0ef2109ca53412b954a2ee430486670c2a1f0433486630f4608641a8812b2bbe57645d4806d23cd04ae1a882190f822dfc9d18153062608e4484880d2b9605da068d32f01b6096433186670cd20d4c3d5879d0f521e543d18b9b06c60884aa388cb118e22bc42c8aeb01a2256454e95c325ae2a8495e91af0d5e0ec4387827b296a0a0414680a1014a2a6c07f820b09ae1a3c29382fd06ce2a8a068c66915d60884aa388cb115e036c3318667297e034455092d7153903461109547119248ac46388b7112e1efc32b87a32b86493454e895512ae29e454f85390d5e0ec4301949f0c7e2e2c5d68bf9123e4a2469480d1025604cc6784bf98f3a195c0f2817b030210c455183ef08d6149a5d6c79d0f2a0df41c7877915552e2e3ce87950cae1e8c0f4814f03c610cc1e284ed089211ac55185110e361c84555953915352bae33387a30cc6570cae98a9886c72e6c99780db0f7e096433186670cd20d4c3d1821b2a8e232c40488af06c6054c5d68347211e4b8471e837d00da0494a5f8bf90d5e0cac37d830d15d60e045c54bf98cd2036ca5f81250436198c333879d0f2a195c3d183b10c06527c31f924d0d5e0cac3bc95c5061a09e45fc94b525be026c05080a50a4e4ba62b68428a49b13c4ae74bad82a656fc2dc92d707720ed44d284e5068e13c49708e3d134601b40978b77a97e25ba1b1c21b2a8e231c44b8859119622bc44280db0cd21e8c5d6925929462ddc974938b16f60f1c94294e9099a07943c4844906c652fc036924d0c060ec21b1c79d0f462b8c357868f05fa0c345ba838106c54ba610d954724b2528c46388590cd21e5432b87a3257a54fc8d786af07621c3c301827b09e2527ca5a94d916f20f0c31f8281051a02945ba8429252e2b8c974856b16fa2e14390818907060d92a9fc21b2946036c3ce87950cae1e8ca5f8ae30d5e0ec4387860309e2527c5bc863f252e04bc5ba830d0d1e11ac5be818125120df41c795d4a9471e8cae94bad804a267c12392df060a0cf25cdc7bf04b2198c333866906a61e8c1109547119622144828b9b175a0c4c5544bad8c2a2a64aec95df153a2aa40368aa10c1249325cdc2212a8e232c4828853115e4cbc06d87bf0cc6199c33483532bc2528c9fd953f211e054c970806d06262e6caab94bf25ae2bcc5d692ab174a57263ce87a308c21ad4347555781b60bf418683332b92575a189c6090625528e1a986690cce198c30a82590f46091caec95df00da528427f955717362eb4a5183c7074643e418c833caaaf0884aa388cb120a1efc3ce87950cae1824aab83512b42479c37b863f06fa1a443a48779175d54fe1109547119624143ce87950cae) (q (ReplayFast.packedGroup 6 0x14dc46488fd119622143ce8b9b0f0a1c741c1935127a2123c33783ec94471e8c8f494bf0402035c1188a228c87190c320809329622db410d81790f7e16244658809025205cc0368441297e080406c80d704620964511c7ab0f3a1ea43ca87a306824eac93788618b6a19aa40ac22f0011190e320809316da1f6c10d81790f7e162446385710f3a1e8c0f481e302a62c945cd87850e3a0e8c99c464181261f6c5b681790f7e04a41118643024a1904592815325c201b4a5f81fb10161e141c1908e90171e741c9937515d6073a320c0930fb62db4a58821b02f21efc2c481290f561e743d487950f4647a432092e100da1104a5f820101ae0d04937866b0b6a08c49d5464181262db42b888c70f3a05e45cd87850e3a1e8c10d81e903c61902321c09316da086c0bc87bf0b12231c46588090ae21e743d1817503d2078c0a98b2517361e1438e864187064ce20d9c79d0f2a4d9a0bcc09316da05e404994a902661e5432b87a30d821c3c38684f10c06202caaf863f036645543ed41b38c82024c09987a30f2a1c3410d87bf0b12231c42c81b304b1190632b81330f461e54049870d0c06557c321864104361efc2c488c710b2232c42988af02aa15c40d98b250db64d0c9db93d7099e134411785ed001106cea588a23035b09e419e4179812652a45b687bf025604bc29c8eeb119248ac0bc809302661e743ca86570f461aec38686032abe18fc3bc837d072a34b40bf878482f3024c5b694a9025605e43df8eeb119248ac46388591196202429c812f043604a43d187db16d606b41be8d2d0366078c054817300da04041008860835b024c095817904b21efc77588c710b2232c4048539025e086c09480930f3a1e8c51181ad029e07e40b9837700da1e141c4881496d7024c5b694a90fb6024c09587bf1dd61e8c463885902f207c4430c1ad04b30d1c59241ad94460cfa0bcc7bf1dd6232491588cb115214e4097821b012604a41a987ab0f3a1ea43ca87a302f24aac430806d03c6054c0aa837d035a2c9440580a923f6545ca53926f29e23684224868d2b8a124431a869106f209641c48784826704a40498133121716bc2d994988a1b0b8c5b54133812641ec09993fb164a143436987b901261e743ca821b175a1f6c48594a92b12232c48283990dea1a442b5877a9217024c3dc8153255604ac5d687db0d8e086c4854bad8436024c3ce8bac964b0b8c5b043438c561952099c12901261e54099907b164a2fe4910844306a2182440587b9068633ce1718b6497f32c94049907b02662fe43ed86c7073222625fcc0930f3a2db410d8bad8f721624465885305c6563a5cdc19107260c141bb4b678ace075a592c129088a024ca54907b02662db41a88b2492171e743ca890b28992c961078093164a1f6c363889906fa1e743ca890b0eee14a4912490b8cae242a592c0930ae2083c3dc81290f3a195c3d1853b2566232c463880910b2288c8fd833f1016053c0fc81f104021b440bb93d700da1e14080837b15d718d45014a2385fa0c144d6d3c50f0926ae94086f6921718fcaa148998f3a1e542b2877a90c3083c95988cb1192202491582df85be05d2099c133012604a444c886091631e743ca83990ef12266049880b025641ec3dc821b0b12232c4828351164921862228b6c9087203448486090df1202e1718b688fb70b8c5b94133812604cc286c50d16d91e161718b628a1b111409444319f9a162c7e743918bde1852099c0930f4641ec095951706a2086c3df8589119223f44658905211e0df41c882590d2204ca1c8c7bf0d3214dc09886f70f1219bc3a7425981260d4c17187950f561ea43ce926f133a49945b941338c121bda095c2e316cd04a6049931681a31b0438740ab8cca359a049c3530f460ad4334866704b2097c06889b124b2024c07582fb108620a409480ab02562eac553813308622eda099c2190cd22e643e18589119622bca5192d7170102aeab38aa7177a1eec4d89259043602ac5d58b9b17020d2c09988cb2b1102ae10d8bbd0f7619a43318667056a1e8c05543598c2a577a094c25904be034415a809301d60bec4218353136249643348b990cae1e8c1c88bab154e2e8c1e389af135a055410c95d317020d1c36d8359116222d444d880f02ee38f4038812901a610ca1c8cba301b61e8caee8aa71702054c1a38445154e2edc3e192ab15e24b8403694be81571854aef8b81275e4e241a586d328c651c2049c0d106a609640498aa7136249643d180ab176e0e445de843189ea1ab49e5439181562edc5248669173226c492c835107222eac1e5c2172b190e4633486670f460d6e27795ce8157292410b89b124b219a45cc86670cae02ac0958bab02aa033c1e387850866134444b8783263104ae3d1924c8157292410b89b124b21e8c5de87bb2b12232c0558bab2ba62e041a58132815719a45cc8a49019e195c10b8bbd2b12231c44b8433078a56dc4d5409381a229245d1932f01a2024c3d180ab06a626c44859258812703440498aa682170c341bb409381a22ef43348b99019e0d4c4d8925904b21e8c10b835102562eac0aa80932ba62efc5c087bd021504ae0688351015619a41a989b124b2096433387a30255062e578838f177d04ae0958b8102a6085c5cc80cf0aee2bac9b98165177e201423593bf0fbe2ecc0c08af08263) (ReplayFast.packedGroup 6 0x29be3048f1f22ca0f8c8a440978132025c1054a6b8f561ea416282c72a7529867cd82a120e1295e03183da946318d414c4a2b8202036ca584a238142082a44cc31906f50d6620c84c28173024c05c8ab101260b541ac47db860a4e4c3ecc1f9067d1b0e1518fb68c83008c0a6435b85463f921acc359017249041ad8af9137e2f64049844517ae52c41a895a317b619041be908e86b7490405c8bd906b2024c2228bd706a20e2c8474359817252ac0494335803a0f6a16fc5392b090b662978181123d0af62a693cc82cb14ec91693b48173024c05c816524822b5417684451455059615e8445057a036c1ac92410172199c334809306a61e8c6238a1524b20b9c10c87bd06a22d6c16c91e102ca226419a959685b30d443de8219183230e4ab7954d00da22d4a5f886d16620e2c1d34165988e140461583510f7a285492c86670cd21e8c0b2846b187a0b7c3a08b30857b0d6492080b90cce19a404983530f460b6415e925906a21f6c17682190f7a29843ec86c306b6555453583a72a9a22cc43547d9a482024c1ac80b90fb60d4c1c882bd24b20bcc3d186670cd21e7432b87d90d66538a3ecc2ed14ce29842bb821905b20d443ec8a6f144613f453583d72ad6105c92b47d98f7a0864176835105be28c420f891914ae0dfc39083a710ca1f6446a42df871604bc29982de9447157c235840b0a3d260600e80e325bd1f6e1768a7286b30d64222835906a64904333866901261e8c16c82f3057a49641a882ed0432298453b95a510d222bc482954d14d60d6c53381310fb31b4cae9955286b3490405c86630cce19a404983530f46311c62487b1071a0b9c1a8821916b60e9c43489050fb20cd642988af142a49643348c19188e198c33387a32a9a30e41ac8bef0da6054c3ed83348fb31ec4615869902624e3437b86d31872180caef8bee86cf1b440aa940b0df102e604980b906ce0bbc56c436781720d4c049924112d20bb41738a2b15260d9c55a8349211e569c1c58adb0e822a1a1b3c969171505e610a817f2a8e217c1af40b986a6024c05c92411436496416c925b294655c42dd95a7071631343a08b3681730d440bc825f2482455406d8581056a024c1a987a90cae0d9c4c092590cee02e492695488173086cac488cb120a1eec2b886d327124ec405c86f500de398c303882d2b46576c3ec49818b025684ab6838b00da52fc4c0436782f20d4c1b3915482f349048aa80db0b02024c3d4817914464936a5f806d2ad905e61a9809302f2496406d87a30612288ca5f94fb272d288e1738a232b414906177809286cf036c3d18366a3c31a1c358850102c945562c0932ea0c7010c0435059a0c60ab414f9058a0c74144151909c9e8f418c7a34a2387162b7a479c79d0f2a1de4213877a8ccb0e4c332474187321902332c30d29791986359868e8c870d2c32144e5927e0d2c49a42bd85de06b6176894c82f30bbc17389988253159427c4093812604a45b782bd06a62a9c0bc88f3144613948aa89b10cca19842dc86ad0f2a195c3d185710f8606b45c083470e1e13c45d586db0df6235c43488cb23424ac41be874111322efa0d6c9b10cca19842dc86ad0f2a1e8c38687a3061206b2272d567173203542bb82190cae1e8c3e18eeb0b122eac46384f1112e4b6c1e284eb26a613940a782011702117c3ef8347176654b40c0806d297e2bc2511c093296105e60948aa711e6288c0bc515588862eda0bcd56717020d1c0a982190f86423c0bc837d15e253ac9708223024a01b4a5f81fb01ea073a511c12911e6024ca5882bd06a6559c553821913622dbc3ca86570f4616043e18a23175613e438985ef1dd62e6433095bd0b713bae1e38eeb0b11288e4d887ab0f3a1ea43ca87a302ce545c9378a230cc253dc2dc4a238f2a1eac3d4879d0f46545c937823923f6059c3e191e9174608644d88b6f0cae2e64905866b01aa368431085b30b1204844638477107e225c160930322aa22b48d78ba314460c1457892971721455604a850304462bc494b924f10721f741fc4eeba6ae4b6a6b3c5af0b6619aa15ecd6705790b7e10782df074d3aa6170899c9acf04a404994af088a29225fcc12f04320e3c29e923f05bf21a4435880910320b7a5b5c1530da6562a15ec129154e04a415e8bbc90170f1c26642bd82522edc479880b057a0e640948093136252c4320c0c50ad64f3c0c7818d235e529a15ec80b0c824fec3dd821b0ae204a40498b6f15e22e040bc81530d8e22641be839523424c045c88865057a05fc3ef464186a21e8c3dd812915e219045d186c711320df4ad04641a52e4aac5c8814f0c81202e0948bb706a22dac479812901262fe411181491ace06444054d67977e2e44694c3832b412fe6094956496d704a45b54bad83320a625b5c21b0f3a2efc5d183512ac6564c9ec8af1282e1b4c5cd8b8095470ee41db851f135123ce09488f31491190e10d95892502190a479c093025252ba3edc2fd2b91190e3dd932c8c830c1419f417997462e040a992aa8253024c09493d4828313d436093ca82670f1c4798ff8825304a42228641012652c40bc8129044604cc3ca87a30d82052438685ef018a159c220814103a219ac0c794a70b6a46ba320c17902661e743ca86410d762a8a320c0930c8209640498b6d043605e43df858902561f6c320864302de))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41768ba294eb29d41768bbc94cf299c1778a40a7ef4fdc8a7551f8b5e295aa8bc4c5097a1ad423c55118b4a16b432a54fb8c5a195209ec5650efd04de092928e800f001c72e4005827a001409b54f78bde506259cc383167153d661e8c490a6a2cc2649c02f1925323e0198c8e8bf318d42fc54f18dce574aa77c6e32bb953861a59558a57b1b9495e46658e5a19922abc7270aad33c63769516899315dc264408b811633c2229c3ad08a528fe10d8a3ea9bb008404154d5807a4b3aa57ca05141a112c4fc436f81420dbc08e819ea94717bc335549983f2148aa46c3bd289b14fca23c8bf10e53de62438f78a7ef462c2429020a65b1f0417552cf8ba608da95cc0db020109c686b82711db11f3e3e790d68bf317e4a46420d841a511c93bc5ef24cb173c30c524f8b421a828b6ca8d06a22d32898c15305bf085409782dea10f134c09150818bee10e4335504388361dea81fd08f16913f0674683e11d2d3d061f383e322d93c5e36386bb0a013b3e932883897132ba41c08b889873122423e8f1697ff015c7e04bfb9f8a3f542418fca97d7126467b4bdf97be123c24290d297bf42bc24390a497972f2c7518ea709063ac25e5cbcb091e121478b4bcb9dfa121c7794b938cf21a9a4c4c19d27250b6e4c482f505b626fa4c4c99905c62622568cda109fd22c681690d704d63b62106c20d116202e2544c5bd0b8a450a543c2c5146122c63ca87a318691f468a291970906460a106c20d151211143e8850127a6500a3e8cbcb0f2a0834544844504be03ac3ce84410a021aec6d794030ef21ddc1ca841511620ad406d8ad104f20c6496f8089003a009493192590cee024c3e882af150e3a0c74d8e871d163a1401b85c327ed2a1e5ef8a871e5a3ddc7a59523005e0eb41178b92950f0f8c7978f4d1eaa3e245438f4097bf014c0288f408fa31f447838eb91d5e3b3c77d83ad0456015ca0880371727041c70f47d197262f7c7bf913121023fcc81f90ad005a0eb411781070fa12f7e1f19043210e3ffc85d8a8722dd2e4e029805120852a1e197816f091e2e4a458c7950f3a08342228a890a021aec3bc83951162024c5438ab0979708343ce879517961aeca6a4bcb841a11145448500966f19e43504b018d1a4cb2568c79d0f2a49da3e8c7d119252aee89083e721e52a263ce87950d8e5132543c2d505de2f2c57c8bd7252e2f4253dc4d309f129ae31a866a92af08c40144903a7f64ae455448618a02216eacd84fe907b0e945444741a70e11ca37dcb0115e20dfc58743a586a229ea106c79d0f2a218406d841b041a0e9401280b90d76500c3bd827b072a4b7a330d257249d0e96430820d01fe01ec03c80db0836194c22287950f3a1e8c92c95d30d661dec3a0837d072a02e4a01870f04f652d496f828114d6008c0b484f109ae240c33082fd0566024a1afd00909063fba159ca8505de255c3e1908f0b122aec54388c702fe0d7a106c86101b6107c205841b0ca611143ca879d297e529c6238101041a511c59b86bb0ef60e54159802517f50ace1be8b370f461e74292862b24b22b245fd80a705020c8c04987950f461c3c17782b309e20e943e1908f0b122a1c55d88cb118e05fc5f58859259d0e96a058c3916622fbc5ff8c3d0df605fc390885b06c90ace177863f12ae1f0c8478589074a2a1c46388c910b220f415981a315760d943908ad118492aee5ef83471575255e615940b15aa2cc4097895697f709e496f43a585de0e94543940b0b1223249159471184a2fec568d29715a151c60c0852f1a59518e27f8a3690c311046b3886124e2511ea0180b88cc31e743d18660978f0b541a38bc6a4af0d4492b5417843205caa05cbef068e2b529dac3e31f0935ae0978d6a961b4ed4586837f15dd500e3ca87a327ab1aec3864c358d761c3a5f5cc3517d62b441a386fa96030e2c1c08b90950f2a1c1a38b00a76b0e2c1c08b8ea50702f4a994ac782ce545ca7b8ac6975b4a0c5d6926aa76312ac2804a85844208641098a84980330041c1838f16193006600838116692c0e280846309fd1eae3ce81950f560dea544cb03068e2a2242fc92710be4bca9d7c86d2341493e927896aa747153c3bb538d8d3214dc9a8538980ae09129bac14903ad2d9e0a48b66a57f14f495f488380e61824368815511054d9e2ba86d115294d5e0928174a68707c42c942e18ab61dea10fc2e1043d46768cb858b23394cbe110858885c30be4170532d824211da98cc5490eed4c5e77083e3215d4b9e52b84ec8fb30c143ec8376a5b71b4c1a4924094ab015ca8f4a2d807201fa10fc21f14a5289e5168351144d28b6516834714a9293e3de94ee85c30b845e3421f85c6293a0f4c7bb00e64b8c0f4821ea513045c25d430986121a3a940c4a30d1d49963f880b2a4b703541604a7b869229ea92bc34912b5493e1a389ce8f571eac3d481192a552d4e0cc8b52910f1f041d343eb910e0faa926c7bd074d0cce0a98332a4831ef4a7a522d81b201aa8f0d0d90cde435a55ac349156946963de91a4a2bb118c2745155a3d24eaa8a5d11521da0f9c77450718b9a0e42626c5f707ad311e0f894dc8d631e743ca86b10ef12f6e8ae918d07ca3c625c5c5e320810b7610a82dc966f17241c8435f90b20d7a56dc79d0f4616dc3478469005121862d888609527452c8cd83e122d1) (ReplayFast.packedGroup 6 0x60c35286a70f621ce43a392eb11b1015643986250b8a313c12a8d0f06ba494402a823d1b0d0d7668786250b8a0eec62782551566361c8fb8055820e19ec01b83ab045621c443c88750fc62094401805511e230c418185e7117604e435286a702fe0d7410794fe90e7171412a8873077a0adc8e491cb11ca460a439c8732412460e31282a311be0c8c6e7423d8c4a17141dd83ab04aa08ac18e8c5b1566343c7218035011a4944084867910e21f348e58825047a51228b1c57d26092b6656c82ef15510af622f82bc832f065c23385209ceb55c456c4e71807656e2408c1531021395e0fc837692331ca43e38919072e392620f877c82171cb40854e358ad65652511c295013e288a70fc6bb0e21145628a847097f72f7c5fd4e1b96023682703c10d2b69380630886130b7137f6a9b820a9bf717142e085c7233d379e2e085c72329376685390cb090a3f326e4d163225536ee2d68d958b4e18526c5c6e3067d3606183833a9adf1e741bb4d5ba622073a67ec4f50e2132ee70f8242847708ec3e64c6f81de02ca556caad1c0231bc15782a31b9232ea637cc6f28363652637cd95073e0b8c5e4cb81068e2a9a556cde7179231bc6dd93f91ade356c12a839f0742362c1508ab31b020c8c67e8d9502de0cbc5564d8b873e0e849fc8d6f1b162d825e4d3d31791362e6ca8347152d2f266dd93f91ade356c12a839f07422f241508b611b2a0c646c54bc9956636046fe82550f320e7c3d383a1064a36543868e07065e1bc45e44dab886a531a6c5c32f1b0135be12a82b71ab53516383861a9a2f40548a28485230528a610c821d1451323632f95a88bbf011c91b42a98bbe37ec1548e5d2bfa524c6464cd78e0e13da154c5df1bf635147248dab1c6a513c2068d6f19ae02342058e710b8a494415486251b1621cc68b920906520c8c3268e750e9237626d5c5df1bf639246a285790afa386c66b808f1b16345c1948e750b8e57eca3a887511e21a9437784ff1cad362e72483ab2bf2507c73a85c72bf647dc438887910ea1f8c40188f1027204ec35281a51bb20c646c58dab069630c2a0fd5f9063e0c946c58dd9045e069409d87fb0f9a51f49e98c8c9c9311eca378e75065250cc68b84851c91386e2ef8dfb2bfe15e42bf80fb088d35162ef8dfb006200d46468cd718eb09f463a45df8832101c20b8cd71c6a39c41d7808f0c46177c72e8d450066345c5f08e569a8b012c6a28e75283e395a6a2d6011c36170cafd96071a8a17b45ff95f91a2e515c724810d2915581e2ec960384f22fa62fa86188bbf105c73884071c6a188c20c8cd7011e0ebc025860317d216f401595f90066177c646945d1c36580c73a95fb17fe3514b02c27728792ffe1158bfeac074f8472b45df8832335c301802b006657e420b8e710b7a2fa42038e350c46023c1d7857d0af615fca3e83e51c36177c11583d707b2004c2d7801f104611e4afd8e491cea1a0418f8d8aac0315f42bf95f4abff57f4646549387c2524aa37c48f0906395c68b946f1c9151f62be857f00a2014ca3e55fd8afa15fc1f383e31cba57d470d55f98212041cafc55fb8cf619e4afccd8b254a39228b1d1630906455a22dc67908b5241e29d821526a11af629889068d5b1af435685b8abef0e8433387acabeb17cc1eb55f38a92476aaf5c5531825066e0cd95ea99f3375c6de848b19f157c6192831f06ed4bb63a992ed24994e563428687272906760ce873306ed57be4728648903714f440d92beabdb172c36555eb832e00a28f1c34b23c557a62ac8c04a63b4c741d355e78be613b296cc19d25b157962a9851ea3bb54c48ee94e0abc71cac39785b8abc315dc2b98571182613bc6024641802e1902372c5f10dca16e2aefc049094646e2aeec4891ca9576e0d388912bb323042a055d5892a46e2022c0452371352e45288fe8c53332caea8cc318a616bc6a543fb8aee15cc04a862907f5352e6a58cd0ab7b5744ade95d2abaf007c0a655cf8aee15ccae755d59996327c66193e719a1574e2b985712ba511562b985750cf211526bbc5730aea19e423f95d51aee1152aeac5730ae21d1c23f853ea44f15cc2ba84830cf2489c47b55d38e8e14fa913d22708a957462bb85730c460fcaae7c08f07e9471e8e395c6ab97069cae38d770a8157260d38540ab8f15cc2ba810908ad56fe1fa95bda39a22f2adcc117005156de0f884e6ab6b1a04180559b8c460fe2268d54726421342acbc39f0dc61eb219bc6cd0f460cdc11c82ceab2701a4ac9559587321dfa8d1c6e10e1941968d1825c9d7f419483383e51d7d3e0e7bd8f8307c23e5aac9c5ff07b513ae37484eaab1f0db49af5589ab120b2a58cc3c71631563634586890f59562606f829a8d071a1434187acab0b1c6c298874ea8e304fc0a2929e9b4f0e3ca384da59b4e3694105521b825e05d490d84ceaafb1b7c36e85b8aadf47e48f683f6aa970554aa55361842e4d829dcc7bf2771100e201843caadb1f143bb55658d563502aacc4df00ce0f72aabc6e109d555563178404aaa70f5c62695498bf61eb2aa0d42b0c294c5e98b90bcaa7f4ccc16786691899462e23e8489231554ee014929f00ba0b3a8bdd17b233614148c550eb8caa10a2773d0eb221a0f9c7734be38ba22f8c32a55398d0e11c2a99c5f50c2954ae2d78614aa4717cc30a4a6794ce)) (q (ReplayFast.packedGroup 6 0x12f2a7fca1d13c227bc5098a2112da274432c87b9031215dc0678721042e53f2a66d4cd1431533e4b98da112f553362978a12a4c30edc1dc9260a98f531c29a853b1415531e4bf852d12f9524ea49853d0a7627d2a49c9790a6e25fa788cf1112f1522e37095cca8fb0524261546f8d8e12ea2a5c54b272d515e37084f32b99508e2828f12a83f0edc1dc87272bc9506e2aa9396a80319a41da83b701ce10f29fec1f903e2074a8acc3b507724ff41f09159090a3fea9fed187090a40628bfd17f2282120c8c853d187660ee48bf9141090a4042788c95300420ecc00d893700fe01cc7538f111dee12147554f11890211f47514ea787660ee47538f1109163bca9cbc19326954e3e1d983b5261f452477b83e522593aa61768ea8a60b0ed41db86570cb210f44f152eb93460bbc4fc51ff928a27e417889a2a31b0ed41db80cd019e46328edd3930e520c843bd51c9876a0ee40a98155232d467e0738780a32f271c6d089f0a31b278c3c089b8a3073f6c7f085051fb906360c6813f03a545763458470999b1b441a893b3199a1bd259cd16d167134de1c1871d1a6d447e1c1938ca1df15942614e65a68e482c1674e5f8f5a145c70a475d8ed21d743d64e598ba2300a729c3051b15390e22095929c5b1afc3884e15ab1a11da6e7c3411b6317ec3768d469b0f0e0c9e84d6980be4e5a687c4412859333ea888441294132162fd86e11a8d316e315862d0f59313e0a9834b271d300e92c85b90c620b325fbc7910d1d2fce315863125752d6e17382ef16b52ce65a48add2ac62d3a587cb39161e0e3c6014b3987022ce25e1c12123e52bf62a991da95f71a1c23b4af78dc2457255cc6ab0d6e16e253ad4cf2325234653a82ef299922ee0b084e890e740542479196906b0a8c41a4845864a1c4241ac2b70c4a398c005828890670b3c3ffc3530685167e318859e8e8740b415b90548e73171c2e090e4860719ec18145eb86520c947ef45e786ae2d8a2cfccc1052e027c167450b82aa55a4aa5445381b60b3a210c03d00fd0e963188d5486bb0c7c8fd42fb906a211417d42ff84ca19bc2f185bd00aa0adc41a91bd0fa609041a4860e854f10d4ac942a58b5e16a430a428b821e207a143c43507b50a0e12382ce847f447c24790ee847b0d2c468423b868e4c3a101d18d0cde463a02ac2b72891004e1018d8700260c74687401380aa373c0098e530406361c62d8e430f421e640fa81fd024a06a424081d3063e39943bd84bf23fd004e00984151559080e0098aad04aa080c3d082070f3207d40fe839f00aa373c11d83291cca3694197823d084610846678e5f0ef20ac43a48b84847b09540fa81fd0406081c11d8da5065e1e9c3cc83290e1e399402a8dcf0f420e7c729877b0e962fcc1a88ab8847701546e7825504561e841ce879903ea07f41cf83a11a1e041c11e8e5303a606a411f8d69053a4fe49ff8e2d1cbe1df466783af011e0ac43a6803303962c1457d823b0fd108fe12a839d074208fa11ec013155a108c11e423f86ae0adc57b423d9a1e01546e78ccf034a07d40fe81cf00262ab412a8203040e0e7c6d28421065e397c1588ae28397023c2cf405580262ab410182070f3207d40fe839f0f4e0c946d2870f1206015466793ff1ad20a8c2128e5e80ab0a846b493f9055e397a009c203040e1e640fa81fd073e1e9c0098e5f27f235a402a81cb064a369438782a11205072e11e8d870396343c02a80a90026397c9fc8d69073a07d40fe8dcf039e0a940d2835715c908f60e58d0f00aa02a41dd8203073a081c3cc81f503fa0e7c3d3831f18b60c6473284c1200e36943878dcf039e2fdc0d283a483970c8c0e5405580aa072e6e78203040e07d40fe83a31b4901561dd8ab31b0e004c72f8ccf27f235a412a8203040e07d40fe832506462f0c7328d0f098a3694247832f0505013624494748027004c732804d063e361a026c0131cca01346b48055106e212c1928dcf06ae0954101820703ea07f41948d0f1b4a041c19782fe80ab01346b480131cca01541928dce80ab189412a82a706ae0adc143404d802639940fa81fd00aa072c02693ff0652073a0e5c03527fe333a026c0131cca0ca402a8dcf07420e7414e8e2d1a1e041c9ff8623075609541158ccf0562023c0d280b70fd21fbc3f991cd0f9a1ffc47783f9009a014409d94732846140c642847b0e6e394c01e856d0307111403f405580260c9473240138026120c7218c5b1b0e123c68784891ca61a4431f825504061e84103879903ea07f419187791b9e015466793ff039635a41ab8da5065e2bf202ac013091e343c2418e430646373c3a48c5b1b0e171415880551c5a50046b48db110660a2a02ac013091e343c2418e430646373c15880350e921e8431f87990d221de462d8d870cf617141d582550456080c10381f503fa0e7c311808f28e6349c90888ed0856176c2f687f11b4a3854a5080b3065e32140398ab8802717141d5839d074201546b4829d1c5a188c9ff8ccf006a4944047887110f221d48e6880311e20fe41fb842b0026343c44f862304aa08ac62781831b0e316c7218679021211645c9850b08a6209435281390da2552c3a185e727f9060e3f1822b0cf6041c41287cd047e30c2009c2550456313c18e8d870cf620942f685e30bd6179c70a8e59298e32140288013021a) (q (ReplayFast.packedGroup 6 0x16041d983b5077212ec261812529f2232c404817506962b444e8498b876a0ee40aa81532c0d0026348800912da2884a7c88cb120a0d44483c7bb076a0ee437a8c5109931b4cb0340098d221ed400484c9120e262c4a985e906a21bd448488cf265d262e1db83b9071e558c29d85e506a21c5c38d851f12c9241e1db83b913060e3c29d85e50e2e1c6c28f8a108e9f18244e6467f876a0ee44c98da1131517a61da83b90da21b4ca6741e98cbe3782004c0090d22159c9cb81e90a5a1d3c50895a312c907a60f492b1272e1ed446488d311fa21b42f4821b071a56944158a108bd34e5c4b2871b071a1d4a0f4d397024a16dc2d585b50b62570c4d989a904361c6c9a8837d03ae02a4062893b06a207a2004c4c9001205242f4867e8e9f4e5c29689a88cff4e5c3da86910cfe14b4508896504360d441da83b9281a2dac379c9ff1b42272233fc3251fc117a61c693970b6e16ac2da85b12b8626cc4d4852d06a23f3a264c4a904810026348858108f60ee412084b100120df418d84c9299a40247df810d0bca1c6c949867e8bcb241c9a8821b12a513263da83b5076e0ee49a5851f03f21e6c38b84ed067e241c4bd897312a6260c0aa86d10696086cac540098f6a16041da83b7077200247ed8fd91fba3f8429d94c712a64d2c28f821b02f607e40fd879b0e2e1e74276843d12f613244bb40098f6a1a442c0857107660ed41db83b9208253348048fef20063fec81e83550bca254c4be821b0e364acc46388c911fa00243a745e5876a3fec1db900307663fbc1dc90090f6a1a442b882152566232c46388c9120a23f4004874f0f121c6c50883e10de5002639f86230b8a0c7c7df822f001217942f488d4a0830edc1dc92d9207b0e0c1c789749ef71f0c3db8a189deb037421e49d98e3a1c6c4ec4de794164b644ed4dd98cb2196c5ffc9e9280226f2551c0cf128927ee4fd855d1305275e2b38565130923a64eb92d913fd212e1098181035d20ae38d87b70ea5113e0ff87ac850b1b8c19e4241905a4f4c425871117fe3764120882b0de2113c191828511d22a8a415c2411bb22ffc425882d253a09dc1dc918511d24122120cdd917fe20ac41693d31096379c94e8277076a0ee48c0915f208a17b41204dd997fe20b49e9884b0e2237641918319089e423437890889bb337645ff882d27a6212c3889115223241f4378831d089d37661d18bff905a4f4c1d983b52419212e415882d27a60ed442590d707c242d2425c325253a097c41693d3076a0a144258aa3065e23a4703915f109246f49c44aa3905a4a7413b83a3206923a641585c10bc60902425c325063e0e8c83e4241865e0902142c3b9221509061158081253a097c01285b507520ed43408e071092212c8de85a32712090414282b5053241aa415c82d253a09dc12f93d307660ed41dc912b226e450c853903d0bc2015c474831f20fe0cbc703882b048923a641680810766429c9e99143228e1c44378844f064643b415682ab228a107c7bd444fac1a49fc4fd4081905a0ecc040929d04fa450c853844f228e1c4437889b2889f0c941d980811dea429a040d29d076a0edc0409153105a09f41f09172889b43e449d4081905a455c841844d0102113c841803510f21fcc04790f90165113e7f69474810302042d585b50caa0ca484180a90ede1d5c363960b1546268c4b7853327a1113641685c1208209f46f390d7064a0e8c88a40818102171494d4081905a008400d929b010209f413b88e90c46420c047803507520ed41dc80b32ade1fa43f991cd10f223bcacd947527e646048af9045089a113c1e48bfe8103420c0478035105a00842d585b10036020407580b30fe621e4a3a86191fda0ca41928dd8a5370ed48b0882d07c2464c8abc27d1d9137661d983b91bb2455c94d848522170e8c885529b87663bd28abc3a30bd5420e8419040a1f30be44d85083905a09f4010801b00fe20b41d983b501f63e0a820c82d003653727f6c3b3076a0ee46e483e12302120c8ca4ef5874643b248ac07f105b0ecc41690a7074643b41d9882d214e3bd41dc8323064a3fb448a84c12c213fe63da8164905b0ee41da882d07c6455c1d990b5074643e48208ff902de12144b083250981410641683e3076a42d41d1832321f13b262d585b10c3120b61da83b3146e16ac2d8882d04be1862416c3b51e060ecc51b83b9105a09e4b0a929b1b4250044c983c7131d20b682083b51e063ad49c4882d1db2212c1dc8f0f1c0e3b241d183191dd14106b09832d076a0ecc51b9615076a585c1f19083216a0cbc82056179d923b641978eb4ac2b00842d8827904b5584eb0983e306323ba41d18ed8ac270ed478183b307720c7c18e927f1b9242d47fc961182de258272bc305067a0cec3cd8e56938350044e0560f8f361e443874c358f8a30d29c4c5ed271158361d983b9200f401c8a39017090a4612b05c3250652075ab04cda1140d581e4e88da114114c7e363877ea49714ec10a87b524964c7c95954cda98e53344c255ff8a924982afec4f91cf613b2afdc20d257557e64b292d912b957961da83b902a60554ae6c9cb2b73368450055b5927e36844a351658f76160a897c3b3076a0ee48b2912f08fa456aad4d5a9142e1efc50d55a98f721eec50a5569943a27bc510896d11062822a45c4f1291554de1d983b90292) (ReplayFast.packedGroup 6 0x2424455954b0da21ef41a894288ffb0024363815507660ee41a88e3d024a43ba3fac4ff04360ecc1dc882d24fe12ec03681250a5205cc3aad2a90b091d462a792608bd300242b4c56907660ee4363947c824f4984010801b088a01fc98d81270bd11be62b280088d9f26fc4e68c8d13d513261da83b90da21322349c3b7077223549eb871b1bcd17760aa8e3c879f16dc2d585b50b620ed41dc86d10da6258c6d0895a870b036c141412d8cbe3baa082c08b1bb2034e304947881170ed41dc86d10da65732004c00901a6022c4bf8149142a376450c8a170f620ecc1da83b90c12159ca9b9397098613fc50586911b4215cc38d94790da6272a069c4450116008400d807f105a13bc2ee80d312a624dc4bd8105087e25da069c021003601fc41684ef01a60f3c1d983b90a9605242ae8385098604b42f482170cfb10fc4a145e9887e257a2eec021003601fc41684ef01a6022c1e7847b07660ee44fd896b1306253c0a48217025a130a1e7c7b30f62286a096c54b070a0ed41db85e9079e07ec0968657087a27ac4af894313ca27b4304807306a2479a096c54b0bd2181c1c286910bba19f409694790d2618244a64693819a1a4ca0082f913d51a4e30489be8cfb253c4f680cd138117762a583850bd20f3c0bd86070bba19f40eb80a9025a25ac503894f02aa01cc3ef87f501e104b6010801b00fe4c6c2db85ab0b6a16c41db86d112c6251c5028137025919f62d585b507660edc0de90ea879f1a4411281d3079e0df443388fd0ea210fc4f58645134119761c993448c0f15d42b989fe8bd31c5c38e871b13b22e6c0278949141a28444e485e58c12478a2eec54b070a089446a8865079e05ec54a843f12be05544f243cf804a16d40e9837d07260e9c14d82f3127a4cd433043858042006c03f931b024f0ecc1da83b9024e04dc1e38385079e1794039894d0bba253a2f2c3b3076a0ee44b589690bbb1824537850522b50f3e1da83b91e0a14147804385929228344b28883142104de2db85ab0b6a0ecc2d883b50772258c5038947140a27fc0398609284629ba093c5b70b5616d42d883b7024e0f1c4b18a07128e2814096c0730c123c2a093c3b3076a0edc77f410580e6085c1a8956a811700240458a1901a711144a8843f048213bcab4408b8012022c4b38a17020a252c06989bd088227a406a865f026d034e08287b1041e579449783a9076a0edc1dc940113d20e3c1a882bf0aee21a4435886510ce202440c886311fa38f4093812d142a376409b81e501a61fa41c28a0b25b2153428f89db26961e6c9eb81f909da1b4450043858a6a23149ae81b10c8a47e2082c105026e0c0e6ec8a14857f0d44a6941378f62083caf283b5076e0ee409b8a0b0a9a4d2c28f817b03f21e6c38b84ed26ce280209bc7b1041e57941da83b90ae61c6c0c081ed29fa23644e586d12b71041606780cd17fd022e0d080250036022c22280c8811716ac2da865507660edc2ac8428809f0edc1dc95f8801304141c2804f0012022c09b418585fa0caa0b2c3050655056e1c4928c826f14ec3da82152566232491583b3076e0ee4ab1835114224b642a689df026e130a045c53b0f6a085495988c911fa231c45b83a90e360604462815b024e04b41c7956302ca1d541a882af1266061404580ed2add090e1da83b9138a36844f24187876a0ee4ada4185842a4acc4698571076a0ee448f881102aa58244e7415b8a761ed410a92b3119248ac6d34105870a013c29d87b5042a4acc464922b118e22dc004847b02b6259438d8181118a14446d3896b071e14ec3da82152566232447e81650eaa00cc04781050c8a25a20adc3b3076e0ee496c854d12ba130c1c4817f024a06ba082c9290a761ed410a92b3119223f40d083a90212069409c85e50eaa248c3fd87fd0d26188c44f88250f9a482422c86cf02b60f3c26887d6809f00241d983b9009e06144a9404f80120ecc1dc804f030a260a027c04f1012232ca7c404f870a002402783b5077236842c084ff0481013e330821b0f6a0ecc1dc8105098614a495988cb120a013c627856712e50416092814902ea054c4b9404f84361ed42b883a907660ee4429804f020a061c0a986d329c254c49d281750dea08bc08385bf04d6178c0288125005e47d426187fb0a5220a43f188252566398c12188c70cba4f5a0c3c3b3077225cc0c2c1490ace130a082c67d0d261bd2027c85304360ecc1da83b9009e05d40a98973029201be7f583e31fed013e10d87b50ae211ec1d483b30772049401784c30a524acc46388d3009e041409d87fb0fc606143038189030e090c496806f0f99090e36994e106061bd20c2c3a9076e0ee496c855112ea24ac4b9818528ce4e92027c8b70a5200bc23d83b70772487c30392d90aa225d42f4897327ae1be4a708811274a0afc2ee8107009e09ac121813b100220ba303c3b3076a0ee44e4953107ca0f9c89443859326275c1db83b9070a06040bf8a1325b227821c2c96d043628843dd89930a524acc465890510a62024004847b07660ed41dc8385024a049c93f89a9098e36844e8834b29c2313ca988607120e19ec1f283e70d4e44a467188f89353160427f438584361eec29492b3119248ac4658809131605d40b98d2d069601b41be89d1105a12ac1958305136a0e144f0499392da262c510821b0012)))) (q (q (ReplayFast.packedGroup 6 0xfc418985770e7e04142f2c2410712060c34c85b70b56002436583b3076a162c2f244e5876a0ee46d084e48bcb4c6c54944e5801213f2264d169083645ba1f8c5810b090c4e1c4818306261a6426489ee86270fc41c485b70b56002436583b306264c6c7f69146899350044e1844112a20b9450e43f1871216dc2d580090d9602040c183b7077210fc4f5931b13de274c304869925b246544f3858b22f50e26004838913c6500422089b9128a0b944fc43898712002422291fe871300244fa818313fa0ee41db808113aa4b644f9852d22ca15cc3d888c70e3617a446a865913f10e1e43891f686070ecc1db83b9226a45c4241917885e30edc8bc858b22ed087636983490de908463cd877a83bb182485541879b0e47c49584081810200241da83b9048636842228187079e25820c3c081030e11141da83b9048636842a5818303ba1c741c192570422087410c893484231a643d883a725da21a429889050ad204c20f6c3e31de1061e0048027003605340f6800912f216dc2d581870d96060c1d983b912a608444b9834b17f508460f685b70b5600240c386cb12f258341da83b91b4213f2040c08103da060c0ee897f00120c0c4bc4081801202049cb821105e227d2108c00925d6060c18181dc810314a40c181dd0f6200242aa8081070e27d410889c6870f15540c181dd05e20c0e38e8221223d0bc60ee81830e3a282c2b98105942a1a643d8810484235324435838307e102060c181dd0f621c7400483b50772368430380810bd227d44f981890422278ca64885d10d6236432f89b9070646841a7836513220a0499a4211a80211044dc894513f24ee432d91de81030ed41dc8da10c0e060c0ee87b10e3a0204500808b14161af4431830311b102060ee8183076a0ee46d0871d01020e1c110938c8103002427b808083bb07b40c3818300120ed41dc89fd130a08446d08a09048628640ee941b1425090e22282428423060c0c381ed130a08444e883891432152c50982f106aa1114a7f895085e315cc26494011386287417887b911ba203c4b6844313160d2c9b089508713061c0f689850422060c264800913fa15c43dd85e5142614ac8b288c711aa13944f79401071117960c381ed28362612272c65914390fc61a491a087130bc44e14211876e0ee438b87212386284a0f6c18703da084450c800913fa4a5c4b642f18cb62872108c183030e07b417882110f722872178c3b707721c5c390860d142508460c381ed042210fc4f74211830e07b450e818703da08442228950842315dc0c1818703da132432c817f0422033c54a898b12d907b60d0818300120ed41db83b90e3a1ec40f68529292614d429e844513e617a44a289f92696147c21f81f903f61e6c4f1918d260a13b42bb88d9113a27c20f6c2f10012258417885e90712060c3d8871d02fe002410791c903da26e41f889e309ca1104066894489cb247c21f89f487e315dc0f441ed8012472410781832802278c1a89225057e15dc4fa886b03da111455142f18712060c0d085b70b5600240c386cb06aa009c1d9801b07721a640a6839b2221061ea0f8585088a061c121c0090042006c27e8914830f1614313872104864c6c2af81890ae61cdc0c183b50772131c6d082f1030e0f3e0c18009128a27e44e382178f7217920c3c021003601fc10b893b129a061c27286090da60dfc8d24217819e085c03983c9139a054c1a5933d26e50f261d983b5077218245378ef908fa3c4a178d31b0ae6060c00483a912c225a41e78929126a1ee432c878f019e182444d88f5225e51e4962867507921a6c34a82f107e24842121c585088a1b4421f8183001225dc4a193bf09fa257c4f584c70f7218248f182428da3189c2c28183001200841d983b50da2278c299855f13d64c6c3048a6f22924d648ac46d1887e16122f4c18300120ed41dc85e88cc3121c8884627830628343dc800913e616141da83b9088a157c21f89492636279c304912f078e27fc6d089c923c625922f4c6d10da6465a2c2c0090a0209022b4c3b507721b4436986f28307060c50d43138a0200260048a1b0012060e2db85ab0b6a16c417795c0824f083422940098df20ed41dc80091b42049c2b48661076a0ee46d087bb07664cbc465890503061a4426181250b0a256c18989688b0b08841da83b91b421eeca75814f02a613b43a786cd149d060e37a86f70da61d3a09bc21b29d50026093800907660ee427f856528dd049e2da85b1024e00242d585b70f8e156c2c28963140a182409b80210036060a09bc0090f8e156c2c2931b0ea211141db8947026e01cc7854585876a0ee427795b70b2515a60938009076a0ee40458a011b42272c4b3834b2b5228542b4897f1086259c10783b5077236844e5815300120ecc0ba81250d8e43ba228c3b5076e3bd2093c4c700121b1c093800907660ee42b284ff0975049e26384510012156c09344518bd200243a883b307720554363845112fa083c3138805118e1614261812506a205d22c2c7510a52156c2c28a0a8c4f22ac004875108a21b1c0aa84c70c4e1fd450546278ea2553421f89e688a31ff4004835102aa1b442ba873708f60ea43de821902ee546c28591e7100a20242df85e111564ecc2288b9311e218241f086271262168a313c3b3076e1c7c46b862721451ff63fe8805101a) (ReplayFast.packedGroup 6 0x152ca5741318012020c120870705e209f404083b3076a4c5c24181308607085c4e680812b550bc60048217139a090438380810dde0ed41db83b913f2522c27a8a05142a25a436d815d04360bc485890bd21664b4c33c85c7116a22ac352880f118e23e40ba9299113e3182178c21700122734a458a0502ba09044b484f5142a02041f1952c85b74eb49db4217842e020e4cc8969010200842d583b30b62006c1da80830c3201d416b8ed285b30f8c634421784820ed41dc8da10042006c4b4821705e201fa10bc2d9042e285216cc2db05b2253210bc9b10102423c1bf838b042e277216cc3b50772368450282410102002401383b3003613d422189f913d604c41e394af05b24282178ca0502aa08640408009076a0edc1dc806d02ee201445582f1142a13d422189eb078e53a48598783295e0bac96c854b2bfe2c3a178c0812a590b6e4b48241076a0ee46d080810012009c1d9801b09ea27e40988073295e3b4c16cc54b090a11f40a6843085af3b541f08edc848702041da823d87c60f9c85c41e985ae25320c1c081211d04c604083b3076a0ee485990a507c63b5a066c58b0851022e21e8446810302044ac82ef12d10206066844503d202041a38130810307a40c1882d019a020400485ab0b620ed41dc832d1b421b8c27c86c104320d3404589970c3219fc4c681330e1a551c4cd8795118e0e0c38e845110b2225c93382db25ca4a12045c1e9010200942da829b266a022a0f4c1e901020d344cc80250b6a0a6c4d8933505aa26fa0f4c3471399060e1a38081030507660ec89b0830700942da829b003600840418183133e26c499a81d985c626720c1c0250b6a0a6c17782d5139a4cd44df4141a34613e438841338f8a4f52066d29d010224f41a380cd00120094123806f04024b7a06ac79d0ef5033e1f3906c819b273417c893e8103060c0ec80090dc602041dc83b725b20ed472983050fb6053c0fc8201050a4a7412380d502663dec066843d019e0502066c0091ca607e418280250b6a03320a0c9e713d20b644bb4133888a19f206ac1d900121b8c3ed8e5301024a740f48141076a0ee46d08133088a00241828285048e035449b4133829e0ee41db92d90c0e086409981810fbe1fe440988af047a0e3c22292bf128908f650489fd0896202a099c027003606840a683b9076e4b641aa83b5142618344f9853d025e04ca0f4c009060a0a1412386e30fb60ed41dc8da104320edc96c83551ef607a44dd8a0b025a18320f4c0090dc61f6c7bd8305050a091c11c8e5303f2053c1dc83b725b20ed46d0860704320d5411e8a01137a24bc50c865f0e36033c4bf94cd03020e3c3ef881f103a07a416a89111172210436a86d9124656bc46240cf804a16d4067423d80121b8c3ed8f7b1ca6053c16c821780120c1414282471ca607e401285b505320dcc1c9897105aa25ba0ecc009069a3aa41828285048e0bb44c340d587260352067c393019d035600483051ca607e401285b5019f0a641b94081869a0d1c00480812802035406789c5131e091c182828481ab03540c1c347139a04c6177899e820b1ca41ca856503b103561a38219069a020400486e3060a1f6c1428247133624e43db83b5077236840048305050a091c1db92d9132a1b8c3ed899b00362664764943d105a11144cb84f90b121b04464870d11fa1e443ec837d26e2261a066c79d259502060408009004a24f404589bf1ca60c1406a81f9050a27ac228879d150e0dea045c2e305de2672040c9b7019a035449f8441138901be3718340801300242c2404f8cb2550a004c08b010200240138021003601bc4b0895d009e034c222855f029a254c98d853300fe45649c7406f888a022c2af82430042006c03f806f076a0ee46d0808b2bfe060c004802726360f3c09880d3029a04140978217141a253429980731d55085e1d983b50c1229bc23e8ff0826302040c189dd02622502037c08b0102060c0048021003611142af931b00fe01bc48c89d513ba25044ae813180e60f22037c2430042006c045844500fe4c6c2af83b50772368404081830012009c1d9814d020a01bc4b0804f12d214cc5374105804e006c0a68f1080df0f3c1d983b507723a9c097806e81a71ca43e383970ac60d8c11281910ef60c840e9408b87e2022c50c8183076a0ee41218da112da111450e89d1042e2542045c3890102022c178853d0262041404580d3062602040c183b50772283412186591b42013c11e89c885e31794045410583060c4c2bb87b10e3616dc2d580090d960e2434c808b0a62034cac289110bd20bc421688d50da604148c884e50c4d04160c185b70b56002436583890d32022c29880d308364672045c0d30712060c34c87b107e20c4c2bb85b70b5600243658081076a0edc1dc89db01164b6450585312b0a13244888693085a0c0c20d917c81a70fc41c48081076e0ee408285311bce04141c485310e7a14f40c186990f620c4c2bb8081026215a4506865901a504c61db83b925b2152c4ba41058712060c34c8105026216dc2d580090d9600841d9801b076a111498d807f1526162c416462783060edc1dc858b26361d3c8bd460d876e0ee447445e987660ed41dc8dc90b1645a2098c38903061a643d883f101020edc1dc89db01164b64505871b0ea6245c482813106a2259a082c3890306)) (q (ReplayFast.packedGroup 6 0x14ec29a8c2290872ba41778b1e8e8b50bc6d1456f8ade344a190c84b10ce50cca25832117fa344a190c32103ee0e6429481ff1096074406287450af215ec43188831086308a431c32103ee0e6429481ff1096074406288630e89220e0fb852903fe212c0e880c50e8a15e429682ed14c9219ea2588668adf348c23f84891a1a15bc6804867864214a40ff81f7109607440628745041208143cb87a50e1e369418c833f10bb0bb4513484b86460c823a2c3210af21d14425885d0a620e645dd485d909615e42bd8bb090971d14190857b073221723a2c57b173e1d145d3839906411d162bc852d17410c862bd884b0e8a0c8442e8ba70a5a2e7a42ec5370a562ed2190c1ff0a52212c3a293cf0af60c84295884385da2172190c1ff0a5207dc0ea81d310961d1419093cf108614b4431c2ed14d1210e2bd838d18510c86a1a857b1b9a1064206841f1b7e371c6ef847d0a0a51a46148e0d0e8e35fc1908de48e8b07fc29481f703aa15e42bd874510ce218c20c840d1b7e210c6e348678af215f42bd8ba91762112c5d0486390961d141c688628e8b212c29481f703fe074ca1a81d50af237344338419081a107c6f987450e9a30bc24483291ca1219e2bc857b17620e3462048638af215f42bd8c3b1882112c617485d94c614dc538484b8a5207dc0ff81d50f3e1e5c72448438a0a11f461148419c621414722483b898a50e425d482d8cf219ec6f992a51b05207e2b286b9156d20763da92e29033091ca78823104660ed42dc86f4902b1944329869e90271afc35784e4902308643de91e49017071404344598212121422c47fd8b8e12243a3945b11ed1fe61fb91c10fad1fd639395088fbf1b8438741818a6a06023ecc5c90ca91f4e03392068f1f088c06285670f071a840e84753814a18ec14c475189621d3e35d84fc8e7f039401441658726059239ed51d24d506060c0921f2986534a17dc2a105f65122035c5f50be601ac0144739914a23b232fc65f24b5104e9e6841325b11c862a284ef0b2607c49b1471f8bea172c38191eb0d0618e427245f78bee5522004c00918051be60048e588def002455c46f580124d32379c0091ce11b960048e008d5b002435646dd8012578a36ac0090dc9066e004819a8da300246ad46cf801254ea35ec00926251a8600493108d3f0024abe469b801251c234ac00925b91a4e00492828d170024564468180122b1a33fc00912ad19f60048b528ceb002498a462780124552055c0090155183600492708c0f00249e445e980124eaa0a3c009028d179600492228b73002492c431180120c422dbc009265116d600492748b63002448e45ab801248ea2c2c009246115a600492288a9700248d94533801246d228ac009235d00a6004802889cb00242dc44c992261d1c3f787f311e223bc35385a1111512de55e8d61096d11762f08814889f07f422741878f6e061a228c2151ff10cb63dd832c803701e400d444d8e4e4e8a216c5cb29ed0fc62788af6879f1f0c99743c98d1614521dcc7272b6101362e3804c876f088451443b582be36021d9c6dd2ac90ea604d958e8713002494f432d869655ea18bc20f257d0c4e32c955e86071a1c61042f1845a20ea121c34726010906299884a842f15848d441e98e4e1dea0ecc5f504f649ca0d6c4d32665060e1bb83730c72280a098c6ff0e0a1eb2086c5330a7a14e4620408382ce1bb475d93528103020477183e521e102061f183e11dd9006e124922c8013002404185b70b5616d42d895b3088a0432004c08303b20434041801b0f7e020400485b70b5616d42d8940101b6268499782f50126232c4c38453115e091c4cf92d7134a522c4d195c32aba054c03692ab16ed0436226808385de006a013c7bf026d00961f290a08037006c4d88025035a26c2012c081088a569c50a402180fe09fa00dc009021a287400481311362006c10b87c52806468c4df8a050d9e11440f4401b803604c4004808301021bbc1dc8021004a433c0c1873921ca009c59b41838012043635d8a1c804f0ad412f808111f220a4a08903104ee090c76e402580420f8400d4021803604c4004808304be020437783b5077242e485985c1143a1aec85e86790d4223ec3e983e71daa183c1da80810bc609dc815401b842e02042db8027004a16d41d983b5076e0ee485090a3214a006c15a94010042090428192d9062e0a6c83a9053021a1a04178818314390bc64d08847078e20e4452845c8307006ca008081076a0ecc00490a1071a27ac0c183c7142a515c502424180420ecc04083b9214a0edc851824113622874506838d0a0a423c854858b1429008604083b50766002404190a1026242ac2f083b9214a097c37787370d7642bc33c85bf0d3e1a8200dc0250b6a0a6404083b3042e00842d8825d20520ed485081312156414c00d83e51da6503c7a982a1056e267200dc3b301023f1482983b72146025410b80210b62097481483b5214204c485585e107ca3b4c15b83b301020ee48528109076a428410b80210b62097481480570456020c12f83a9003632ec019807f01f63d4a098c009042e020401080250b6a0ecc2d883b50262428417889f9291628141e389eb280226fc12e902905320adc82942f18766002404083b9026242941208707215e11ec5fd8bdf08fe0024013801b12d205341818a1528ae) (q (ReplayFast.packedGroup 6 0x14ae41d8745026a15bc08680950056397423d85bf0de231ec00286a90cf219ec3fd874b0e8e1f8c42584250a5520ee29481ff012a51b40fb80a903a21e5c3cf85790af6105c3bb8a828e8b517404a802b28da14a43cf879703ee07fc6dc8d9d083232cc0e881a7082e1ddc6d98747117104d604a802b11fe200446a88a5026a10646594135821a11ec2be857b034e00cc09a883b02121d146bd48d591fe200404a802b021a11ec2be857b0832339c0d38033026a20ec0848d8f285e3942452c8ff100223e43f1810d012a00ac23d8005034e06a420c884b812a00ac72e82050f4a32e418c833f195e2126a40832f252a00423d4c0950f5200dc01547a9812a51b408683bb0a521e5c2bc857d0f4a1ea438684ff098920ee086847b28b11ea604a802b1cba1704086847b077a21e4401800503520c7ca2c83251afd12de0868529097a4a946c4426b865e4e2212bc0950056025408687970f4a049413584b70f52095c38647a9824a09ac25b92a503ee081401780951cba043423d82090af215f40ff84ff1b123694083813907ce20046fb88ff28c239a433d8c7a896f025408680d1109637cc2568e4484d701b409280951cba043422480d1000e09ac25b85050f521b0404a8e5d0af215f427f8ad707ca385a3d4c095021a212c6f784ad108112de04a8007047215ec13f8a9081a3025408685290f2e15e42be87a50e1a13fc25f4095812a105c9e980d1021a02542578849096e229464b44b78f5203440868095095a12bc9e9884911ae235441d84b711b2101c68444b78f5219e40688579021a02542be93d309fe1bbc23d8c7f289e104463184b718a923660b784071b3d235e6dc89071a45235642493d301a2043404a84af095a235c45287471b7205bc69148a59a3a05bc6d9484981a2043404a84ad0f2e1e7c294877703ee12bc2bc81ff0af6235454147a981a2043404a84af27a6125425696010a521e7c3cb857d0afe384c6868da3190605bc42487a90eee2b141e38acc909303440868095095e12546868da327a6320c0b784ad1ca207dc294857903fe15ec39b8747150633a4726483b81a2043404a84ad0f2e1e7c294863f0eee12bcb00857d0af615fc2828c17186e0f1c7138d050cf231846a5890c8f53105c04a42d9a39a227c27d4095821a02540a480d109620b647058d990a521e7c10287970af207fc3d2857b10760c7419183411a6a360c3bd8dbf06ee0cbc3a58c0117da14bc58242d9a7a60344086809509621ea4424809505b220ee0238279246d0b663d488a505b20434068809509321ea441d874b0b8e043423d831d07c6320c6328b93065e23e43f18e06907702543d4832307c631b216cc7a927a60b6204ad3d3012909168fb88710fc6041c1224095812a0434294883b09861ea446c88e907c63162474c2d9254a23a408383e318c923a647d88e9021a11ec3fd8871027247dc483c16f193923ee086847b18ca363c0b784ca91d31f8c086847b1092091633d8245290121261f18c9c848b171c8fb84cb10ea0d2ca044095840a1e9408685291076130c952833f0f520eb423d857b0afe36646808e0b1b0608bc083867b11d20914639805302de48f409c83550ff620043e688ff0112243470295551bde023c04a8cbf074a357a122c1071b321ea40ec8d350bda015c1978c31109246f4130824491d34f4c46cc8d9006e00c462c48d99a0200bc639483b81a21c1ca4b47a981a21ea4383949701a11ea6b008deb1b3a043423d85291c4e171c3d484c31a0a4a948fb8d8510e221d4083867b0fc623c4265948106961a923d4c5c701a25804086847b0932384c3d483bd10ea23c41918b930e96370a3d4d601006a00c46628c7518f1185e1978e0681a307dc068861704121ea416787970f4a2364086852911d21c3c30a85af29ca20ec47ac419020123a60fb810d0a5215e40ff857b0d8e0c9419481d310ce2a0a068c10d0f2e1e9413e80d10c39237606294e48c2f09e446c810d0f2e1e94068861690cf082410281f703fe219a46cc5cb021a14a42d485cd1075235e64e8747192d235620c81d0918b106466948b98afa15fc58c8b269157514c20248a587c6317a44ec505165d226e31887710ca9116eacd800f08b5210e6f7944f1abd15be20c8ce68a5715f42bd8d8d285e3932190c5c1006e0ef2086c56f064204342bc857d0d7613da190c89b041208140fb81ff0642210c1a88da4864314ac19085790af6283a44dc56f0d760432441c0152bad219e6448d1302de3692421c52b064229fa295c56f0af215f429584811086219c66b85d527be344a433c56f1086175429584811941210ea42852b8f3e04343cb85290a561df42b79433108637cc24583271a19212e1f38e5c908715bca1985d510864f7c68648438ade50cc66e8bfc8a5715bca19884310ce04342b787712866210c6e683210a521e5c0ff848b1a1a476c2bc857b161a14ac29c8aed06fe2c2a421c417290915be3cb879f0a5204342b78776821b0c84086884b28a104362bc857b021a210c29585311669210e2bd8579021a2cbc29b8b288adf210c44e8883286a226c246856e9137348c245889a913b11fc23e889b882e382a441ce510912219e20b8df290870c84421857b10ce14bc5cf82ef1849219e2bc886397420bbc615484b864215e42bd884b16362c72425c5790af6) (ReplayFast.packedGroup 6 0x1e6c3c8870c92330e341c58b228d57036c355431181b60e84060819106c6142c18880610a6624624abc7a30f2a0d4c05c862b06861bdc386483390660b3c3ca879d0172199c37b904292a7017cac98e6492a31e74216877a8df30e842e886f9128619524a5c5c90c62252a4a7c24314a5253687e83e71dc923ce4798f66929719544a3c3a1058a17d44a3494987ce3d92479c3e11ec91aae41982cf0ca602e42dc86ab11e5251e30a89458d3e08ba4a1c7630afd25062bf84e4913b06a43a5889c927f13641ec493d8be6326249dc3e121fd24e626c844107b124de6b3860c926b082488b49338de23dd2498c05f1459045608a8028925f07ec1008122925b15a43bb492b8dba146a494ca99152e2a746468aa09247066c2914921814e00a248fc6dd0a3d247601988010fe2521a48cc11902d1245eab88ab51ce9245603783410be2185246ac22b11a924463d08524921343340d38f5891b700cc047862327dd115e31d86ad0c2909f613e9248821f043c46d400fa39a227cacd800f08ad241e9ff8a0315d616b431c820891f71e9c3cc870e91d308341cd40b58212069401993f10169147628e851b8c6e1012227c51b089d207e40f822e91b32ebc5ce8b73191a2e1246bc6dd0a49235631183af0b8619e490987d6904f04243fdc1a700660b643fd813a8b471d1c2e181a700662b4a22dc5c30c460ebc2828679104e168c44788a308b51006303802908f202f40cd8401014d2316ab18bb8917341e40838fce914b0664433c1950051212e1ce87a10eee0e6a424c02d18dd138e27193269087057c091483b851a066497a82cc905b1f1c2af859290470e2416844118096176420891bb1fc91046208909c80cb445c5f0909d08223f92030c06500c207fa208c5d910463bbc1e193e108f612542539125221e447408484111ee620ec3fd82d9105910464118eef27c244942ec83c3092a443c33c84a7223a11ec208910918c2227c47c8c7b27a6448241dc033034e47d2411c83b10452106256940690771fec44f9407095a12542539125221e447433c8c61105b101c8844823805e05bca03847b092a04e4084910e8fa706dc0ff435f86be1f4c80784891fd51f4e23e847f1fe90d7e1af901c8f5b02840ff47a981fa12da3d2d52b0d95001600287d28e3f001438f45f7800a17da098c00502611e7e0028c5a8f2f001472f475d800a38523a2c0050eb91d060028dfc8e7700148eb46a5800a288a341c0052bed179600287408b6f0014aa04097800a025a2d5c0052b1915fe00286828afb0014aa9457b800a41922bcc0052b2d15be0028e808a570014a15450b800a4dda25bc0050bc912ce002938688b300142db43cd800a41da180c00512410aa6002926e84d7001493c422f800a16aa105c00523d5082600291d8822300140884205800a1eb20ffc005041507de1098381263a4a3a09ac0052b1a2d7a086c0050fa60f6a04ac0050eae1d8c328926f09c900ae79e82771d1100469c986ca800b00ac086857d0af213e40088e5d0afe15f404a942d07c2170409a89f7006e04340368005055211ec25484930642389c709887110f221d433c8109113e200c4788c7b099611648fa83010d4904d6285810d821a00441dd857f0afa0254a168e170e7639743cb87a50e1e187413e8094821b082410281f703fe369419283a31ba500ae9e98094802300ac6fb826b197e142c6808033012a12dc07584b328ba37ac08680111c1620b400282a90812106c6f78e050b86188c1578135063202ccab78d830fd21fcc117810710460f343e6450b800a519415444b78af215fc2234011802214aa259c08f011a210a008c0050552004404a43c18cf60cbca4091d118f50c06107850a84af042c2724135800a0aa412b84a7092604d4705426b800a10741544257800a0aa43cf87970af207dc0ff857b164104d66df8d01197e38146478df2821b0eac1d68dea81a3129ca034095800a0aa4104857903ee15fca5b84468057001420a82a8802312cc9ee40078ba2226a002c09528da001404a8e5d021a11ec29489f70056001c06892a5026a131473488671b120f04083867b18f623e43f18301065e581400841358af202543d28797000e1c34a4a4007821a51ec01580951cba001c13489f7000a043423d857d0afe219c09a8df7096e0c84197887110524e24a168e16826b02543d28205000e08e41a09461012a1e5c3d2871313ee0014015852903ee07fc2bd8419080e07446698841034e2cb41a58afe805702544fb810d0a5215f42bd802b026a1314a8b8103064a095a09ac5790afa04d427f4257812a043423d8e5d005636641908879100600dca3b8d92826b025408687970f4a1b04386402b812a04343cb85790afa1e940158209040a07dc0ff8da4800b095c04a810d0f2e15e42be87a50f5200146398c89005712b4a224005812a04d40038e5d0f5251b4015856f034e14a40ff81f7015207443a28d9904d2043423d80050ff620a4a2e831f1bd609ac6c147458afa15fca2e93e1150229f41e38e168adf04d42b793e1118915be09a87a90a57366419283a31b7d04d604a802b28da1ea472e810d08f614a410287a5026a36642618e0b254a0cfc6c1867b18f623e43f18848826b02543d287970e1a3974086847b0af215ec09a8745107614ac2b785bf0de21aa429a853b187d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4484883e321252276271802b083e4f4c13c82330822114ca538c99136227444c289730c5a0822271c02b083e4f4c13c8233188e245420b82ab09c618442f9896d0cc33a1c7a983e31ea9138e01582790466107c9e9841108a608c44d994a713622672208c20d06850a4e03384e2812f1e7c32a820d130900ae01594ab113a0a4c13b809712e22644015823100f203fc07b84410822198249dc2af1ed919867b682af222d10461158f470ea61984a038411082a4f8424a847b055e3dbc7ba8f6b1ee2262c7b446619e8e19841578ddd224243cc49c893a8cc332d449c8660938b25b467884fe92e3227404b895e92730f64a5084d9240a07fa44ec293012e22744e589c71272105c4e483e1139a271249cc097113a272c4e3829304ee25c403c841713920f844e289731272373c4b68c850266333a4e8ccb5054235624e7c5150c0e029a4e6c05f0841272e04b889d074625c244ec29300564dac44e91fc9383425c88a86f1223122761498277005618c414b936b0142095c04f93f9113a03fc0ff8631052e395c9b5801d004605a43748987041a04cc300896d09b2425a4a4c2d515f122761498277005618c414b936b0142095c04b82ab0c620a5c72b936b013e0284011801d27f2261c10693930e520c7c07f841b03fe1dec0b487930f8a18044b684d91eb50a4e01594ab012e00ac11894a713660a4c7a38753113a26644a4940708221054220847b055e3dbc7b88f6907ca3d9c7b69593092a12b44c88f6b1eea08ac4c5c5e308b5227615682ab1d323e347d183e71f323dfca038415263e12bc24a84ad1f3e3ce47c88521113a3e9a149c097294e00ac20b89cb01020a4c4c589c707ce2722149d36b0c620a5c4e082929397025c155844104fe564c1d18e871eaa0f947af49c99eca0a8482d49c79ee20a8483049c59ece0a8482e49b3a94e520c4d994a49387417c1519116937f0a8c87f4097812e00aca55409781f6107c04b802b137e026420c8081136a0a540ca867f00d209fa4dac9a1133e2aec1f389b4937f025c20c80f501fa452c04089bf03fe541c4e0c5ff04fd26fe5568c6b07ce376a04bc02b2956025c4dec0fb04fd26e629992f8812f00aca55841f04ee0ab401582310472095420c80fd012e250e8b588f3a9b63bec1f08f06819f3afc47980cf1d8123ce1f083e31d85025e8df933300d2025a330c8f31ee100ae015823312c60b3c0718453004308c401042b392862492015c2b30cc209dc4dc899912ea08e44de940708220abc7b883e51ece3db499984ad095e13c401549bd8566198413b89b9137726644a4cabb055e25247b849b9856619844afc3a312e9253674c94891f45250e20e818c8cc30924119896327ea19fc13b82311286198495d922f059a0324ac981f3031a108c040466192860924119896327ea19fc13b8231129a04fc350895f083210748a5808127fa06b40918ee7063e19824afc23104ee250c062894d8832021c7218080928709dc159829f055a250c839922f1d8a564ca9a494388320b0c125824910763d24156823312c64fd433f8277056608c44af813f0d42250c062841d03a64ff4112897d088e1e0499983f114ce25340d690d9130725ec78e494d82460c7c4bc89649287091c13b82b3018a217487146f9863a4a02213c69f0e190ace11989630462263413b8427056648bc4b89593082e1aae1d180818102253487442b392ae0924123824b04ee109c1d0823305020b0c31889871076260c00486f91e92008c1598943082e15a44ab86f90012106c3bd87930f8e111c3c0895f229606b43478ee7063a19862618a670cc20d7a159c2330ad209dc1188101088a110420b841b0446564c3bd879312be1aac19582fd2b8a130c15946ab863a05343478499146d109e118896713721aac16786f5084e24924dcd3f50462092c12489830cfe4aec16680c9084f07cc213818c936f036c16783530b7208dc00b803d25be529c08549b5854641824d9c13f0c0d26c69b582930b3d26a63bd879b134b18042b449a3a94e5292149c29304ad0ed605c82cf01c60b2c04f867f13060ed442e897493433bbc1518ebc933f416c15190f2933b257c1bcc3790e62095a4cdc2cf0dea080404f92cd0535266677782af1d1124960218924932f0d1c529499592d21e6c09949938e5225a24c8cf3d055e40ea4b9c97320bd263e4ab898d859e1bd40fd82cb130e167c185939292af199c4ab498b9d7a0a847444933875a0ebc87b402b926600ac56c49438ba6262c0048957059a261c31889430e4615ac4a281d70ef6052418e813f10ba1e4c4c1868f268211cc4c682ab1da2426c84b84d307ca424a4c6cf5f1d0e3d6c26983e51ea9262e0fd81f30d36073a4c3c5d328fd20ee41d897f0cfd260e4c1867e8823104488b497592ea0ab41558f60926724cc7b84985928a19524b8c971053e0aac7a24983998225fe0ca896092fb0bbcab9497b82de40524bcc35f02de2f2a2f5c16f0bd525de0b78fde92eb3d44157909c92e70a847b6402b805605bc79549719ea20a84828496f9d7a05bc7d840978dda059c04b85e892db0bbc48b496b847209540ff854b0af525a635d87c50ef1259e1a9896292cb439c86f848d1fa5258e05c83b10b712586147825692bf0bbc37d42578466095a367c01f0d9d2576278933292b707ec0f981d292b3) (ReplayFast.packedGroup 6 0x9fc11c835b0e2225f4125823312c6138c1d09407053e10a47a4927d072616ac2c7897e86b300441928819052609fc11c835b0e2225f416182490466258c11883a127ea021c405867f072612cc2c28f4926661e04a6b829f80220c94191837d280e13745334293802209fc161824904960c94119896306320c8c1d08293294e04046239483044e0e6c147828d09ca19fc091846908da16ac27c87110f950a4e008827f0586092412583250466258c118832307424fd433f8293053e0d644bcc0fd09650a7e00881bd064a1c44161829f088a13e226ec97912d10a7e1d08533053d06f61b581bc85270b0c008832506460e8414984dd044e12cc1ac44dd8832130c58184c48527004418c8323280e111400883a907421f2c2808205146e4ccc149916309ba1394091828f037b06f41cd498b85da0bbc53b497f85860924125832504660c641d0839b04520a3c146836b06da07fc272869f0cfe046c34749779e6a0abc80d497592ca0abc7b18f29091a3d724b9cacb068e2f9a4b4c96912df25bc245848d215d25be854848f21c125a68e98fc512bf12247e749579f720a8479b49519e5a0a847d9494f9e460914765494d891e12348a0493b9f6e0a847994935a0aa0a847ad489d8bee0f6a439c8731fe23ab41f18ffc90e721cc1f383e11d4921ce75183e51fd120ee7fd8fef07c63aaa271c0110646174c1d083190462258c40c898d0472092c27192bb059a07ec0f9883306b6261420f841b03a219441cd44e38462174c4b1898d049608e440c837106b620ec11885d312c626341d08011130e1d7c3b5824b0c6213948b1933306e2105c2718a36907700f413b898e90670dec1ca94fa8dcf1bac37384e4905f066c29246378c6e08123fed369118d1f9e51f8b3c8df321cc8a244bd883a12f2332c41d0989195e28084ff09aa1074261435b91a20d6c4be45ef8b3e0b2a2d3c63109c9138e06d83a10ca61114004916309fd0ed6011816886e30e8431882c513090d6e008837d05da0bbc4a7430f83fe13f43a081690966130a155c3a1053614cc15542ad86d6028466042ab86d607fa038c1fb04020e248439234805700441be82ef1e11006e3af876b0409004600880710556006c2e792372466005c7a382990b5a186200dc2ab00e2004492482d3003600f411b85a726fe0a640158f4680370aac03880112492006c4da82ad1375006e15580710022492400d830f055b4ea450142ab80220aac2e792330c3217d44db950085570044156807d055601c492489bb00220ab403e93470556492491985a506a60b3c52b8080855b00449cc82ab00e2004492489b5010201a48d893330dda26ec021809b0bd10aae00882ab055a01f601e823706a61bd4167801f00f90ab61559347055a01c40089249061e250c91985a506a6295c16742ab80220bcc9cc80db055a0e84038801124920c3c4a18043246600ac03491b10b4e026c6aa854b0052065414fc0fd03fd01c6038801116a101c603880110ba618642fa829f2a0101c60088b5100224b3c00b85d329aa4ab4924895705e626dc5f980712576195414d844108360c7c1b883052b261dec3e2808112020aaca81407197e610440388654861f0ab4155894c85673264104862d13090a7e06d8bf3106501c695d94a724d63302015c02b01f626d2015c29f055a41cc83483e701f63b1200dc29f055a46da008c01b29ca00ac271801112ea3d1c00d827927a608c41199347061e0ed4159899900e21e8c3ca8663058e204c387844729ae13cc8dc953f113a0f8c4a8407189c600ac13c801104624f4c00d8f4712ea0c3c15989910456266402883b5268e0e8415a825f059e1bd404f8a57020625fc4a88f49053625f41d685ed0c7201c439d8cbb1eda023c881430f8b5a17bc308899b10b90ace271801112bd06362b489688023006ca55801b005609e4118823329b2249400886150566198c2dc806510260b241c4869b061e0caa008c5ad0b5e17bc30885b1059e1bd414d81fb03e61a6c0c6830b0ace004419542b3859e1bd40f982b280cb198c2dc86650535006e271802b04f24f4c119801b06b625d4623891507460194308896c80cb3d1c2208065113a29ac32b4065a7a626644ba940700ca0abc558816f1eda12bc79546578c2a4f4c7a3844113320f8c4a88a5724c6040400e81f5053218e439d893b12690d6e00d84e300564f4c1ad85ad0be6280c32b87e713420f8c20c899e8caf4f4c14f82ad20de3b141f1841920d10d6e00d84e3005608c411986150cae0d6c57586f886b741644e193d3134210644cf83e30fce031422083d724c613c400f8ab1029a05bc1ad896e8fcf26fc82e46f988324f4c9ff8a030c72082c39d909715623ba44bb8071063a43b488b911920fa19ec20e87fd2225195e00d80c505aa0bbc1c58af8803703ac271802b04f24f4c30182310466097c15a934708a652d43d186570f2a1e7405c86670cc616e410688130e1e006c4c08d55241625d44d98445150a20ec4cc899112a2504441787e719260f8c44e940700ca1be41578f2a92a343fc1578f66913b43cc1578f6490770ab4600949f161d006e06d883b12c20c340fc868f0036134c1eb44e389c653940158279046208cc4c687a30f2a02e41a18c3508362542271c41f005609e49e98233188e105c48a84e3113a18442f9896d12e3)) (q (ReplayFast.packedGroup 6 0xc64203839b06aa4b042128711092a202c0b788331f0e3a3c311845c90670abc7908f15104e3c3222ecf871d2e3a347428e910b7a117225fc4bf10660abc75783e51ffd20ce79783e51d05109623d896d1016125445d436b80e202645a8836b00e200441ca827f237e0ce421182a125e2033a1b5c071013252ac008836b084646fc038827f16a1108e4a182af06710daea53841b0ba6261c191814107360c6441941418446074204cc07129562d44008814100860c941b58099084a02f4211896a81330dac0088325008605040388b5112ce026420f841d12d72adc313496786d60e7c021807129562d442bc81670a96026c20f8999266609fa1b5c41900e252ac5a8827f00e2004411c91bf04aa03f420f89990136280c14a85ad06d615ea0a0c07129562d440088043063209fc11c841f04aa05048fd9333083200444cc809b037a152c2bc414180e22d44a55827f083e010c20c8071237e00444cc809b140606f40a080fd0b5a25aa4a4c2ef12e51db682a82a321b11d8617782d517a11b3e17789488c9f1d844bf4141a82607cc0a0457981fa03d40ff4141ab5a16b42bd407180e20504179896725750e5e373820486db0074367433993423f041f393b485cf16bc9344141867201c417980db136a00440a08397018a15ac7a4948308524e1402e8980828301c4179833901b626d41b68f49041a0b3c0a093650af21104ac9869327320bcc22294a70c9e0ee417346938dc604ca327c2af2492250a2bcc2f3002208347a4844501520ea4061835305ce066c1dc42e785de0b9c008837d0af1050603882f301b60ce41b6820d059e26d49c082f30c9e00447a48445064a4924a858979085224043b681408c9f4ea46aa457993922d6a1b6c339072a00421a9c7c50af10ce603882f301b6004419c839b018a520c9bf939928850ce603882f301b60ce43ca82cf0f2600441b48353067e1a4c9cc8c4686a7004403882f301b60ce43ca82cf06d60da44da91b106a6193c9198323064a492494a887312860db4a854683809246ea327c07105e6036c16791b100220e842d286bf24e6193c0ff8323249226fc07e887312860db615789171342123c4e34353888a1f2a19cc9b500220da4147836b06da0ce41a9869f0d06204c386435380e20bcc06d80b9282a26ea19cc3a106a608144e185790dda01c417983a101b60d4c167833903fe089c9b285a524920f744db946293932d6456f8ca716b9270e03882f301b60d4c16783a1040a1694008825b04d646c403082271386204c19192490e2226fc07e894310e639ec157847b1342245c4e3c2452b0213724e1c9010bb226fe17980fd2a1526ee1d08205059e1b9c2fe825a936f49cc07f833903fd26d60388011259e005c6608395130d26ce154825a93634c849d949a19eee3df41f28e8a933f122c1af499d86be123c8c4499b8c5a1cb427246cf802a1b3a4c8d1630dd213924b1c4d50985138e28091a309f1136e1f383e5225244cc23f912c861f16442c584ef061d0d6e27e859109b607fa043c5ab098501c6043899109c600441918319046608c44b1832510324aec16582cd0472092c0fd82010712048c1ad871100e257544ccc0cf0546250a4c8c27712ce0b2a4c7c6f72af1245e7c48f8107c63a6a427d2551d25202e405950d109e0abc86f90c7104e4342427cf611eae3d747af8f590a0a1d1c427458da03e3fcc1f38eae89bb3df41228f4e897f3cdc157901e85270d7c5e5816f17f5021e00882330462258c1498395010e09dc229898100fd021e14988190466258c11884e304fe08e412582c30ad212fc04341c7890a123c7c9408780220e6404383951e920c9419183a1122e071c26e8777094e25e226ec7c506b5071e043801114ce16343b681c7040a137426a898d8b5625d62599268922f1c4442e88ba89bb021c533858d12fa105426e458d8eee25d43e2885c89bb2f2c5fd816f09ba0abc7f9900d0906408a26ecf2d1e76120c79844bf802209fc161824b05260e547a48399103208cc4b1832309c60e8426e84bf0b1a125424d881f083222ec2208917107a564c1018857034e3e1c3378f968b1b09242c6897892ff1db410249798aca10a225fc233049615a4124832504620c6419183a112f2207c2b28445156e12fc34784ff09ca0a4433f853302461064a534979864a0c8c87748bb9eb60abc86c44dda80e0a4c119801104fe092c2b48963074213743b682050586107408082271cf61104ac98a3690173ca41578fd28f03048c33f44dd852608cc008827f049615a41618249072a3d24192896309c61ddc55b87c50f8e501c28084dd085216361d093f512f219fa26ed407052608cc008827f049615a4124832506321a3c2728291146e19fc45d9332852708cc4b18231052609dc1acc6f508a60a7e00f84208527004440c832504fe08e4125824905860a4c14f835906b61c44278933309b90d66008827f049609241618293053e262c40c83250646138ca038a6704720d6c4be871106b206b426ec58b088e10243c041c7838e1634114435997962fec039816f132e19147f983e7203d0a7e119831906461074a538101188e520c113839b051e0a34272867f024611a4237856c85270a4c008827f058608e440c832506b61c4414f8cfd09e225fc99983931e921e04223429f86b2004419288190526) (q (ReplayFast.packedGroup 6 0x1c401585c90022108c1d48bf30caa1dac3af852b012e16da1d4c181084601c401585c900220ea41bd86110e021c243cf84e5121626121bdc5c906f50ea6015818100e20ea43088ab10022106c21194a706460504367841b00e217242208445082e24dc26e89851ad618b43b0820b09890ea60c0842300e200ac2e4801106f73264a88876b0ebe16da04bc69f012d060620f802a819f0ea439d402b80e24f4c0c0802b019e01c400894a7088211141bd80db2906184c13c8453296a1e8c3ca879d0b7223a414683692be21c3c34784f9092a119424992a686f700ac22280cf00e20604308844107ae108ca538c47002209e491684cb09f20dec1119483028f035c0a3437b8c221a943ce88e90cd618d41bd44cb80222ac419cc3391175060603893d30056033c0388c47088a13fc2e78279117624544b6402b81f600ac06280a9019e01c400883250b9e09e418c83230d2a1c0414286df0742036ca9f8453112655fc3ce85b9041a1a3c2248419083a11142068579258213e40a7847b0de24c5c0c08a831f9e22e426590a883030bbc3858b311892060461e470b8f86056497090b707c642a2378c01106fa1bc4177940b0f865542378c6f105de0564a0546f1907605bc4a78ef682b3056429d852d16551b7e38480c5083203f407a841d08821114483884b09f21a9426188e90f56359c16a84788d2b00ac0678a3480571a540388011064a09e401584530d871e8c3ca870e805701c413c869500220c641428323064a031455886cf0832107422284c509ba35ac4a4802a8d2b02e403885cf04f2114c05e80c300e236ec30a82990be21a544b6876c819f01c49e98071019e031421194a7188e15bc111810101ae051c06d8ab10882498c13c940719e224ec1e040cf80e24f4c00880710dbe1b0c06784230d4a23a43ce8441294e311c38386e10c26184413c86f1296a0a342dc8369257a1a3c269922d0cfd1bc63ce80110cd618d444c46df80e24f4c36186e100e218440678c4708821114aab8a85078a295cac980710c060044192870f06461ebc3ca82cf1562137445d83eb109e0abc4bd46c3819e1b7c36184450a021b7c62380711b76173c13c86150daa33c42f9896d10b60f0236fd3d300e11b0e0388c470b0a173c30a40cf81f6033a0dec6ed0c4d033e0de80c3017a14cc0388011019e13cc30984f10e121c1c8dc841d0882212c2bc86a511d2353c0bd80a900e200441be82790646224c6b38ab10d9e1374a8e845105262f4a352c6130e021844117873b07360aae39687310dc9033e22280b9037a02f406180a900e2004407e80f5083a103435280cf08a64aec155824b1b291a962809525057a147c393839a8cc32f0c8fd41bd818602f429986610dc2555c1e280710c0600441928279279623ec3878323186a2a143d7879508a62ac426e857907d606f43b6897b02de1b0a330c0c3017a01c429985850c2a173c03845858be613aa271c14300510ce6191884f06720abc80a43c18cc20abc8568edf07c642ea04ccb03024501c604c807116a10a8634f870a813301c4a7282a10022211440582a1088a004419282332af202643e2813309c61e9c36f4099813209dc150801106320a1419180f701fe01c422284dd07821614378839b073a19f40ff809900da01c455887c310651616150809904ee004418c8285064a256411980790d4a0dec1cd84090542026433a83c1101611144ac957901ee03fc03d80790c7a029c34f870d0f3216142b384f88d4b01c4558844509ba1f0c04c80ff00da004449a83930ace138c3cc86a5029e4b8449dc2ef178d24d60388ab1088a13743e1809901ee03fc036801107360e7433e81ff1067053c97082ef00e22f1a36fc6df103d202e22282a101320f04008807b064a174c191807901fe03dc20b841b0de2202c3c887c5130e20be1bd839a901755e4271870d2346130c3cd87a70d3e04d4317882e8de319d40e846bd8f3e195226ec2ef2a090dae05d86bc854301c4a72844500220c9403883c10542137417794ad117629d4157836a89bb026413b8071156201b4008837d138a13fc67882ef295a409c0a9908f17dd0f0604c80fb00e2539216ac73329d90a8603894e5082e01c400882d50ed61d7c3b887751016026413b832306320e5497882a1088a02643788a61126a24ec4b6894d1b620f02150c0b9040a0cf44b68cb10542355a1e0c3c112ae13741509067048a413a1e0c83312a2258c150904b078240924b1cf4b07823cfa419c3e11066091482682a11e9920ce7da82a11e5d0b56008809900f2174c4c394fb06f60c8c405839b0cea106c0a040cf80220df417782d5019d202e07d80988de313fc4b1850086f70c641bd8199032a19fa25fc19503fe04641bd43b5803a0ed222ed1fb266510962d59268884707d4103810086d73e5c3788f9a819f2f5c57c8bd5194e2f6204cc071002252ac04c8c4706d6033c222841708820c641918d8b067e47ec37583d709fe2ac425f88bb0673213c0b782af1e39033e1b58071295602646238b5100220c64119827f067e47ec126824f0dce0f7419c8423054218c4067436b80e252ac04c8c4716a200441b59407088a105c20a832504fe46fc2128395156e3544099896d10b624d2212c07101320daca55841700222d44191827f237e12fc55894a7082a0504a03847b064a) (ReplayFast.packedGroup 6 0x13e24aac9551555262653c834715c525fea0e8a2492fb549c873874b21bd25de4bb8aa492f70e345454977868e2dfa4bac011120525ce1f190b492df1034860495f92de3f144af8fd491ab28945258a470c8628ea176d3ff05da355234ac5e311a9009685580251da518be19e833b0dce0804317869492e3292c1a88a2492330e3448c496d8656046433f491986fe29623e7c535187d11c62d584708cc33b7c131903289c317349ef44cd808e4b3a0cfc01f033d05ae0b583b3888a0bca1aec4e112e90d06ac9834084e317cc21e4269aab62d020b5c01112da09c43888e2d0d221b0435d86af04d22d245468b4b168a2d3c10d85372aee232c45788a905e60d741a29249146e0f141d9816f02d649b40978f191e1e133456e8b470cc248e21d9c491089247cc999844106810d7600990d707664852134c27112da1c44008826924921f3c1a2835d266628da138c96d00220d3c138891892db0bcc2e786190bea0472227c44f03fd22c629584e4868333c41eb92f90bf60d02134c269116109ce18e908a84d309a41398eb484d309a41338f1a84e709cc133904492d70e341bf8abe833f00740cf806092d31b9c19e45998b32204a4b3c5cd17d11aa62eb92328d4700c401b8e9e8b3318d431c820a89c71aa42cc86a28297052c2714919969a537c30e90d690cf036cad6437586ea0ddc1468866922316cc48848b9aada353c4d245b5823216d2425c919174e0e3c574411da962024c2294119823204721afc84b06be123445c470d8f4e1e643864963832615440a049578ba21e7c3ab8654908b19bc8a2444f889e211231bc7c50e1918ce319863692a3024c95d94b089931234264474581261d121d9c09329624aec5f9947f076616e4150494f8f8a109a4a6c7c50ef50e5e1cf839692431a844904949860a262249fcf95034a404249dc20d0e8901f601e943d00f909162478244926f48bc7a4919e8de31b8c2f44345868a1bc249ad1432026123c8ca407d80fa52c2492c05f2921245e2ac84c488cb11f48c243f188ca247a1b9c3f12a3a0dca150c7c5054124462d48654921716e41674605806a1812483c847238a34c20acc58102b11ea607a87a8812b194c04a481186a2204247dc20f11f508763de821c91271ef466646818dda1a02396c01127e50fc6396889282c305841f842a984720aa240dc20f103523ee0aa921a91d3125c65140938022024a1a7c34f22d92136706884d1c0d22ee2a5833e917312044cf913e8cbf20fc44b865f26060a041f7863c8f631ec497645278dce0d0224dc5270936235a44dd0a9216e0f8c76d44638dee1c3a035c5f10be6140427f853309da118c035411d823a07fa44cd1f926121f5a449c30d06e90bee15b82fa90bb30bc1c18bf490b716ac48f484f80f6145429984b309d9212e8c4899d22720d7a422c4b30eb920ce07f80f703fd209e4c8820485431a7c15087570409202e05d80c100511ffe4b88749262d0d161a6834515311eae579838f17811dd61c08b948edb1e743be476195560e0c54d4741ab322eea389c13f028a00a2385caab071e29e21a7c34f069a2aa2378ca8d068e2cfa154c25505511b7e0cd85208d9f07f448846a58902209a34ac1f9014e152a347c6a10e81060e1828182828f15bc0a3466b82220532300c6e90c01066605386a103320e6a2f2c6f70ef1130608884b3098115e638693e10e25020e04184fe87bf16942d786ca8783028c0cd8404866b498c1eb801509e246e2177c639052d07361c581cc85db18e410242ad800a24fc0ff42a39e3a39ac8c94293803a498a0e6c37f071a2c4a067c297052a16b419a407181fe03ec33a938280230a8c03893d30021025e1ca8cc08057535c22384f30781004604b80cf00220c8c038827900560df42bc83a105964cd41bd87a30f2a1ffc3b887750e1e25f40e684f514ce501c4b482ed00560bbc4cb4097802200ac06780710b9218c4a3f876b27f21d7c29594ab12fa1dd444d82ad064632644c28097058e073427984f514ce501c14983c1881616441dc85e4867322641cd42af81420f7a067c0cf054700ac179410d8e3e1c3a067c02b0af201c43358613002209e4067897d067204342dc879d0e021c1c9a3832327a60c6434781c5039a13cc62683c1005619ac27a8a67002201c42bc810d268e13cc626870729c6262c2c582a30dbe1bc44bb42a3922e1b3c1579022839b01c4015857904f21a520e2c495280d04361d082cf05961cec06f958e819f15e4008807104f2224c9a3866b0c260c8c9e98611074200ac1be94d9064a010c4928319073207140e6839312fa262c08689810d4a033c2dc806515b6299ca03896905461b7c41d86f189121d1c7f946df82de123c2468ef685471b3c7dd82a320451b3e0b78f2309163bf2067c3a1019e0b2a352c02b278e111a335c0110af202e4038827905960b3c06f80e30d4a4d1c93182011126173c19193d30cd600ac6dd8915053621741b483c1280e12543c046a58cd600ac4be833980e200449e983388cd7004401580b90af201c413c866b12491a569a384468cd70b2c1c98dbb1aa915e601594e4810f15fc043402b8af2036c015807124ee0b3c2fa92648af300ac5a844dd81420a6a265c5c90d790ea62e5875b0b6d06062fa857a805701c49e9802a812f18c4a3f889b0d3e1dac387402b8302)))) (q (q (ReplayFast.packedGroup 6 0x1f1c328865319820b44125894112f529e69de8446945f240c01249ed85a635a48cf446588f649a4232465b8cb62d924e8c1ab121d0dd633a807c862b075c49f890e832b065404985ee832b065411882f2832b174c1d08315032a1e543ce85b906860b1c359830d072a1dec9c983750aca07e44e8832a832b174c18a86f5032a28d49c98986931308e49a3490f826e29e2443c871077904de578813705ea2b7209bc1370126243c509898915e61ed63719336826f27b45178aef066e2bd43da8af1167a234c43688cb10a6086c049890f1426221c579845325760df41c182390496091c5728ae3051e054c1998813248604da349c15310390cde19b89ec86a71a4c1a94337945e2bbc57887bf167a232c42982f515ba243c19b8af28d271c8c39286e50d250cde0498a130742036c229824704962b8c4c48153066e08bc3098132950305549b04a7f80fa05aa517ca7f05f22bc2487c09315e21ee43048a1305f20bd45178add08a608e4123890f15c529fe2228a2e94fb01e403e475584361d540ba44638f8a2054328846284b309645e449858126261253bca11145a04bc50946d59b76172464c86d52bcd29d682a875321810fae10d83ea94e31b1c2264a6f94de0d1ca9e4a6f964a2e023b6c7950ed91c862e4894519310a1e2f982868a8b151422f87210b261e6caba4a6b8e9a1932534c7070f4905a626c816894cb15ac0eb4a2389a618024e2ca231716457a4cfc2e910e6123c246930e92f71f1c2af86531389136e4cf84db12f50c3e2c88061061d298e8478bb689c71d1c2718d6123a929862b5877e94b31e4c5fb4147988e529c111814729051816302925094a712ac257842894970a6414a86392979181e11181d5027e0514303493f94964e8449f4a4b9fbe3db40d39112947f00445b68bb694031dac3af8a0082d3019c0b44a3580460c2c6604a0796e60b8c5df437f940e0e2c1bf8b06946319bc78f4a138022284a09ac4d7026928b6008953c945300441718ae107022d8a513c1a51efd288e2f085ed208928862b287f512f128460088a10825700440498ba308a604aa3fac7f50a361dda50ecaa7176e286ead08bbc8c0f181c0dd47798f2a1e743bc4a198f8e1de22fbc5f707b9285e2b683c10851285670d91fa942752a457846ab8d56009229ec53d0a7214dc57a4a1182562e8a453c8a723dd283e35d86531409283603480288a7b2eec29e8aee9417459c1f2919894131c1c30e4a0795ce0e045c34a058ad225324abc9a109d924be6fd892f229e170c8a6492f8b7a16fc8a84845908a450a455c79926551eae4f4947e8147047c05145198f361e444ab40a381461464455438d8f560e341c58b3a8e5f01a41eb8c4d0b5a0a6c497451fa79a3d2414d872f0a3d13262e184c88a6b4e7429a4a038f6a1622141c093050653924fec9fd14952806328882693ff024ca7283a1040927f600894cb177920d60148835019127ee51d8a4b144a553c52349b7a76e4d6c96449b5a11e2e821d6c3ab075a449a4cdc5710aea15dc606473593361cd24bdc9b7136924be168892f104524860eb91a9027e248241ac6a102450996132883485c31f1c17046358f9225ea163c635058d1476051851c861f13d418744578b96115a0ccc01d033124e602f893886b70d6c73d431181760c424e7c07b139d126e36e849a866b17cc19a43a98ece0ea2032c0651461116e23f845a92c325841bc47a58b961e922f2c7c50bc914d65dd8bb10a6a2bba46ac903047a235226ad2c10e4e4d04660447589aa16a423a47cf8f9e2ccc59d852d165927e669e8bbe814f07e410080a693ef0dfc58449f593e206ac0d48f2893e752ec100936e8f9f1f3c29d852f188927c67e19099034e3d424f7d1a7215d27b657882f9145d27ae04985ef29c927a63188bad25e1279e52082f91745279604982cb29c9152652382f9176d07a63e3854903d10b1e16395ac939b091c6784389871216e416649a18f2626824cfc99f248d1b9e373868a90b70cf419d879326851b3e2d786cf10b51356a18819313990f360e081b90799113e26b84d5089d278e36981532a3526963c989a5264d12ee1f08ec688f312ec4ed847883db43d40f69100939710fc1ec45b1a45e272a071d53f01c6039c1ec43158b620c544ea49cb9396564c2d2928693c3127465149df89de4d3a4eec7570ec616da4edd289098927660fd843c93af069c0d58fe293ab0e2416447cf8f9e312a347c1450d1d274e12582c512890976205919e81cb039412e49d18376220a4e6c475286216bc46b49cba45e564c2d8951f05910dce1b9835e93930e24166473f81c21cfa06ac79501a908463c982108387268427441bb838606ec0ff40a7814e14ca4e3c483230127162b4877a93871c9c8ae49bf834a3e724ddc4f307b126de8c589b688cb11948bf49b7a27611fc8a749b5a33645242419186933f30e4779847f1df911962328489133d1196232914686e7509c5808372847f08fc7f0408b8816022a4d2c79b0f46209a4d0c79b0f461e9c413499f88fe44da4ced3f72516402c2418ff085d30ba47a0913307ca453a0e3c1c71ef23e023a0c741071a0e2c59a499981de55ba4cbc5690ef11eb604f87ac93230064a62498b85aa1d4c96c497b8dc2545216bc38b12f508f69008f5a804b009411e82d68f2f13543cb43d387a6) (ReplayFast.packedGroup 6 0x261c094831180fa09dc0934169874218c412589d32b26002428084ff08c2255a094c98725e20e5418883890ca618c414c937f000e04a497880a100464fe44f480d5088a13fc340830d09ca09dc27f93d30c0205a44194389a5e204a4003872907110c4697887290252001c1888389872a25321bdc9f513e23d740d28fce86234bc41ca89e9063a001c094831126da4fe41c483a5082e1d440f8837b09fe1404261897509a600921bdc4ff0a020dec64c86d50be612644ba8a1313ea226a1d2c2270ea104a609483898c620a64050955b25e104a631893f905320e24549822702510e269fc893b0ed218c43d186e906690c464c3831124be4bc2188c98707120e6406d89870446001c318925d01aa0e9418882ce871315ac4c34007930e174431880070d661392003c5d10b5e1d8c3ab82a906fe001c18f87aa86ff036c48543358ca615a4413433189d2139c2fd83da85df38b469d91b882e3243c29e8ba70a762e82087d017021e3fd41bf8eb102e20cc47d64171821e3fd41bf8eb107ce40842e7823902e2347c1f190010be6186430a85f30126082415582ef13024d1c93141719f760cd47d6810f1fea0dfc758803102e2408c00882b707c640042d883891e760234a2480ef1d9d0e260b8902306fe3ac40878ff507ce40842e78fad07c640042f99507122a3f540088d1f01262d84133832f083a21bc5b9901d0e9a3f9a19ac37f1d62043c7fa833187ce4084145c5cf2c05099e2b4820882f310d4a50417186fe3ac420f8f3b01de3f54136801102e222ac5198b4b02f2529caad834482e3024c20f8f3b02e2174c1bf80111a3e09e41338fbb0c62261c39085f100361d147f38a6513a24072133cfad01263ac479d80ef1faa004414082b7059628e4623891514dd05c60878ff506fe1a6c75841578ca619444d2801a821f043c1338fd4821f105c8118407200a188c1d7838908323cec04793d31d6200b420a901d1a42055c80080532492043c7ea82790b363eb400880ef2ade47e421787e90fd620a48e687cd0fca4e24acd88e700ee0cbc198850902e20a2a0abc38927a63ac420c8f3b005a101c8028417204617342f98615002203bcab7842b066a405a087c4172046101c8028623075e0e2420c8f3b011e4f4c758802d082a407469080531faa492413c8fad045617b400880ef113247e4338866d0fd220a48e687cd104a4e24acd88e702ae1b5c19785070a12043a133c38927a63ac42e6825f04ce2fa47d6438987120dfc7584389871240844958417204524ae33785bd01de00b400884071132401234dc3e720410e2620c8f3a86ff01f41bf82771f5a3f541d18fe7012600444378319065e0a145c082f905c628ec2298b6086ff09dc049801127a640841bf866f0c12408c20b8ff507c2400402f842108a641ea1bfcfd500222a9c1a88bbc852710248cf415987121bd412585a681930a4c495404f950a2c441bf8b0d009e1bea030c15929e901060308041019109c61c882710c2904fe320933a80c30c7419180610bbe09e4a72813f037e06dc1ab80410d362afc25b89d488b324645264061808204fc05f802906ae06dc0df806108b22b1413f88b082c7058c19d4459836e04fc0df8357017e11624b5c96b13de43824b5c96b219a120c854496ba34e11fc852476192d61d82562c1bf06ae06dc09f831d0646010455f80bf00512afe03089811ade1bd226dc4db14cd24064808024957712bca034ab98e1a240a559c3a129c90d5e20e8ab927fe02a420c8ab3065209543d0839d0f320e84191877b157636d46c88d571af21d2c15b835717992aee9ff825500222aec1978ca9056e359255dc3a31af92ae61918da9074637524bec97d213e42643a3909c93bb00d471540918352122c01b8090934717444ee44cb8b92544426586148c0f268ca538c470c0d2ad66aa84dd039d0b1e04f82c689971c2438084ca956344f48a884871fe52a8e808816f1e312a5e31887ad053528a651486fa880312cc2004a27944e3fca54ac19b08ed192631292130c912a4e1da87ac952319e46134a8b8a3a2652411c023002e0a344114a878baa12b40224a2f8be627e62e59418935700ec5f5427b84f601f24cbc09308420db4a72497b802227e2064c0c901264fd4a72494184ee0654a7248b1823a0b4a455c2f3130e25423a8c63126da567a0bcc11d00fa00445a08951050218c46aa91ad0202311ca418227121e2d241c08179211e0bf41a28d8b069d0c062e5870709520c04af64563811e51cc98492fc8a3b1f143088613132d0f564d594f886031d943ac857f1161074e6aa851c81a70c049df856307321dfc3a780d3277e16442b1839903a60c04985876d03ae1f1c06386a10efa07ec455877f27fa4884279844f07aa13b23a7c6c70e9d0f5636386c509fa0f542b445578eee03a439287230dc90c061cc83008a3b0abc0e8430181a6158c168c41f03ad07260088a2e81a7034c20581c8842f10fc70e41c981a6103406993bf0b221f1c2b1839903aa1df421f851c831f511c1de40e992b21dda069c557277e16442b1844501a603a41cc821703aa25040fe818f0652133406a82d129c903a6222843f0ac6072420f80bf11561dfc98593db0ea2010429984ed0602295c1ea869b01d11d462b181c9083e4efc3a8877e858f563c163820492831dfca2f842885a3)) (q (ReplayFast.packedGroup 6 0x73c7eb83e71fc63f0c1f1828b1fb2114c5168441068209620e7c01103ea10642228415176e3f840eb81cf121e3f7c29c84ad174507d6049801101d602547f2866f1fc64f4c20c8ea11e5600b42038fdb280e0a2c1ae84531f86043c51684ad0bd5073e08780951fca3f843bf948e812b106c20b8fd7012a024c0fa8445087e53940e782cb16aa3a820fac0951fae001c179843f039e25047504095812a3f84008841f0816111c79581d71fb610ac047890f03ea0fd42978a47176e03bc75082f7002225045a441f59fb6023c00888950fe62124750894113d902560098fd71fc2004407580071f62107c2058f2b03ae3f6c01a94050fd21fcc8e591cd10f2211c698804d056e140c8c1810f1f561a1c04a82e300c1073e1f383e31fc63f647ef85f32bea13cc64c40cf8566004e1d094e5019e07d49e987a70f3215e40fe81cf009600443d0839f0742111403c9407120628fc6d48013095a12bc957878f273a105c3bb41f5819e081c0fa83a111ea53920fec3a105a6033c2ec92330669073e20a80cf8f421e643d389ff019e073c301825504720e844de88b0819f073c556839d074207f455983e10882033c14f8d9a83fb00440e7860304aa0e7c1d0821f00da28b414f8d57056e2dbc5b086090ce6054c5b882eb0e1a0c7c0fe421f839e180c12a8239074209fc21182d283fb09541ce83a107460adc2f38d78839f119455687a1073a1e643d383a1039e004410f8ddb1ae20a7471b93ff19b200d49788e770b8a07f44ff80eb145a108c222889902a601b451f829f2a510cd603e8422843f00441d0821f1ab22acc23c835711ba1074677890f035235b210fc3a127fe11e4a7241fd85620e741cf8b7507020e0c2b141cf839e0d5c232831d03fa376c6be8479043e36420fec25508ca0adc00883570f420e743cc83a106522d8c0fe877b0ad60cd20fec46504aa0e741d082b716c62dcc1c184b6839f119412a82b7039e00441ce839f074228b446e8259145236420e7c01108ca0e740fa81fd0742073c5b1890f070212de25f8dda88cb119425b84bf88f22aca10fc255073e0e84197821e896f1194191837d155a4ffc19293d3096e0a7c67a44b7853e0e84516801104aa0e7c6da8d5718ce123c15b816d14222d8400992db211e2dc427a8a3e853f0e845168011073e096201dc03b09560a7a23cd3d308451196008839f1b5a0c9455c429f853e0532230c4611fca3ce40d5901a88c7069c79042898c420a22230c461035206947cf44619ee6069c88e442f9dee3b8c20e81a51d15104633780ef1131100e20181a9034e3dc2201c9bf22350ebe0d283ae87e3247447643b98212229a1dac6a522110ebe7cf87491f410eb688991172232440c1d2c5c309c50e5e019889887133cdc80c801113ae243a1b5cffb07ca40621aec62323f21fcc477888b082a3f821adc7f508510cd61c0890e80e301c403e42c7840e0b1a188c5c50fad0c3e1ce84be839316bc0e441c383e2070a186c3570f510c261ab84b6826b1f1c09a40978a6e025a16bc4ef0a8903860708402855f0ebc1d64199837e0d5c3e94017802e066214bc7970849094e111836a839316a41f841c384020d720b4c2d70e15056635c956c82af0d049a941358e4e4c62094c675294d042e3718626812f086c97b402b812e024c2af8135081613540278591087e105c277802b0f8e194c00381292b26042c26d4135a7f218c432989a10f8e1d5c0498204812f024c3e38653009e4fe4318809705324bc439483970b222a4a04bc653009e4fe409a859102ae0b0c04b87290ad233041298a92812f105c2af87c70ca6013c9fc86310ef608141cb8097055e0c3c1ad4157826a038c015855f0f8e194c2cf8395135104d63a7804e82531f1c32993f90c62209c19a86010e5213642c88a9682174fe431885f90b5613941548729152e46b409a40978c6200ac329894e8057157c3e3804f27f218c421f85910216252c09484dd19822a5c06f802b0f3a17ba015c43f0f8e194c00385b70a561aec38084f30056169c18483b4809f013c0f989870f8e10fc04b810b12964fe49a486530b6e14ac23141298ca61ca41ca85b70a56283a085d3f90c624bc4a5187290a561c8204bc04f03de261c0f8841b0ca61f1c20b843f08161354085863102d64fe41188127052e04a404b832906461dec3918158825317e413f41278e520e54af8877a8217008c51a93931981025e0b586e70f8e025c3ae81c3146e15f41ec87292542007439740978d8e5582027c82d130d001e222804f0ba651fc0038097041a1dac3af8631055e4fe45008397076a20ca003c04f0836174ca3f80070c62107c9fc812902160c4414b410b80fa01e403d821101fe49749e9871110ce1ca433e93930fb6042c2da831d12ea0dec509404f8ba604a40b5815728fe18c4433800702d207bc0f886e7009e0a64978875313d2008c18687290772105c20d84e5129a049c2c285f508f21194095412782d609fc8df81c8809f18c4094816b10ce05a40f886e7044607bc0ab947f27f218fc09389d30496169c0858441009e25d484b41578c624fe409485d328fe10443af876b00360e5434f8cc10b3e0074154841702ae326451b4169883e0402094c445130e0e2409480db000e18c420b8093059e107c62386530882251c0b495930022253c1a780248713) (q (ReplayFast.packedGroup 6 0x102c20f800f199237b46838673083638ca339c6730e960c8c6e245c992224f9a2dfc4170816107c00785730ae21af42df8ded091e1a6a2dfc00f083e102c20b86bd0b9216fc34786d50b9216fc35e868f0d3d1b5e2b985712b911af62bb85730ae232f4664848f083647dc66a887110ea1f8c8e688c107f60fd41f985411956022431081a9053632dc1aa8369293a32b22e4c6d70d7a32f46648cdb0b92106c8fb8cd510e221d48e688c107f60bfc655873728fd1af636b85730ae21af46f6869b883647dc719869b10e91b5e24786d5891a106c6fc46bd8d3e171c333469f8ae615c420d95cf2bb637e234dc1a72bb11a3e24786668ce715cc2b8804d09125132335c08f2b9e47b44244667ab9e480ca3a464f88f6120c05b8e471caa045c2c78296884313cc3e487de85ff15cc2b8853e816f12242478d14801f003c73f84171c1200440078e7f0836107c2058e7319ca38fc04780352b9e22543f980b70396069c6f18323021d003e2bb82ff27a6326c0078e090832101c6728e3f005a18ca007c00f05fe4f4c64d85cf0aee17140188e670022108471f86232ba2473443888e511ee18cc672841d1ce629ac0fe83231bc518ce0088998884317cc30a85770ae210d41eb84f3172d0bfe73e82ff08323824008866f0c660c4618895d085ff39f431f857719ca0bfc64d83e71cce382420381c5280e38fc727847b14a60fdc8e3810e85ff39f42de800f0aee00f402f807d04ee36dc6a980110cde0bfc6ba864f1c12198c71f8435014a18ec4dc83c10afa1082331c3f706234704188464f8aee101c3fc8e3e801f15cc2ba85711c4a193c73e83e11c12399c20394070832034425784951c7e11ec672800f1ce5193e712864f19ca106470483e327a6326a327ce250ae615d42b893d319360f8c7048e67280e105420384af092a11ec7398e3f001f043c72781a7001e22f42a04633881a38fa26ec6390a050b1640a813283034f4c95c818083230b141eb84dd03224912162c00507b1095e12b801117460bd45a242579422095c04992bb0256004454f82391746091c5bc9513174a0b14003838b049647842f2c8130c7204c2129c2532905095e508844504ae179400889b48bcb2064008838b96f20d1c54f42c994623c8212bc37d0716114c31986670cc6212c164819104ad0b26425822301b60b24229866306fa55fc96f8761156a520c2db812500da053c222885d0f861f9a1c5c37d01b608e4125824704920e2c2f280bb04ee520a2f2c2230e26166a1c5c37d1096193c394866b07162de454f95fb000e0a3c2f28a19174a553c5d0466b8022243a327cb89071627da319c0db08a60b2400387788c33263c29e46018c021b1ca03460781260b34a7246018abe1f1c20b85d9088a49243bb87230e4a1dfc1ca892d1a9e5394181c24b060517e6077891288c73abc2318e988027004c72045f7802619aa2f7c0131525100600984008997004c26542678026099a2f5c0131345179e0098606879b004c1e645b780261eb2180c013060116d60098a008b63004c4c245ab80261c822d3c0130bed051e0098146889f004c227459f80261a3a0ddc01303750a5e009829688e3004c238459b802625b20e1c013038510960098424833f004c0cf459980261662260c01309810466009811884a7004c1294519802614622c2c0130c65006e009801a8aff004c427457d802620ca2bdc013104d0a8600982a0855b004c156456f8026193a1d4c0130751021e00980868303004c0c04569802622722b1c01313651516009881e8a7b004c4a2452b802624e2002c01300091426009871e8263004c098450780261d72281c0130e75139e00985aa89c7004c2bf44dd802615f226dc0130af51356009856e897f004c29544b3802612ca25bc013115908be009822e8417004c105420980260822088c01302210816009820483ff004c0ff447980262632211c423085a04d2232c707092e1e92211c0130b1e1c9c09a852b0b9608220dfd36308be52620dbc013036e1c4c0df800487f30644af842c580260b1438f41fd891607f21d0caa90c122a9a1cfc4ad25dd0e7610092e68607562448541cd839a0c0a1aec3fd233d0d5e13b8194866b4edc42a88b3101a4b541f292c88477086411d43038eea243a17bc5b925750b4e13682611d39083e1079544821b004c3e4863509e6043210ed4e1043a0bf4348832a859718241ea42b38026134c181429f84be01f414f82b31d6e098475942b384de3aca14fc26d1d650a7615888de84ab004c2e487030dfa18443cf86f70d79081e9998161141902561038fd704aa3f8c9e98ea1002202547f28419082a3cac20394071fc203bc0168fdb0c460d748fc810f0fd212848e688e71fb90996250810e84ab081c7eb825508323caa12ac2551d4202547f285bd0022081c7eb802d080e10447ed4255812a3f9433785bd0022081c7eb85d9080e106420a8fdb1e56188c3eb808f11ca47341fc918328aa3f7a10fd1cb10520992103c2071d42087c7f183e11fb200f402f81cf00fd087e10393d31d41081e0e783e307ce3f647ef8fe30be6173c145861529ca4d1c07184f3088d07f6244810e83eb00b420841cf8126004404a8fe5039e3f5c2e280eb03ea3a849e980fb00fa09dc7f18f2b04be114c7d5866f006a0bec44c8fb10ea63f6a0fac0930022) (ReplayFast.packedGroup 6 0x28a0c7c00f0b8e0ef443a88c100a6574c7238e331c32001472a40ad801e171c01d800319c23354051c18f2ba50196018803718ad014ea3595d0809b00ec001800f083a10246708cbd1992188cae891cd10e223948fb8c9f064632dc00888de8077003c02685c30076014c01a9227077a199c43a88c12ba6019471484091c8d019601d8053001e01342e186670ae615d42b88065015a1024683849f1c5e162c6118c1f0aaa028a09bd3d318f902b601a85c3077a21d446095d30cce02b2032c00f009a00ec02980350b860ef443a88c12ba6199c03280ad9c6602b472a4065801e013401d805300ca170c0928667077615dc2b98409026e06bc2c5843f122e30120d7c5730ae2308c2498e2e826f15c42a3854d0aaa06bc58e84410a7e2e82032c0350b860ef443a88c12ba6019405684091ca902b6002840905fe3862032c0350b860ef443a88c12ba6199c2b985711c6638bc249858b1846154c617405380a601940568407038a38ba056c06500a600ec026800f015a38a422a88a1117e574c20a8e32815b101c032c053001e01346f6806500a637b401d804d0006003c2bb8575015a37e43a395d3117a230443d88eb157a357409b8217026a0ff4608845f181504de09b83fd035f15dc2b8899b08be301a09bc0a50c7615cc2b88e1d256a11046f48a6d079a34cc5678b5500e631c2056c053015901966f88d7708e5014e01d800f009a15dc1fb88911182574c0298df907de02a400185730ae201944bc85670a9a15646208b291826110429f8bb080cb15dc2b980650a8e10fc60240658ae615c46118553185630bc3228ba080a715dc1fb88911182574c451845500a610540e28e4680a710542bb83f711222304ae98e548077003c23d805300760194aee94071bf1019601d804d00ca003a056c4091bd9019603284151be901962e18577091e344405684091c5e349c3a48064815b0ac4032c3231ba100ee007804d0b86287c0328137007615dc20480ad1bd900ee03281370b16003c02685c30aee00d4913848f07fe11ac01d8409035e341c056c0111a4d00ee2c581bb1c22342c01d856b0aee15cc2b884090882154c7148a6d165202b4693403b8b1606ec2b9857118820f8c2aa844100763202235c5770812134c7148d0b1a4e0ac41918dca87ff15cc2ba85711876154c61943cd8aee15d452a41af826e11ec69584d7035e011c5f541bb8aee15cc2b895eb183906be08b858b037606bc0a2873e835f15dc2b985710aaa304a09bc065143e014c007804d015237e405b8035244e391c09b8c8b1356000caca8df9001e15c400880931776193c2144137806a15dc1f18e19000a18cc7194065943e014c23d800f009a02a400187490d3201946fc80b71bae00d49138e47022e37e421480051c3204dc22281af07c6322a0d7c9ab23fa0f343794137800a38642b98571026e0ff421b8c3f0a0e0f843848e6c826f001470c85770ae615c44cd8c1b182611ac1f183e107fe322c73686e500f90196007804d0e92014c2bb857303ce07840f585710b16019409b8ac31826155458b812f035e205c404817302ea01d45ab8c19068e2f9417189cd179d04de2c5800f009a014c2b98571088204dc2aa8011176104de2c587490ae211dc09b812f093214fc0398a468a7f19140568a72826f04dc3228b308933079c0f081eb02e6201c91581af002204da23bc57100222a92051c9ab09a631f41f18e0e80cb11ec695405388f6003c244847f091a019402994071be10196244847b280e37d2029c04d001e14a40548053280e000c6f480050851014e3a38529015215dc2b98571280e33fc3478543117a230443d91cd11d62af46ae805307ee37b2029c05318e226ac0528323063a01f48d48a4b04ee08cc03282ce80a7014c2bb857507ca0f446ff85ed051634ca026c003009a380c50f80a287eb023c2bb85732b7e1b5a051c003009a380c2038e3b0bb2023c001804d1c06003c2bb857307ea224445188c108aa392caef8d1b0dae1054737404d8006398400785c7000611dc710804d1c96134c0028e3b0cce11ec2448d2b1cdd0016269843507b2266c051859100090136001800f0b8e120c33384551c76228c2048875009a39ba23bc00307c239e41f193d3192911ce2048df887bb10240168ded0aee18ca067c40b2b9e37b2001c4170006003c20586730d36107c65e85bf19fe106c6fc95cf1122223445188c110fa033c6f8847f08a9033e2e983dd1bd237e4239853f0932045c23b83dd1bd2139436e862b258e033c4d5859d9bfe0f94638453f8aee15d42ed83d100a6015c6388d3300fa093c94a44738ae615c42d985a908e631c44d581a10a8611d639b865488e716a42d985af07ca37fc2d882a487bb045c24c93e709a617242d785b30b520f5c23984390d9e14f42c784f680071a6c339840b001e171c001866708f6120c244841b016e391c17f8e1927ce134c2d783dd08ea220a17fc3e107c639b4005d3d31915000e34d86730b7e107c0078c9f0006122420d8cd4800715c40018cd50b1612ac43140038aee15cc2ba8571000621c443a887b239a227c46083f507e6115429f800b0b3a332c39b83d10b92330a001c5c70aee15cc1de800306460fd465b88910e96230417f469b8ce6105c20f800f083637d42e395dd0cce3342347c1ab064636f2339c5bf082e))))) (q (q (q (ReplayFast.packedGroup 6 0x5360018c8b0bae000438386150be60f8c70c400b8002053424584851caa391c0f08e19035e00040a6848b1caa121472381e11c320f8c00541eb80060f8c1e68c8b286e350a0a6c03b0002000c68a8d1108fa342c0f08d03019e34640a688bd03cf21ec1f183cd18ae50dc67541e1800a02320a6c0030076000468a8d1108f60eec2b9857114d21cdc2a181e1064a33e2046c1e70076003c00080030ae615c40468e331a0e38bc0d3848b029a150446088750642494471c8e3b0e0e17ac232408d83ce00ec0078001006a000cae78891118207ac1438053011a0ac438385eb09950ac6000800f0cce170401d8e6d0dae3462143c1cb0b22079c01d8001000611ec1588d1508fa342c1598d1907ce315c1f082871a050ace0f3800107760acc00142b188f6079c00083bb0006122c2428e47056239b4159ca690e0e17ac21442b1839616440f3800100060f9c64583e11c320a1e269942d08760aca0f5c03b0002003c72a8d1109161b5a0f3c1cb0a8e079c0e585770ae610fcaf441e783ce072c2bb8573087e158458a41e78396000c348878b0aee15cc0f3878703d60df43b9843f182e206c56041eb8396162c01d8d11001e06946e841cb8022072c2bb8571274d078601d800f034a06ac68a41cb8ae215220dfc3e11cf106be0678e6c8333564c6d0418f85ae1e4c0df40cf87c200060078001080e033a046c08d1a3505362b985711c66341cae58e28819f000c99280cf10823442067c003082a287c025839f1c5e0fd472a408d9cde0fd471d4001800237fc0d7800f019e02344608df90816380c0cc83431b79033e0678d33001e06bc0008dff011a230400185cb1bf237b4ae781cb111a31c4214887d03c20f346f485f3124a326410586850c5a1b7439a40cf800237fc00185cb2c0502363f788811122573c6f6808d1aba033c2fa80031bea09e46a240cf8c76029400880030b9637e469983cd1bd20a1c6d585f3086a005400f8c7124fa101407793951226115c0a68cfe811b2244ae78ded106e02346998055031d023604687ef002209ec4248c70800306bc00780010562380c0f58891019d07ae460847b1bf2000c2b985710a8206ac0f541bf8f2206fa158c00108f606bc6fc800f000615cc2b882b1118206642a08dbd034e0c9c67f42b191d606bc6fc8003002219bc325874d03d500060d78df9001e000470183431b7a1d341588199118223ac337864a86870c940014001801e0004638840b039637b217fc519068604c45f141e1800615cc2b887370ee2150c0d58dbc8397004433540019bea06bc6fc800f03c237a42f085770aea102c0678ded112a22343f9887d07a200040018011039607ae1928dbc83c301b41e283e91112203c02f81e11be2134c4e584f883c301b42bb81e103d615c40678891114606ec67f817326b211042228ac283771204ae341af835e003c2bb83dd18e210246f683f70c46473447293d30e5a37fa0d7c41b1c0506662b9857103561d342a1418f8816380a01dc3290005003e001800f0652327a007c0030aee15cc007847b007632f401b818f19c2102c6648cd1092e332cae388a11146223c43a83f30b2e0ef20c7c03b197a00dc007847b000623dc438889f2b8e332c24b8cd08077003c23d80030942332cae388a1111e101c66495d1082e3382007c003001e3354668803b19b629a438387370bd633840568cbd016f180428040ad8ae615c424580370b8a523201dc03b198602b41f08cbc815b000c9ee83e518a5016e43f888f2ba100ee01d8c5307ce501c65e403b99a2003c66a80030aea15c49ee8cbd09160c84438889f2b8e332c269942d087e307a007c00f082a32f2007c00f000612146658cd10076336c2e58a690e0e1d643b2804d897e185201dc58b00060f9c1f08c531986249426983c9026213da01cc62d0415003e20a8cbd006e1024664841b00a63382001c03b00720134001841519a9000e01d804d00b6327c0018ce10072003c24695bd080e332202dc04d0076016c665800319c200e400784151aee335202dc0390946501c01c404d883200e601d800f009a06ec01c805b197a37e4246804119fd028eae88dec80b700e40dd804d0076003c24480b70082335201cc04d00b600e401880ad03760104026805b007200c405681bb0006003c2b98571014606641f191cd113e1154206818f23ee38ec737887507f623046b985410342418a0ccc05b007200c400785c7110d028e001800f1a2a028c68d405b809a00ec001800f197a380c0cc8df88073013401d8003001e00e465e8e031bf2016c0ccd5bd081a37b202dc03918e201346fc803b197a06ec007848d08fe37d467f805b1be100e60dd804d001e0bfc01c8489090602dcaee8c8b1c8e016e9ac89ab00b601640cc403985fe06ec0268039035e010468a41af80060134737803700a606ba01cc2ff0006003c1ff803701463254001800f006e028c0dd845f1cf209ec6a6803908d638841e6887b070d11ae0dd92fa88bf00e400780370146000c1f092fb1c410ffe17f81bb0006003c22f83ff0082344468d95d31aee22f468591cd07c2574468180051a0d117e0dd82ff27a6010462b43ff8082346217fc00f0376013401d800319c2335462984891aee574c05688bd006e21ec5aa8ca5079a18a20ddc5770ae2004422293a6835f103471940a38b8e) (ReplayFast.packedGroup 6 0x4405480c5121e000c29c83a32b2101d617983b30022087c0f58075143a079c108c01103de088c0c5955b0df501d610f81eb05e60ecc008834f00ea40fc0f381ef0446243c59c838104d101d6008821f069e0ecc00582110436182caa388cb1062087c179811d047201d413a421f80222a3417a8aa683d70bcc1d9800b023a08e400881eb0422553ca794211802253420f5c01116962e041968bbc83cf0bcca58809300fa28ac9fa83b314fe04744a882c326ca0c240f34003825e14e400141e7a49248cc11a86a90cae17a20f0c00712a107561698e9f04c63ea20e5c66104c209b475c401fa7ca134c00f84250e1213da0b1c24d02c5060e9bc8393030506fe9e9816a8377194c32886188367001c95d41af8b861d1c30788e311c223c4904924f0c8d06a600885f8833b0a4c223418f89ba1b920bac0c5028d053626b84f8826f15bc09d40d584a21bc2063c059087900360068a3a817f0c9418a40ad85b21fa4697409d8d0213f2048c707085a36ec152830080cb1644114405b88720f5a01dc03b00b60ca435480648077016c01d876f0ee20ca4168400180024eea02ec00127ad014e0009338808b1d9c3ad82048077016c363856b07324c2c06a803b23d2014c2b5839926161f6c056933727d2016c36293fd0d161c9431e809d018e189a01dc05b0d760044481813701a6011406a856b073200ec194804312b602fc0a6929100ba040c78b90971f9a429c86c90d51512024202ec67f00ba2834012414daafe539209bc05b0e520fe2022c0d500b61b1402240d58ad6582c02d40ad873206ca02dc56b2b2a0e64168805b2b29028e08a88ba80b70e6406a8211026e05d4978814d0076016c069841f23521944329840b087a028c31b840b083e46ac023814912421a2c280805f015905d618e8362829b00ec069844682771f142ab40098ba6002209bc56b00b600ec06983992b2a084406a933704660d5c20f819526ea092c5028501015b004446a40a38ca217cc2d5408d813e330202dc08d029201f40b5805b01a638d4162850080b7016c1cc85df14c9023602d80658732299202dc399255a2982029c0bf0e2500ee0628399044615ac8d481d506ea520a01cc35729a90036512834b02a6086c0068a4d0072014c404803b02ea243c0d495a080a7232c1e7403b8696054c4048853120a05d40928399043900e61a58153244a4ac43aa837d1196049401c400d8da60d2c10d93d92ac629044878149001a2914296922525620df4465803990a6241410e400d8696558c487821b0da64f6452081930aa200e429193ed001a112452189b1256100e63998d2914790036ab1890f0aa2064c29193ed0892290c44993b30e964ebc45a400b80222d2417a8bb6800b2a345a49131167d000e3df891b05bd0006001800d0b9600142f98001283200e2000c0010016023400580010146000c00585c5000200442068e2f2ba2188c8e688e514d60c946e8400b801a00145178002800b000c0028001083237a40058e21064a00ec6e08d0300ca016a006c003064a003401c81371b7a0e8c6cb400d801a0f9c029800080cb1d34056400d80020034029c03b081a346471c80370016107473c8e6d0916014a006c001001a1034717818f0145003600080050276053463b8c5d035a00ec64082a700ca315c242800c829b04ec0058c2d00023534206818f1a7104ee000841f0472000c2eb8001064a010c09d809b24660c7c13f81af031e05347a487530c7606749a38404835f00140008d251c41063e008866f0621053600280011a4a383a09dc001002204ec6b9840d0cde0c446b1413b802200042b982b7027610344838e3a827700442e0821f0cde57ba09bc003150e0002067c4a519ed016e20e8e18801b107c63e80531929001602d8005001a0f8472d40a3883e398202dc00d0073033c6fa4005801a033c6fa8001081a002c006800510fe223c73095d11c5d0016301800d07c60f34002400f8c1a172c64c803909c90036006800f27a606ba007c05b07c600340a6800f01460f3443f888f2ba204da051d3d318b9016e001800d0e0e172c06780a3111a21f41e695331a650036000800d083e033c0c7400d800206ec07d814d019e00346f6805b0275003600081bb01f605341f08e392ba2223443e83cd001906ee0dd83e107c632420ddc0cf0b3906be06781af0016380a0d7c3e3001632520c7c1bf1c05028e000841f081a028c701414d881a0002007c00f000504ee1e68d331bfe0f945aa8c70819f1064000408d883a3952007c5cb0e0e54ca006cb551a91002e20f8000800b321c69f827b1cb500060468409039600040058577087e1114002800d031e296c17c8c08801b072c222843f0aee15d460782f914b900160e58445087e15dc2b98c1505f2297a000c00b011a003c00085730ae2053400680cf034e150445e88c1113e21d40dd92510816023471080051c95033e01d80010006340c0d78c5707ce28bc68c400d801e0004046803b0006033c0068d190816346c92881e710e100360078001006a15dc2b985750ae2069c2a088bd1186230443d880310ea51d42ca83d1001a04ea0a6c00b011a0004007814d035e38641f08e6d03d621ec205887124a239ba0d7c1cb0b1e0234001843500be5244a169217137615a427184ef2bc21c9c365414d991600040a683e71cd9)) (q (ReplayFast.packedGroup 6 0x20e48e5841d10ee239486a83bd0a6219320a3c41f00a902be20c80558022054486b805521b23d6c016806d047a051c38a841b081643548608179011e243c057803b0fd251fc3ec91cb20aa1d0c14440559eb600b40a890d700da08f40ac8055214d05667ad8159082a425c86a8323064a002c26490da80ab054486b8147005a01541f19055216a05fc21584350c6643020bfc093216a17cc38a86150b32436c93195f514ae007421082cf0ea60a6451f90c10c4247e43f988ef053a423a02ac02d02a2435ca0287e923960a2c02a902c82b33d6c20a804b080e43549f590c10356188c69787e90fe6473447788e711be432c25090da82a3054486c85bd00220f9c0ac90a7218210640fa8f5a82a318fc0a8921882f3069c0d5800b0646425a0acc3e72439054620b90d8828f09e40df411d86ba111a087c1b9038207fa078c1db03c6079403980f1034605ca084c407082a10642e69407009608dc9e9828b038a13c427a8611123e04242208093028e114c62380750736073448a80110a6a24a412c90988213501c14594d7268e5392082d4b9154d040e3e2844c81df54845b840c98e260742056c2230f0501de30e8dbb0b9a18542fa82a520e2007c025940729ca0c0c37a814306160caa00fc4190b9a4f4c623861d0c2a36ec15285f50be617c4373837f082e1054a0384450882051c43084eb003e1dfc4ba801112fa236200fc32312ea007c86a8f5b034e284a03ac2ab0a05016e0cf825a8067105c01f800b00ea016c20a839f27ba508420c847b080e3d6c01980ad002201da056d3d3001602b486190c50022069c33783f10c961d341929094815b002c01993d32842188c05690dd00221cb447687f11a5e0c941bd40ad8c4600cc0d380ad0d4a1cb486740ad91da1fc40088d2e80ef3d8486390d121be042403b40758d2200442038419082e016c056841500ea071486c40ad882a016c20c8417001601d405681c521a902b605681c5218102b63a385c323aa23b43f880ad034e00cc69740ad838a3d6a03ac00b00ea3d6486890cd121242fc00888da80eb002c084848700ea437c7b087fb218d01de0d380ac80eb002c00893d30b8601d486e8f5d218619bc019889901d62d5434a902e80eb170c33c87470b463d5c8ea873918c1016e02d8ee100161054870841721ce10649e984071ec643948648033034e188c0088d2f0fe623bc396405b882a438400584191ec606a420a84170832501c20390c921c23d8c87386230fd2473447390d3092a436a028c10909f5002e00f800b082a3f12005c01f0016106c7e9400b803e002c20e8f28801718fc005805b00a201d474f40518016014202dc00b1fa20f9c0ac8e9e80174f4c74f80350776007c29483e31f8e3f3421885f3081227e47e4800b24a221c443c91cd0fe60fdc215844701d600448fc405187ce3f4200fc11d1e523f3c008801f00a23f4c2038fc9011e188c02d93d3280e3a7c42487e90fe6473447788e7111609947e54051882e007e7e280c902063a7c1f38fd10516047479480110192040c74f8fc508163f2404788490fd61f943f48829239603bc3f6803507563ea40ea822b00a2007c3ea80771f5e0544003810481933f1408e842902f23f440878e9f0b9e3f141f18fc71f9a17cc21a80c901260822087c10f02f30474794860307ce3a7c03a81599ad20f847e3411d883e3f3420c8fc51f9e3f4c008840d1f9204740ac86231f8a17148ea8a6b0e8e474a0acc8ed10ee4f4c74f86a311ee0f8c0fe8a2f1f8d04767e883e71d3e03ec1f089311f8d04164c381050056009c523410580222922081c4171f8a040c082810fa7a63f42082c0110ba6107c794840b1f92023c01a841b075617041de89dd10e221d41bd88f1064a000c087827706323ea47de822b0bc619ec41286a70c4211d2081c0110836107c4af832503ae0dec487407580b63f1401a8fd31fa209dc01e80110cde0f847e68fc700be249403a8409086a05e47e783d90b5a288c26384d907823f2c2be847d23fa494466f802910e216840818ce280eb016c7e28fd11fa600d43378fcd002202a42de8fc90852198c44c858b085650fa02dcfd11fa6101c20a8fc91f9e188ca03872d11ca47344738fcb092a3f3200fc01128760adca8c400b8be611ec5fd895f09a6162c02d801e800b04bc487400380220bcc08e895103c252c403e82390586087c03a83b30016000c5a5834d000a52fc06ac6fb211d001610d8011051a0014487803b0446520c060850b177e152c2998a0317020b6c5d540058022558c5df83951325000e17983b3001601d453f811d047201f400882f50006095c2788b47079e232c42980d5188e04147298004820b00440f3890f043e0bcc1d9800b00ea29fca58800304ae0f3c4638859119622bc17a84f1168e0554071895105022d0449b838102fe2d0c1b2878929d1035600881e7121e0bcc1d9800b00ea000c12b83cf119248ac463885905ea254414081e1015203546aa8b410c724bcc67d8b4f0a52056206ac2f32962024c9fa800304ae01d417a80110766002c0f3890f023a04140618b4f01aa0d14ab141e785e652c408e8951058601f4a5f4005868a4edc59f400380060bd417983b3001601d410f811d29622544161807d0022520c623890f252e2d0472983450009000e10f82f30766002c1e788c92456) (q (ReplayFast.packedGroup 6 0x6400880430126000c1c293fb00fe114c124823901b6111400880af09fe094c48781472a2623145e04043803201fc0498003070a004455486d30742240c527844515490066001809308a6092c95d80db070a0ad4008801915562a9c3d98445154a010c055809b051a0a440528a9b0d5a02fc9e98711016a13c41118d470fc102fe06d948301264aec140801110be243a055c07f00320044222804301562a8436d815d154a088455384d1078e110454e40ab8006024c229824902c219fa021c01100321114555809500222a9412b853700060884553807f01264aec14084530496092406d84410b0e52fc54e88cb121e22bc42f92d715362a84146828f046619fc95e95c28033111404a80ab2572106405580db0126025400192b927ea114c12492bb003202fc021802909660c2408084bc817f0c242848419017e1992055c0030126114c1c292910006024c229824b00324aec07c82910d5a088c14681cd0736029407e81ef036603ac00887110202176424d84af094e14d405581ce81f303f400c8095044607c40f780030126114c1248385252203e469d81018032025403f84f101c60d1c01240f980060044487804b1a76052c33f8207094e12542038123032e0c6429a8e9506f605bc1b540f380ea4d7c28140bf8e1201d438082ec816b17bc14884f1017d02a605a90ce803301fc0a980030126114c12582492576036c1c280110152049400c8223028a167c38983090d421b84129828d05220604086806d1026468c3d787e7176e1f9c4bb8bbb171e0e0c99640198126000c95d8453049202a4186809300060e1406d92bb08a609240548641018e089c0f7824b036603cc00c811725220ca41918961280e25647a4939b25d103ce320867f0005031e08883090a2a0402054c44504ae000c04980db00220254a5f890f02e204bca0380db297e4aec22984412b2621cc0ef883b0a06063c395856c80ff000c0498385002201fc054844512ed02a60498003070a00440638b8300fe0e8c54c92bb050206cc079890f01521f1404286bb072a04ec5ba8529252e2de453892b10ffa2df2054c0110126000c1c28b85015207bc008809300060e145c280f3121e031c5c192bb0502114c125824904f203e442f8b7481f308cc146828f12c219fc40984e5084e0da452c846d08de11a45bd8b7d2496095a054c01101e6243c04a809300060e1403f83a315322e043e092bb0502114c12492b910be02a49fa8b7505ba04bc95b8b7916fa19fc233841281e7530404ac093185a114a03fc09308a630b4008809300060e145c080c717061f0454c92bb050206cc03f803b066e1f1410c80850d760df41ca813b074e2dd4294886503ee216409792d116f229c45be407f8022024c0018385170a2a6410c807f012a48fa063c09308a630b40498003070a004454c821906a201fc926809590d6233c1e78cec810b1aec545407f8006024c229824b04924aec06d8385036600441be807f1706021404a890f071e2e140c689950d6e147204ac3a30446520c184800a810b00440498003070a114c12592bb01b606cc042407f8022024c001838508a6092c95d80db036601fc042c085297e243a042c12506fa2a640d0838f070204bc5c28b7516f21b1c98f854f06560dbc4b0407f8022024c00183851702182454c83a30f820864229824901b60d9c5bd8253121e1114008809300060e145c081b30dde2dfcab18b850c12423c1ea837d0d221dfc00593b1015d016622294e480ab0be45c0403fa80e0154257807f007e111c04293310066016427a828312e900fea03805527c212bc01f80f314fa03e403e80bd0b3500fe222940700aa1254253803f00fa101c03c86df280e015425384af03ae03ac04a841727c21dfc24a827d01560184063866f221a3dc43529106818f443c1da8f728157004488e911b1ede031c8824055a80e09f469d807f04fa501c05584b9138212d420b8c2d00fa097c18e907d00aa445488b903502a20cbc337834117e1054688a9117222644644e2866f035d031e2de866f072d02ae20a841900220c5203fc0ab007e101c22080c700fd02ae2158417280e1e8c3ca8439086e24cc0a884190156105421f867703921ac49e98c2d0af205e45b38159223a3dbc87d9105206e16f42f0862307ee08ac97f41798cee24cc20b940722423dc488390fd2072188c1fb822b0bda1f7441085c30d6a448a0acc0610c121f3a0a8c3bf280d031e02f80c6816f1c1c4fc80b707bd051e5db9563177d02fe3568710815f1c540188ed91886015605780311db2015420b90a70e2a00f411b93d321ae0f8485a805f004102be0188ed900aa024c00893d321ae03ec22980070e862dbc3048b710e22106c19480be80ab00c476c8093002240b49e990d70bc60a7c11590d923c216f402a90a7015e3d6c01a814701d6114c17d889914e9051e0188ed927a640b411590d70bc6436402a8715241a017c01e8021046d02be0188ed9002203ec020840d0016430401b94250916107486a405580623b6438a84070066105486093252bbe435486d845b219500c605790a702a2435c02a8031081a430420e90d5028e17cc4b94147828e436405790a70022054486b87150c2a1bbc2cc90db09120e92018c05512de051c86c90550c4a054486b828b0e8602bc85385c50062004402a8847120e) (ReplayFast.packedGroup 6 0x2eac0008a49050653941e580e7173100060008bb700b203845de8aa706a22eac05781550f7a0084046837d0182062a02ccba300022edc009800301c22ef4553835100b2243c5fc812f177e002c3208883008e33dc0518029037a1b3408980bb175501660708bbd00022edc009800306a20864049803b044a2efc34c805917362e440c6871d17ba1ec436685290a624cdc8f48bb311ba064c9a080c880b300045db80130006024c3cd805881c3004c0008bb70006024c3718059a66e016206ac641008e042a060c6c705c1004e5538013121e00045db8b81068e03045d1812f0016083c5fc86411106011c67b8115100e2efc014922b022657cc9c98bb30df60902060c001176e0d1c48780c1175613bc05740c180022edc1a38213015e13d45de84450f7a0d1c52494e523c60f2c19a8989173102ee47d95f3198d004e0378012811b00ec5df8001176e2a9c3db8225175613f4010855d029219740c6406f8002559a010c21900022edc1d38869115e110ca748b98802700045db94e514922e045538347043200ec5df87b7044a024c0098bbd00422e8c2ae81490cba2e440c683a70486219411c885913ca34dc140814b1e924b4431c8525176500865538347043200ec5df87b70d3201cc4f1401394922e040008bb7154e054c1a3803b177e1edc0098021047201bc31a8bab276e21544068a8080df000c0498073015e0bac03a818c80435394001809304fe279416780df01e602ba009c001176e53945c08aa7068e0864049836d00264f4c0108002802701b45538b810472076431a89b71755000606a8bc902062ef4000890f0006024c371933729ca004c06080bb0215004e000890f0006024c0818bbd0dc64cdca72803b177e004c360814902ca2e4438e8b6f00de08844b18bb303124f04463885900a60ae496840018126000c0008a490062058c5de80d5154e051c1a98bbf0dc647a43e18b6f042a249c4638859116e02348fd833f021a2eac100815f025a2e6421e83ef0a262ecc070867e811b0bf418293c5172100065538013000214ec2978bbf1766023406a4001800201be1d180d4800303ac001800102a605545c08bab143653bca724001842a01cc94c88cb11922334404922b0fee03c40b981b101da0002009c0d5074608843e180031746060408e858101262a9c1a38b8125621b8c8f488cb118e232499b8809115e20fc42c88b724562dbca728353177e060c34886970d3a06545c892970e3a061c48780f905fa0c1c9e183611016078c15d805d02b205ec2248487282e01b4623806f002606645cc812d1755056600186e323d20c1c40582232b762ecc0c9815902ce12dc2aa80c882b326bc5d586d902b103e637191e923f60cfc100815f1016520c27c80f8832b2dbc37183551ca6560c182814f17560cf411c8195032e133c3c686d9033e2ecc39982d517360a0448782c103ca0c5a0cfc5110a1e079417882c0832f1124225898b176506563c4871b099e2ecc224898a8307024c001811d01aa0d1c5c08353177e2e8c0c086e3266e4ac446588a907464d540c187170e3a11245c88491173629da0c1d2b1119223f49aa882b0e3a2ecc5c883051315058e06a94e506a205da08ecbbd020752cc06a408d8a9a024c393808d177a02fc081408d8e4e000c1a8834902ee2e04a7286c70506252499f9335011a1dda06ac58102c606045d18183121e14bc5d981950062047415e80d4832b058c0c1890f0a5e2ecc29494e502ee16ec1be861f0319060e294858100762efc2968bb30326060ca7293cf06fa298a0c1c03b177e16040018031149204744e68b810d262a9a08ec0e30239060629c85370302243a0b1d2b1244a000c465837d031a20240ca8b812b060c1472b8bab02c6091ca728177042217740928231114a556c0c1818a832b2a9c2c092252562232c40480af10a606341be80030126054c11d86431c7a01b45de812500ea09fc11c93b706662eac17e84f10656501c09880250e62564c1e98812831b1bec5c8803b07062efa0c0c03b177d05fe3ac856c82f315f426b8d2a82371354389407f82ee01fa055c11b0155040e35c8102816f12b405b4177806228b20b0c6890385057655b88b882b308b4324415193be13120a5c1d31569051e018825881d31f1407441458ca616d2099c44f08f1048e182833a8223125c14b40ab89be0b9caac4039890e0ee2015c02b130e0442015c00329ca0654123824b047200e42e9811106e200ac05588d08223024c0088329008e0444a7289c90286045c4f3841b280e25aa088c4cd00fe539499a834700a9043622e82848203004450340fd802227f207cd3d30e2102fe3e28815040900660088bbd11a2006483d40b5803228fa02ac01100aa28ea055c07f0dde010c00889fb2a9e015203fc01129ce2a9a021c0110a9100c622280030126114c1c29291003200ec54280b500fe000c04984530496092411c80db070a06cc00880ab1206010c0188501017e129c25688f5156e07c48e78860817f473c01240ab80060064049845304960e140d980110466151405540b5803200ec03f809308a608e400183850366004403693d3150a02ac04a80438022240c021815302ee201442893a5177a54a45dc40ab8136240c28080ae813704cc73d8e1e812b1ae42b2813a8087004455483a1154a1b4c5274019812a)))) (q (q (ReplayFast.packedGroup 6 0x243c01a8083002200049e980191206077201ac011000200c401793d3125e111407d806d0dde28fc10981010f7e160c465888507d20fb42f0806f007a289c7f9913d2722483c5488679134e1c645474029806e4f4c07f80f701f601f403d8079005e01c42048007125e1104222806d01d600d40088031009a02341de88790fe602cc0448029018e0a5408c84b30cfa15f4421814f0a6624a469584ff12f2040405a80a32b39023607f80f700fa01ec220804d00be0044000803127a603ec03c802f00e21114003806d08f613e473d805709da28fc0bb814f0f7e1f9c092848f133a01bc01e404d806e4f4c07f80f700fa01ec03c802f000e24bc222809108f6025c2db814f0e2202340b08099009a1be204ccc2d00fa01ec07b80ff0bee0c7401d833d015502363e8806f138e023204bc029018e12cc80340918062004401a80eb077a21e43f980b3011200a42608a1080bf254c295405780fa03dc07f84b302f2028428a4037800e03ec9e980371f3201bc7cb403780220004018803708f603fc07b80fb00fa01ec03c802f00e21104222806d09f239ec295857f147e05dc05085b70f7e05e40a781c70fcd00de00893d301f6001c000805f075630b403e80ff01ee01ec03c802f00e210244978441088a00c40488fa51e863e2c7d1822b0c463e5c2958f8500ae17b451f8a1112f2159c25584930202243c79b8f8f0e92114401b817d28810246037949b0a563e62038c441000e10a403880a51c3a145c28f4071888210a40528e1d005212cc491405f9efa19bc7bf402f805e017c03886b30d8a01f407f803b00f603dc36385f727a630b41bf84450a0200440008a7710ad01c618f80ff00e200ec03e807b01ee1b1c2fb80072bf6174402f80fb185a18bc008809880e3017c03e807900f603ec194832508362f8c3c780bc80bf1aec017c325088a01c403e807900f603ec07b80ff00da00bc27c85011cf61c1402f803102ee040404980b51422086c04b8133119613b4404814f02e604943688a7680bf110403e807901ee03fc1ed805f055900be220807101224f4c0188a11015e0e8c9cf802f020501c603e807b01f61b24360832500e2038405b80cf13c202f2070c32500e203ec36084a9096202f622293d3002200c40008a130032040405a853b0c12100c80c40b7864a01c43608091016e111403e80fb27a601b405e81cd071a1d040b4867d0f7a3e0c2be80311426053c0d287e6817b4f4c9cf40b780fa1b0403c8445088250b48f98331029e02ae0368011003202d40bb890326f90246192807d00f617549f091b901f601e420a80ff264a1e0c360803f127e07346168e5701c1017e220942d0bf607e402f93e1284213a202fc5fb088a1104a1681f900fa03ec094805f00f6066c04885ad0782169487540918ada127425484e8805f110422285ad00fa01ec07d80ff00be11ec977951106520c94368802f0336285a017c32901fe03dc22082ad012207e402f80f70bfe399423d807d00f603fc01785af0b5a169497780fb124a4f4c03683c500221114220942d01561b2c078800102ee28fc68b87bf0cde0faa055c0110bf611ec01d8afd008a0c542d685a502fe1d942bd409188f601f403d805f01ee03fc01785fb09d2343a017c5af015600ba035c7c5021901360378934801f36ec392820a801b282400680f5087e27e42fa806b0122172c3838391017a02dc007858f0b22013407e8823279a1ca428d87a5085212c432e937a81fb03d44fc8a090b961c1c1c882a51b760c0a006c70700d6041400680fc820b27e405e8a2f0e0e17d42e583911b76044207ac06b29c9003638384ff01ea1eec301870700d628bc28080111c460034000810505ca478c5b040f5802201ac52389f90bea172c38383911b7602f451780f50223030c16740f58c061c1c517850101ea13fc56a87bd1c46478c5f740f58c061c1c51785010f720b9427f8aaf1c46478c5e240c38402255c27f40bd8d0e1c1c24b85cb11d22824517800f00d627e46dd8391075217d405e8b0115f61cf4011829b13c902f6211844707fa2764961406b8e0e01ac30e4099920629dc005406ba7a61c1c4fc8099018602f422280f500d5026638380910b960e446dd800f145e4f4c62394a710820ca418f84450852026427f8f170f9604444ab410d8d861c3cb0780bf156d02163e286bb010a03cc821410b9b5e16e2083c1cd06e6212a081d39f2942452a07cc5cd2a4503ce39287230dca2562078c5d30caa420415040ed81da12ec76640ed87c60f9c84240e1907a02ba007c0e12a223264357800e81c309542f540c1896e046a05dc6ed02ce285425b85e881470044018810b04b205da046d19500df19bc02cc011000100f601e8c2d01260d64a728c2d007a024c1ac8011000228b487380590746051c892831905090166008803985c603ba017c1ff09662a52010c33906f1004e2ec804b00263cdc8dd8f9680273e5c0108f4f1ebe176400983251f4a19ec0178e97078651540688c2d08f63e3c7ce8f430c2e0cbc3f1884d11f2141402c402f80423d3c00983251f4a19ec0838f5f005e05bca0380d1038a11ec7ce8f8f027200e4400850511fe01667c5890d081e3e8a010c31900273dc41d18f5e8003004c001800100de0a0c06f94e48003000c11880e1177a004c0018aa706a2189c0de86cd0f36) (q (ReplayFast.packedGroup 6 0x5ca4180d901ae529c111802d0076004406485290bce0e4c1be80db0196155401e81770002111405a80330cda19c410d8583118e14343c2871d00ba1b340c48053028d00f60bb8445016a00cc10d9391241e1c745c6402d818a005c2f3837d2906036406b94a70076088c22280c90a52489405a4021801e005c016807f0062008403784412b26009401e887302de0124360832514ee23742f340499df200f443980251e4e1aac122831901d900f619186aa8043001c016800f002e00844a180030062003c00b9333237e13c406a8a770b19008601680170042564c999806901ba094a010c007001e005c4a14007805a004c0078017000e107ca888911294e311c2209593000608cc11894fb05ee00f419c8021039a020201ec4412b26111400b822302ea135426d80bb09f100b600b80708027005c00980710d76083428180f30005004e10680130bea00a62e7826680270b14001844500ad003e01e800f0d0616a420b8419080e294c0248017294e311c0098beb24f6088c0604013802e10646238445007a105c203800f14a613e473d86830b4a1104afe839d07b6520c441400f803e0044a03803d1082071401684150832101c20b8441088a005ca538c4702ea14849248001001e09fcac9804b273a004c164807f00de05bc80c4013807a071420a84070832005ca538521280e05d400f801108f600b422280eb001600a4030866f211e02a40094029a1ba3d7486180291db5007e2228031147d003e2ec9249007a210420a84170126003c00f404b956e03a4430400f801e042201ec0af00960134177803d12e9013601e8975002e013402593eb08f6106420a805f0b9a024ca538407082e1114308800f11ae1b04b07805100fe004429a8aa280a31bbc191831d06ee00440e683ac809b005c0b5403d807a173420c80170516311c48a403d807a34eca03403d8832005c02685cd1b7600f46238526809b005c0b5844508820d0420a8419080e105c00b8011294e311c13f8239049e091ca0385d911ae02e40ba8bdb0dce000401f8a3f01de14d4392865f118e0f3a016c4170882005c026802d00da01444ba8341054501c613f800280db005c0288417009a00b438893251306494c20a8419080e1114a5385250282463c70f8a8280a3176401684150832105c220801700061a0ca53814104fe564c008890f1f0e118c50581a7036900b620a841701261734001802d001e042420b841501261734001802d00a2003e308813b001e14f2028c02d002e106420a8003080e529c2e6861111ae017c20b8445002214d48c7402d802e1064623801100a201342038417088a03ac01e803701f217c443091611e3a45d47cc9047005a023c05987e90fd620a43f2938919260cbc139901480bf529c0ba84e10281014620b801704be01444b381ca80a3013420b801704de09b4792404d809a2104057404d882a10642038417002e03ac76f90c71ec200b40578abb011e437c0058965034e02c43f491cd113e071402890d0807b1734a9940378b9a1852019c031020100be10c815326ae0872014c5bd005a00442084017805200bc03e807900f603ec07b93d300da00f43889579059a00440008177088a28fc3df8017142619d42be814f0099005e0d08011000203dc014802f27a600f403e9579059a111451f87bf02ee1c4403d80ff00da30b400b81250bee0c743f384f1050a4e2a00bc1a10022000407b8029005e4f4c01e807d2af20b342228a3f0f7e05dc59e88c710b2256400b8409083600dc02b839b02020cac17e89ac802f0684008800101ee00a401793d3007a01f4abc82cd088a28fc3df8177167a232c442871100f201ec07d80ff00da017c278807109860eec20b8033080e0fb402b80a3002e01bc23040718466256420085b30d1a253c417832a80bf30b42228011005e00f49e9807d12b200a403c809b0256501c0b8882f020e08fa02bc095013501363f38125015a10243c780a709f100f600880010062110401f803d0c1241ea01fc01119e500f60188445147e004400087bf02ee086c2c488cb110a01b41f6802901f64f4c075831305c603bc5b8930d05963d7c82b848f0c0900de014807d01f603dc07f867d061e273a01ac21b0c12550c189865a8053001c017807d01ee03fc9e9806d088a00a420a8011006e12cc28a85b7029e00d40188001007a2adc51f81771a8200e4a94403d802200040188445005200dc07f807d01ee12cc28a85b7006a053c20a800700f201ec07d93d300da28fc0bb81010f7e1f9c10181250a7602b45094037806e00bc9e98711002200c40008039015d00de014841501f601f403c807b000e101c01b8a53015a0efc07f80f70882017c36f8011088a00bc9e9806d006630b401e815d09e255e41678001147e05dc0808a130a6a028c3df85b70bde053c14287e706320ebc01f403d81fe03dc03e807b0882017c22284ff1b4200a4003840701f600dc5298975006500dea038028806b12540a6402980524f4c0038011000221140088001006200a49e980ff01ee03ec03e807b00f200bc0388441088a001c036805f006a11ec27c8e7b00ae13b451f8177029e1efc3f38125133a01bc558403581fe03dc07d807d00f601e40388257092603fc07b80fb00fa01ec03c80710812110402f82af002200a42948007088a25e42b3854d0956) (ReplayFast.packedGroup 6 0x804028831f0f01006e010940700350066044801f006e018411c8011006600b402b804b0bca004400c805d003e018400b80890472000402a807f0086551c4658853211e0ccc014c37d03090066044801f006e01840088903008a00642f280668033007c0308011120600fc4aa8089004200a4a03895d003100a60088903002e00a41c58035003a2f2c0d6806280530024008800112ba0074031894305d21d1c164402380b6008a012c0210049008e0148022808b011401140678106008a032c7b50045006600c802280c701bc01140619032008a00fc2b5003d017e071802280b753c40114059a66a008a02bd22f0045014606f8022808f092401140378496008a017c2cd004500b633480228057091c011401d803a01fa014c10b0dc6063c4f94027800201fc01e80550c122042011c02305f20162011c011005d00560119407002a0a2c2e6831f0d8236ec0134023802a0a2c2e680231b7601dc18c802792d225d40574023802a501c14586c3003e008c9a381f3010100560689249038a101c20b80150066009c0148108804f173407c8dbb018609c200ad407001a0a2c2e684f50b1e00dc1c880770be2005200bc017024a004400180010086007c03f87bf103201540a980270fce00760398040802f0c8c0108011002e08e4001801f04f2206455d86ab003a012a00bc0170042011c00180930056007c038827f00464d1c37a809f17c2162c00381170059007627984f50f9200140288057003a220c11281b7264610fc0c84057887e26ea028c327009e220c0338063021d013e9f189590b4d012e0008055007a544c03f40458762042a01ac47b133e29ec1af40298d7604ea00dc045146d00162af800500361dfc36287c70efa1c9435993070eda000c046801e80371944329801b01a6107c00280570022243c481802b06f5006e001800500ae006c3e386e7013a4d0a002c00500521d7c00d8093010a051427e4029800a1f1c2c981f3072a00d4030401580460b1c038400580361f1c0698601087e00a4025860100361f1c00286bb00d613cc02f4005800a25d40258601002a006c3e38cf109fa017c18d885a8097006c01c400580361f1c0698601087e00a4069801b0016004401c800500fd00a6193806d0c820d6a00ac015064a007c125804e802b00a400d87c72362012c35d875b0752158c135801525de2402025c0290f8e1ddc39481350c02012c30e807d011d012e3e380d300d64a8c2c8805a8053006c3e3804b03e2059c2c984fd0d7603a49518d4f0051013e3e382331259012ea878ab70dc61bac37680690c36180400d84fd266601f451b401b8d8e006a011c2cf003d006e2ad87c701a6180421f804f13b60194011804b144219443298143098612cc234811f024201e427285b9024e0cac00d85fd00a1013e300855b0f8e024404a804f0ca2194c3af839500a20aa42728093010d025619180918c02156c3e3813d03d21dec391802b02a1017e3bb89c306bd013e2ad87c7026a294426184e702a100d66608035009d01162c5899e807f011470f403180be00fc1c18030811f46c448040858d761f142af80bf0eed011602b808508f6024c0018e7b0089021600180090d7604ec2b2803880af02140014045808a015a046c30309c9015e00d8136809f013c004403b80ae000a009c5d105fd002600980090fb218c4041801e8013004c48895110076000c0449593003e039c004403b8076000c0448069848e007a01dc0132a22000c0498089006609740728068802700ec009893d011d00ee20d8013000600ec0448011012600044878033011a4ccc0a2802b007a182420f84030711023e019808d84ba007a009c0030f8a023404486530ca206ec009894e811b000c12a80f3012602fa045c021146d0226010827e810748bc0194019880e467c0194007800e0062015c0070055010e003804280ab001c02a4081800e29e203dc00712f501e6003958680e3001c4f2406f800e0672036c007027d0196003806480d3001c0454061800e181a02fc00708b1017600383b680af001c1414053800e27fa028c00713d5013600388348097001c4c84049800e25c2020c00712fd00fe0038918807b001c4684039800e299a01ac00723f900ce00384468063001c51e402f800e28e2016c51f042d00860038996803f001ca724019819a111a00bc0070081004e3ab82a8801f13d469d40078006004400f80070026240c40c800e8027111400383cf002613fc465890510a62024000802d211e0df403f803105c628a45b89583005e2d82009c0af0002001c48188190071001e003820d00260d4c0578011028e05da007c0390001001e001803100fe00440008445016a012c220800f0c7e132c01a80070031003e22280b5006600b4008890f088201240188001007e01fc0078017004223cc18940218022111405a8033005a243c49388d310da00f40088001088a02d4019802d121e1104024804b0062249c464922b118e216429d807f01262a140078017004201d400681cd07361e143ff81ed02b64f140b78245085d012e2208445016a01fc0188017005a00444878001006600fc32c804900960f1c018801100020b8cab1814702ae2da2025c927119248ac46388970a763c0c2199563071e07940b78d2c809301fc00895630682051a01ec07f00660afc00c402d818a))) (q (ReplayFast.packedGroup 3 0x11c45fd400980f601fc021881d0062423a003c0110002001c17c8048800f00140088001003e008c17c8040800b00140578005000e34ec00f80090c6a017ca03808a80130044002801f00c200040048021003a54ba003c975003e0182002c0890472007c0308019003600940028089006e011c00b8045001e1f2431a86bf0dfe204c2f281310026161402b802f0dba080402895390462210418f804d000d006e00f8061011208e400d80258022012a00dc01b0032022400f8047001e1f2431a804f280e009200dc0190112007c01b804700c2005c0088903008a003c31a838b00be006c35f81310bca1b74017953903f6) (q (ReplayFast.packedGroup 2 0x1e00080af0126007c0328055068e01fa000c005000e002403f803d002200043e08017001600343018dbb001e015401386d323ba05b40149240801f007c01d802b00b208040288123053500260038005001a005c00a86110c261c04384807f003e024c029802300ea08bc36e805502a6002421084f50072) (ReplayFast.packedGroup 0 0xc0028001000e02bc4ba8dbb001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35986 : (runProg 6 (evenMask 217) (s35986,get4 s35986 0) p35986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  intro h24 h32 h36 h44 h76 h82 h86 h88 h90 h92 h96 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7144,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4680,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),Z5704,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2645,Z6562,Z2645,Z2645⟩⟩,⟨⟨(R Z190 u100 100),Z3647,Z7595,(R Z190 u100 100)⟩,⟨Z1023,(R Z4915 u76 76),Z1023,Z1023⟩,⟨Z2143,Z6007,Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6712,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3854,Z7704,(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R Z5124 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6132,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),(R Z4180 u120 120),(R Z7834 u44 44),(R u15 Z622 15)⟩,⟨(R u32 Z1503 32),(R (R Z5349 u86 86) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨Z3229,Z7000,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,Z7171,(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4732,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1967 102),(R Z5840 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2700,Z6595,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R Z7643 u92 92),(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),(R (R Z4946 u76 76) u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2170,Z6032,Z2170,Z2170⟩,⟨(R Z2987 u26 26),Z6737,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,Z7730,(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),Z5176,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,Z6167,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6879,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4284 u86 86),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5399 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6470 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7033,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R Z7365 u44 44),(R u65 Z66 65)⟩,⟨Z939,(R Z4792 u86 86),Z939,Z939⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5865,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2755,Z6628,Z2755,Z2755⟩⟩,⟨⟨Z284,Z3746,(R (R Z7662 u44 44) u92 92),Z284⟩,⟨(R Z1155 u31 31),(R Z5031 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2186,Z6066,Z2186,Z2186⟩,⟨(R u90 Z3007 90),Z6784,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z492,Z4004,(R Z7759 u44 44),Z492⟩,⟨(R Z1392 u92 92),(R Z5196 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2370 u38 38),(R Z6276 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3187,Z6923,Z3187,Z3187⟩⟩,⟨⟨Z709,Z4364,Z709,Z709⟩,⟨(R u102 Z1756 102),(R Z5417 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2544 49),Z6499,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7106,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7441,(R u65 Z126 65)⟩,⟨(R u24 Z975 24),(R Z4880 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2112,Z5970,Z2112,Z2112⟩,⟨(R u127 Z2846 127),(R Z6683 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R Z7684 u92 92),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5073 u86 86),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2231,Z6095,Z2231,Z2231⟩,⟨(R u127 Z3050 127),(R Z6828 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4096 u76 76),(R Z7789 u44 44),(R u79 Z551 79)⟩,⟨(R Z1469 u31 31),(R Z5314 u86 86),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u102 Z2389 102),Z6314,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3213,(R Z6980 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z730 15),Z4512,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),Z5596,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2597 49),Z6530,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3333,Z7124,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3434,Z7159,(R u1 Z7 1)⟩,⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5820 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u36 Z2664 36),Z6567,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z194,Z3660,(R Z7624 u44 44),Z194⟩,⟨Z1046,(R Z4919 u76 76),Z1046,Z1046⟩,⟨Z2153,(R Z6012 u44 44),Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,Z7710,(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),Z5131,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2304,Z6140,Z2304,Z2304⟩,⟨Z3114,Z6855,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z634 15),Z4196,Z7839,(R u15 Z634 15)⟩,⟨Z1510,(R Z5356 u86 86),Z1510,Z1510⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6432 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),Z7008,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3498,(R Z7333 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4747 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1975 102),Z5846,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3710,(R Z7648 u92 92),Z247⟩,⟨Z1086,(R (R Z4950 u76 76) u86 86),Z1086,Z1086⟩,⟨Z2174,Z6042,Z2174,Z2174⟩,⟨(R Z2991 u26 26),(R Z6743 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z463,(R Z3898 u76 76),Z7735,Z463⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5183,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6889 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4296 u86 86),Z690,Z690⟩,⟨Z1659,(R Z5404 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R Z6478 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7056 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R Z7391 u44 44),(R u65 Z70 65)⟩,⟨Z949,(R (R Z4796 u86 86) u120 120),Z949,Z949⟩,⟨Z2083,(R Z5870 u120 120),Z2083,Z2083⟩,⟨(R Z2776 u38 38),Z6660,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3759,(R Z7666 u92 92),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),(R Z5038 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z6071,Z2203,Z2203⟩,⟨(R u90 Z3011 90),(R Z6813 u44 44),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4032,Z7763,(R u90 Z504 90)⟩,⟨(R u32 Z1401 32),(R Z5204 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2377,Z6283,Z2377,Z2377⟩,⟨Z3195,Z6944,Z3195,Z3195⟩⟩,⟨⟨Z714,Z4452,Z714,Z714⟩,⟨(R u36 Z1771 36),Z5441,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2568 113),Z6510,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z7110 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7451,(R u65 Z130 65)⟩,⟨Z979,Z4888,Z979,Z979⟩,⟨Z2119,(R Z5984 u92 92),Z2119,Z2119⟩,⟨(R u127 Z2852 127),(R Z6688 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z3813,Z7688,Z349⟩,⟨(R u24 Z1194 24),(R Z5081 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2238,Z6106,Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R Z6834 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4112 u76 76) u120 120),Z7793,(R Z562 u76 76)⟩,⟨Z1478,(R Z5321 u86 86),Z1478,Z1478⟩,⟨Z2393,(R Z6330 u44 44),Z2393,Z2393⟩,⟨Z3217,Z6984,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5636,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,Z7128,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7163 u44 44),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),Z5827,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2682,Z6579,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z206 1),Z3666,(R Z7633 u92 92),(R u1 Z206 1)⟩,⟨Z1065,(R Z4932 u76 76),Z1065,Z1065⟩,⟨(R Z2159 u44 44),Z6019,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z6725,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7722,(R u65 Z434 65)⟩,⟨Z1273,Z5136,Z1273,Z1273⟩,⟨Z2318,(R Z6151 u44 44),Z2318,Z2318⟩,⟨(R Z3121 u92 92),Z6870,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4228,(R Z7845 u44 44),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),(R (R Z5360 u86 86) u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u104 Z2498 104),(R Z6450 u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3248 127),Z7025,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7340 u92 92),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z4765 u120 120),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R Z2001 u40 40),(R Z5851 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2733 113),(R Z6612 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3721,(R Z7652 u92 92),(R Z269 u38 38)⟩,⟨Z1096,(R (R Z4963 u76 76) u120 120),Z1096,Z1096⟩,⟨Z2178,(R Z6054 u92 92),Z2178,Z2178⟩,⟨Z2997,Z6747,Z2997,Z2997⟩⟩,⟨⟨Z474,(R Z3962 u120 120),Z7739,Z474⟩,⟨Z1349,(R Z5187 u120 120),Z1349,Z1349⟩,⟨Z2354,Z6254,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6895,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R (R Z4304 u86 86) u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5408 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6486 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z7071,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7423 u92 92),(R u1 Z91 1)⟩,⟨Z960,(R Z4810 u120 120),Z960,Z960⟩,⟨Z2095,Z5954,Z2095,Z2095⟩,⟨(R u102 Z2787 102),Z6672,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R Z7676 u92 92),(R u15 Z315 15)⟩,⟨Z1181,(R (R Z5048 u76 76) u120 120),Z1181,Z1181⟩,⟨(R Z2214 u44 44),(R Z6083 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6818 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4048,Z7768,(R u15 Z513 15)⟩,⟨(R u32 Z1413 32),(R Z5219 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2381,Z6290,Z2381,Z2381⟩,⟨Z3199,(R Z6971 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z719,Z4468,Z719,Z719⟩,⟨Z1791,(R Z5491 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2572 113),(R Z6515 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z7115 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3632,(R Z7482 u44 44),(R u36 Z156 36)⟩,⟨(R u24 Z989 24),Z4897,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2130,Z5991,Z2130,Z2130⟩,⟨(R u24 Z2874 24),Z6696,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z375 u40 40),Z3823,Z7694,(R Z375 u40 40)⟩,⟨(R u24 Z1198 24),(R (R Z5085 u86 86) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2271,Z6112,Z2271,Z2271⟩,⟨Z3086,Z6838,Z3086,Z3086⟩⟩,⟨⟨Z582,Z4132,Z7804,Z582⟩,⟨Z1491,(R Z5325 u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6338,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,Z6989,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z743 79),Z4652,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R Z5650 u120 120),Z1885,Z1885⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z7134,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7167,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4720,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5832 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6587,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3683,(R Z7639 u92 92),(R u65 Z225 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z4939 u76 76) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2166,Z6026,Z2166,Z2166⟩,⟨Z2977,Z6729,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R Z7726 u44 44),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5171,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z6874 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4244 u120 120),Z7849,(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R (R Z5394 u86 86) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2511 49),(R Z6456 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7029 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7350,(R u65 Z62 65)⟩,⟨Z917,(R Z4784 u86 86),Z917,Z917⟩,⟨(R u104 Z2009 104),(R Z5857 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),Z6619,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R Z7657 u92 92),(R Z273 u38 38)⟩,⟨(R u24 Z1132 24),(R Z4990 u76 76),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,⟨Z3003,Z6777,Z3003,Z3003⟩⟩,⟨⟨(R Z483 u26 26),Z3984,Z7755,(R Z483 u26 26)⟩,⟨Z1387,(R Z5191 u120 120),Z1387,Z1387⟩,⟨Z2361,Z6263,Z2361,Z2361⟩,⟨Z3182,Z6899,Z3182,Z3182⟩⟩,⟨⟨Z703,Z4344,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5413 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6492 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3269 63),Z7079,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R Z7432 u92 92),(R u65 Z115 65)⟩,⟨(R Z966 u81 81),Z4848,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2107,Z5960,Z2107,Z2107⟩,⟨(R u63 Z2814 63),(R Z6678 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3771,(R (R Z7680 u44 44) u92 92),(R u79 Z331 79)⟩,⟨(R u24 Z1186 24),(R (R Z5054 u76 76) u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2224,Z6090,Z2224,Z2224⟩,⟨(R u63 Z3035 63),(R (R Z6824 u44 44) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4060 u76 76) u86 86),Z7783,(R u15 Z525 15)⟩,⟨Z1454,(R Z5304 u120 120),Z1454,Z1454⟩,⟨(R u102 Z2385 102),Z6306,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3209,(R Z6976 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z723,Z4496,Z723,Z723⟩,⟨(R Z1813 u100 100),(R Z5506 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6520,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3324,Z7119,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z173,Z3641,(R Z7574 u92 92),Z173⟩,⟨(R u82 Z1000 82),(R (R Z4905 u76 76) u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2135,Z5996,Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6703,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z3842,(R Z7700 u44 44),Z390⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5099 u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6127,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3096 u44 44),Z6845,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),Z4164,Z7814,(R Z591 u44 44)⟩,⟨Z1497,(R Z5345 u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,Z6995,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z747 79),(R Z4664 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z5695 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3403,(R Z7140 u44 44),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,Z7148,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4681 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z5706 u120 120),Z1912,Z1912⟩,⟨Z2647,Z6563,Z2647,Z2647⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3652,(R Z7600 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1025,(R Z4916 u76 76),Z1025,Z1025⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z3858,(R Z7707 u44 44),Z406⟩,⟨(R Z1260 u26 26),Z5125,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z6135,Z2295,Z2295⟩,⟨Z3108,(R Z6851 u44 44),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z631 15),Z4184,(R Z7835 u44 44),(R u15 Z631 15)⟩,⟨(R u32 Z1504 32),(R Z5350 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6412,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z7004 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,Z7172,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),Z5843,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7644 u92 92),(R u65 Z238 65)⟩,⟨(R u24 Z1080 24),(R (R Z4947 u76 76) u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R Z2988 u26 26),Z6738,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,Z3884,Z7731,Z455⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5177,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6880,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,(R Z4288 u86 86),Z676,Z676⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5400 u86 86) u120 120),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2524 49),(R Z6472 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7034,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3545,Z7368,(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,(R Z4793 u86 86),Z940,Z940⟩,⟨(R u104 Z2065 104),(R Z5867 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2764,(R Z6654 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),Z3749,(R Z7663 u92 92),(R u102 Z286 102)⟩,⟨Z1167,(R Z5032 u76 76),Z1167,Z1167⟩,⟨Z2187,Z6067,Z2187,Z2187⟩,⟨Z3008,Z6790,Z3008,Z3008⟩⟩,⟨⟨(R u90 Z495 90),Z4020,(R Z7760 u44 44),(R u90 Z495 90)⟩,⟨Z1393,(R Z5200 u86 86),Z1393,Z1393⟩,⟨(R Z2372 u38 38),Z6279,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3188,Z6929,Z3188,Z3188⟩⟩,⟨⟨Z710,Z4368,Z710,Z710⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2546 49),Z6500,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7107 u92 92),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7442,(R u65 Z127 65)⟩,⟨(R u24 Z976 24),Z4884,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2113,Z5972,Z2113,Z2113⟩,⟨(R u127 Z2847 127),(R Z6684 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R Z7685 u92 92),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5075 u86 86),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6829,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),(R Z7790 u44 44),(R u79 Z555 79)⟩,⟨(R Z1470 u31 31),(R Z5315 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2390,Z6319,Z2390,Z2390⟩,⟨Z3214,(R Z6981 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4624,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),Z5597,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2598 49),Z6531,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3341,Z7125,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3436,Z7160,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5822,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2665,Z6568,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3661,(R Z7625 u44 44),(R u1 Z195 1)⟩,⟨Z1048,(R Z4920 u76 76),Z1048,Z1048⟩,⟨Z2154,Z6015,Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6721,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3864,(R Z7718 u44 44),(R u1 Z423 1)⟩,⟨(R u90 Z1267 90),Z5133,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,Z6147,Z2312,Z2312⟩,⟨Z3118,Z6860,Z3118,Z3118⟩⟩,⟨⟨Z643,Z4204,Z7841,Z643⟩,⟨(R u32 Z1514 32),(R Z5357 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u104 Z2491 104),Z6436,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3239 63),Z7013,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7334 u92 92),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4748 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5847 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6608,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z258,Z3716,(R Z7649 u92 92),Z258⟩,⟨(R u24 Z1090 24),(R (R Z4951 u76 76) u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2175,Z6043,Z2175,Z2175⟩,⟨Z2992,Z6744,Z2992,Z2992⟩⟩,⟨⟨Z466,Z3902,(R Z7736 u44 44),Z466⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5184 u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2349,(R Z6246 u92 92),Z2349,Z2349⟩,⟨(R u127 Z3162 127),Z6890,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4300 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5405 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6480 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z7057,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3559,Z7413,(R u82 (R u65 Z71 65) 82)⟩,⟨Z950,(R Z4797 u86 86),Z950,Z950⟩,⟨Z2084,Z5871,Z2084,Z2084⟩,⟨(R Z2777 u38 38),Z6667,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7673 u44 44) u92 92),Z300⟩,⟨(R Z1177 u88 88),(R (R Z5039 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,Z6079,Z2204,Z2204⟩,⟨Z3012,Z6814,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z505 90),Z4036,Z7765,(R u90 Z505 90)⟩,⟨Z1404,(R (R Z5205 u86 86) u120 120),Z1404,Z1404⟩,⟨Z2378,Z6286,Z2378,Z2378⟩,⟨Z3196,Z6961,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4456,Z715,Z715⟩,⟨Z1783,(R Z5451 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6511,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7112 u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z7456 u44 44),Z139⟩,⟨Z980,(R Z4891 u120 120),Z980,Z980⟩,⟨Z2121,Z5986,Z2121,Z2121⟩,⟨(R Z2855 u120 120),Z6690,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z353,Z3814,Z7691,Z353⟩,⟨(R u24 Z1195 24),(R Z5082 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2240,Z6107,Z2240,Z2240⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z568,(R Z4116 u76 76),Z7794,Z568⟩,⟨Z1481,(R Z5322 u86 86),Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R Z6332 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3218,Z6986,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),(R Z4640 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5644 u120 120),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u49 Z2609 49),Z6536,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z7131,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7164 u44 44),(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4708,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1959 102),Z5828,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2688,Z6580,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z212 1),Z3668,(R Z7634 u92 92),(R u1 Z212 1)⟩,⟨Z1069,(R (R Z4934 u76 76) u120 120),Z1069,Z1069⟩,⟨Z2163,Z6022,Z2163,Z2163⟩,⟨Z2966,(R Z6726 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R Z7723 u44 44),(R u65 Z437 65)⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨Z2319,(R Z6152 u44 44),Z2319,Z2319⟩,⟨(R Z3122 u92 92),Z6871,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4232,(R Z7846 u44 44),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5361 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2503,(R Z6452 u92 92),Z2503,Z2503⟩,⟨(R u127 Z3249 127),Z7026,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7341 u92 92),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4768 u86 86),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R Z2002 u40 40),Z5853,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2738 113),Z6615,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R Z7654 u92 92),(R Z270 u38 38)⟩,⟨(R Z1101 u18 18),(R Z4964 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2179,(R Z6056 u92 92),Z2179,Z2179⟩,⟨(R u90 Z2998 90),(R Z6767 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z477,Z3966,Z7740,Z477⟩,⟨(R Z1362 u31 31),Z5188,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2355,Z6255,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z6896 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,(R Z4308 u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5409 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6488 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z7072,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7424 u92 92),(R u1 Z92 1)⟩,⟨Z961,(R Z4835 u120 120),Z961,Z961⟩,⟨Z2096,Z5955,Z2096,Z2096⟩,⟨(R u102 Z2796 102),(R Z6674 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R Z7677 u92 92),(R u15 Z318 15)⟩,⟨(R u24 Z1183 24),(R Z5050 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2217,(R Z6084 u44 44),Z2217,Z2217⟩,⟨(R u63 Z3025 63),(R Z6819 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4052 u76 76),(R Z7771 u44 44),(R u15 Z518 15)⟩,⟨Z1414,(R Z5244 u120 120),Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z6291,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3200,(R Z6972 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z720,Z4484,Z720,Z720⟩,⟨Z1808,Z5493,Z1808,Z1808⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6516 u44 44),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3320,(R Z7116 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3635,Z7486,(R u36 Z159 36)⟩,⟨Z990,(R Z4898 u120 120),Z990,Z990⟩,⟨Z2131,Z5992,Z2131,Z2131⟩,⟨(R u24 Z2877 24),Z6699,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z380,Z3828,Z7695,Z380⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5086 u86 86),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2274,Z6120,Z2274,Z2274⟩,⟨(R Z3092 u44 44),Z6842,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4140,(R Z7809 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R Z5326 u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6343,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z6990,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),Z4656,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z5652,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z7135,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7168,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4724 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5833,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2697 u100 100),Z6588,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R Z7640 u92 92),(R u65 Z226 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z4940 u76 76) u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2167,Z6027,Z2167,Z2167⟩,⟨Z2979,Z6730,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7727,(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),Z5173,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2340,Z6163,Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R Z6875 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4252,Z7850,(R u79 Z659 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5395 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2513 49),(R Z6458 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3253 127),(R Z7030 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,Z7351,(R u65 Z63 65)⟩,⟨Z934,(R Z4786 u86 86),Z934,Z934⟩,⟨(R u104 Z2010 104),Z5859,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),Z6623,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3739,(R Z7658 u92 92),Z275⟩,⟨(R u24 Z1133 24),(R (R Z4999 u76 76) u120 120),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2183,Z6062,Z2183,Z2183⟩,⟨(R u90 Z3004 90),(R Z6781 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3988 u86 86),Z7756,(R Z484 u26 26)⟩,⟨(R Z1388 u92 92),Z5192,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2364,Z6264,Z2364,Z2364⟩,⟨Z3183,Z6900,Z3183,Z3183⟩⟩,⟨⟨Z704,Z4352,Z704,Z704⟩,⟨Z1712,(R Z5414 u86 86),Z1712,Z1712⟩,⟨Z2541,Z6494,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z7081,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7434,(R u65 Z116 65)⟩,⟨(R Z967 u81 81),Z4876,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2108,Z5966,Z2108,Z2108⟩,⟨(R u63 Z2815 63),(R Z6679 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3773,(R (R Z7681 u44 44) u92 92),(R u79 Z334 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5055 u76 76) u120 120),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2225,Z6091,Z2225,Z2225⟩,⟨(R u63 Z3037 63),(R Z6825 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4072 u76 76),Z7784,(R u15 Z530 15)⟩,⟨Z1457,(R Z5307 u120 120),Z1457,Z1457⟩,⟨Z2386,Z6310,Z2386,Z2386⟩,⟨Z3210,(R (R Z6977 u44 44) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),Z4500,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R Z5507 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,Z6522,Z2594,Z2594⟩,⟨Z3325,Z7120,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z179,Z3642,(R Z7575 u92 92),Z179⟩,⟨Z1006,(R Z4908 u76 76),Z1006,Z1006⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3843,Z7701,(R u104 Z392 104)⟩,⟨(R u24 Z1205 24),Z5101,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2291 u76 76),Z6128,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3097 u44 44),Z6846,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,Z4168,Z7816,Z618⟩,⟨Z1499,(R Z5346 u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z6996 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z748 79),Z4668,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5699 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6556,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7141,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7151,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4684 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R u36 Z2655 36),Z6564,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3654,Z7602,(R (R Z192 u76 76) u100 100)⟩,⟨Z1027,(R Z4917 u76 76),Z1027,Z1027⟩,⟨Z2145,(R Z6010 u44 44),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6718,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,Z7708,(R u1 Z411 1)⟩,⟨(R u90 Z1262 90),Z5126,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨Z3109,Z6852,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z632 15),Z4188,(R Z7836 u44 44),(R u15 Z632 15)⟩,⟨Z1508,(R Z5351 u86 86),Z1508,Z1508⟩,⟨(R Z2477 u44 44),Z6416,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3234 63),Z7006,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7297,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R (R Z4735 u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1969 102),(R Z5844 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R Z7646 u92 92),(R u65 Z239 65)⟩,⟨Z1084,(R (R Z4948 u76 76) u86 86),Z1084,Z1084⟩,⟨Z2172,Z6039,Z2172,Z2172⟩,⟨(R Z2989 u26 26),Z6739,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z3885,Z7732,Z459⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5178,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6881,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4292 u86 86),Z688,Z688⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5401 u86 86),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2525 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z7035,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R Z7389 u44 44),(R u65 Z68 65)⟩,⟨Z941,(R Z4794 u86 86),Z941,Z941⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5868,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2768,(R Z6656 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R Z7664 u92 92),(R u102 Z288 102)⟩,⟨Z1168,(R Z5035 u76 76),Z1168,Z1168⟩,⟨Z2188,Z6068,Z2188,Z2188⟩,⟨(R u90 Z3009 90),Z6791,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4024,(R Z7761 u44 44),(R u90 Z502 90)⟩,⟨(R u32 Z1399 32),(R Z5201 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2375,Z6280,Z2375,Z2375⟩,⟨Z3189,(R Z6934 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z711,Z4440,Z711,Z711⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6503,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z7108 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7444,(R u65 Z128 65)⟩,⟨(R u24 Z977 24),Z4885,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2115,Z5980,Z2115,Z2115⟩,⟨(R u127 Z2849 127),(R Z6686 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7686 u92 92),(R u79 Z344 79)⟩,⟨(R u24 Z1192 24),(R Z5076 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z6099,Z2236,Z2236⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4104 u76 76),Z7791,(R u79 Z556 79)⟩,⟨(R Z1471 u31 31),(R Z5319 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u102 Z2391 102),Z6326,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3215,Z6982,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),Z5628,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2606 49),Z6532,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3352,Z7126,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,Z7161,(R u1 Z9 1)⟩,⟨Z758,(R Z4700 u120 120),Z758,Z758⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5824,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u36 Z2667 36),Z6570,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3663,(R Z7626 u44 44),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z4921 u76 76) u86 86),Z1063,Z1063⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6722,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,Z7720,(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),Z5134,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2315,Z6148,Z2315,Z2315⟩,⟨(R Z3119 u92 92),Z6861,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4208,(R Z7843 u44 44),(R u79 Z645 79)⟩,⟨(R u32 Z1515 32),(R Z5358 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2493,Z6444,Z2493,Z2493⟩,⟨(R u63 Z3241 63),Z7014,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z7338 u44 44) u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z5848,Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6610 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z261,Z3718,(R Z7650 u92 92),Z261⟩,⟨(R u24 Z1091 24),(R Z4953 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2176,Z6051,Z2176,Z2176⟩,⟨Z2994,Z6745,Z2994,Z2994⟩⟩,⟨⟨Z470,Z3922,Z7737,Z470⟩,⟨Z1341,Z5185,Z1341,Z1341⟩,⟨Z2351,(R Z6248 u92 92),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6891,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,(R (R Z4301 u86 86) u120 120),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6482 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7067,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7414,Z88⟩,⟨Z951,(R Z4798 u86 86),Z951,Z951⟩,⟨Z2089,(R Z5872 u120 120),Z2089,Z2089⟩,⟨(R Z2778 u38 38),Z6668,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,(R Z7674 u92 92),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z5046 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2211 u44 44),Z6080,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R Z507 u76 76),(R Z4040 u120 120),Z7766,(R Z507 u76 76)⟩,⟨(R u32 Z1411 32),(R Z5206 u86 86),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u102 Z2379 102),Z6287,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3197,Z6962,Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4460 u120 120),Z717,Z717⟩,⟨Z1784,Z5453,Z1784,Z1784⟩,⟨(R u113 Z2570 113),Z6512,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R (R Z7113 u44 44) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7458,Z141⟩,⟨(R u24 Z987 24),Z4894,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2125,Z5988,Z2125,Z2125⟩,⟨(R u24 Z2863 24),Z6691,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u24 Z356 24),Z3816,(R Z7692 u44 44),(R u24 Z356 24)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5083 u86 86),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6836,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,(R Z4120 u76 76),Z7795,Z576⟩,⟨Z1482,(R Z5323 u86 86),Z1482,Z1482⟩,⟨Z2397,Z6334,Z2397,Z2397⟩,⟨Z3219,(R Z6987 u44 44),Z3219,Z3219⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4644,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5646,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7132 u44 44),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7165 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4712 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5829 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6582 u44 44),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R Z7635 u92 92),(R u1 Z213 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4935 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2164,Z6023,Z2164,Z2164⟩,⟨Z2968,Z6727,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7724 u44 44),(R u65 Z440 65)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨Z2327,Z6155,Z2327,Z2327⟩,⟨(R Z3123 u92 92),Z6872,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4236,(R Z7847 u44 44),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R Z5362 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2509 49),(R Z6454 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z7027 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z7348 u44 44),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4769,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u104 Z2004 104),(R Z5854 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),Z6616,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3724,(R (R Z7655 u44 44) u92 92),(R Z271 u38 38)⟩,⟨Z1129,(R (R Z4988 u76 76) u120 120),Z1129,Z1129⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨(R u90 Z3001 90),(R Z6774 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z481,(R Z3976 u76 76),Z7744,Z481⟩,⟨(R Z1364 u31 31),Z5189,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨Z3175,Z6897,Z3175,Z3175⟩⟩,⟨⟨Z697,(R Z4312 u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5411 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6490 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z7073,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R (R Z7429 u44 44) u92 92),(R u1 Z100 1)⟩,⟨(R Z964 u81 81),Z4836,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2104,Z5956,Z2104,Z2104⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6675 u44 44),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R (R Z7678 u44 44) u92 92),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5051 u76 76) u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2218,Z6087,Z2218,Z2218⟩,⟨(R u63 Z3030 63),(R Z6820 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4057 u76 76) u86 86),Z7773,(R u15 Z519 15)⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z6292,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3201,(R Z6973 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z721,Z4488,Z721,Z721⟩,⟨Z1811,(R Z5500 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2575 113),Z6518,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,(R Z7117 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3637,(R Z7568 u92 92),(R u36 Z161 36)⟩,⟨(R Z994 u18 18),(R Z4901 u120 120),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨(R Z2880 u40 40),Z6700,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3829,Z7696,(R u104 Z383 104)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5087 u86 86),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2280,(R Z6122 u92 92),Z2280,Z2280⟩,⟨(R Z3094 u44 44),(R Z6843 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4144,(R Z7810 u44 44),(R Z588 u44 44)⟩,⟨Z1495,(R Z5340 u86 86),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6347,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,Z6991,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z745 79),Z4660,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z5689,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6551 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7169,(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4728 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5834,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6590,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R Z7641 u92 92),(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R (R Z4944 u76 76) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2168,Z6028,Z2168,Z2168⟩,⟨Z2982,Z6732,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7728,(R u65 Z449 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5174,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2341,Z6164,Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z6876 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4256 u86 86),Z7851,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6460 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z7031,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3528,(R Z7357 u44 44),(R u82 (R u65 Z64 65) 82)⟩,⟨Z936,(R Z4787 u86 86),Z936,Z936⟩,⟨Z2029,(R Z5863 u120 120),Z2029,Z2029⟩,⟨Z2750,Z6624,Z2750,Z2750⟩⟩,⟨⟨(R u102 Z277 102),Z3742,(R Z7659 u92 92),(R u102 Z277 102)⟩,⟨(R u24 Z1135 24),(R Z5000 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2184,Z6063,Z2184,Z2184⟩,⟨Z3005,Z6782,Z3005,Z3005⟩⟩,⟨⟨(R Z485 u26 26),Z3992,Z7757,(R Z485 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5193 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2367,Z6272,Z2367,Z2367⟩,⟨Z3185,Z6921,Z3185,Z3185⟩⟩,⟨⟨Z705,Z4356,Z705,Z705⟩,⟨(R Z1737 u38 38),(R (R Z5415 u86 86) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2542 49),Z6495,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7095 u92 92),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7435,(R u65 Z117 65)⟩,⟨(R Z969 u81 81),Z4877,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2109,Z5967,Z2109,Z2109⟩,⟨(R u63 Z2821 63),(R Z6680 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R Z7682 u92 92),(R u79 Z335 79)⟩,⟨(R u24 Z1188 24),(R Z5057 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6826 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4076 u76 76),(R Z7787 u44 44),(R u15 Z531 15)⟩,⟨Z1465,(R Z5310 u120 120),Z1465,Z1465⟩,⟨Z2387,Z6311,Z2387,Z2387⟩,⟨Z3211,(R Z6978 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),(R Z4504 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z5591,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2595 49),Z6526,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,Z7122,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3644,(R Z7583 u44 44),(R Z188 u76 76)⟩,⟨(R u82 Z1012 82),(R Z4913 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2141,Z5999,Z2141,Z2141⟩,⟨(R u49 Z2926 49),Z6707,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3847,Z7702,(R u104 Z394 104)⟩,⟨Z1235,Z5115,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),Z6130,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3099,Z6847,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z620 15),Z4172,Z7817,(R u15 Z620 15)⟩,⟨Z1500,(R Z5347 u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6406,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,Z6998,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z749 79),Z4672,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z5701,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2635 113),Z6558,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3415,Z7142,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R Z7158 u44 44),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5819,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u36 Z2661 36),Z6566,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3656,Z7603,(R (R Z193 u76 76) u100 100)⟩,⟨Z1045,(R (R Z4918 u76 76) u120 120),Z1045,Z1045⟩,⟨Z2146,(R Z6011 u44 44),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6719 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7709,(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),Z5130,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,Z6139,Z2303,Z2303⟩,⟨Z3111,Z6854,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z633 15),(R Z4192 u86 86),Z7837,(R u15 Z633 15)⟩,⟨Z1509,(R Z5355 u86 86),Z1509,Z1509⟩,⟨(R Z2478 u40 40),(R Z6430 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7332 u92 92),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4738 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1970 102),Z5845,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2712 49),Z6600,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3706,(R (R Z7647 u44 44) u92 92),Z244⟩,⟨Z1085,(R (R (R Z4949 u76 76) u86 86) u120 120),Z1085,Z1085⟩,⟨Z2173,Z6040,Z2173,Z2173⟩,⟨(R Z2990 u26 26),Z6742,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z460,Z3886,Z7733,Z460⟩,⟨(R u90 Z1333 90),Z5182,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6882,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4293 u86 86),Z689,Z689⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5402 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2526 113),(R (R Z6476 u44 44) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z7036,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3553,(R Z7390 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z948,(R Z4795 u86 86),Z948,Z948⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z5869 u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R Z2774 u38 38),Z6659,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3758,(R Z7665 u92 92),(R u102 Z291 102)⟩,⟨Z1171,(R Z5037 u76 76),Z1171,Z1171⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u90 Z3010 90),Z6809,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z503,Z4028,(R Z7762 u44 44),Z503⟩,⟨(R u32 Z1400 32),(R Z5202 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u102 Z2376 102),Z6282,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3194,Z6935,Z3194,Z3194⟩⟩,⟨⟨Z713,Z4444,Z713,Z713⟩,⟨(R u36 Z1770 36),(R Z5440 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R Z7109 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7450,(R u65 Z129 65)⟩,⟨Z978,(R Z4886 u120 120),Z978,Z978⟩,⟨Z2116,(R Z5982 u92 92),Z2116,Z2116⟩,⟨(R u127 Z2850 127),(R Z6687 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R Z7687 u92 92),(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5080 u86 86),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2237,Z6100,Z2237,Z2237⟩,⟨(R u127 Z3057 127),Z6833,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4108 u76 76),Z7792,(R u79 Z557 79)⟩,⟨(R Z1473 u31 31),(R Z5320 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u102 Z2392 102),Z6328,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3216,Z6983,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),Z4632,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1834 36),(R Z5635 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2607 49),Z6534,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,Z7127,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,Z7162,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4701,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),(R Z5825 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2669,Z6571,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z201 1),Z3665,Z7630,(R u1 Z201 1)⟩,⟨Z1064,(R Z4924 u76 76),Z1064,Z1064⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨Z2961,Z6723,Z2961,Z2961⟩⟩,⟨⟨Z429,Z3868,Z7721,Z429⟩,⟨(R u90 Z1271 90),(R Z5135 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2316,(R Z6150 u44 44),Z2316,Z2316⟩,⟨(R Z3120 u92 92),(R Z6869 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4224,(R Z7844 u44 44),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R Z5359 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u104 Z2497 104),Z6448,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7024,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7339 u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4752 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z5849,Z1990,Z1990⟩,⟨(R u113 Z2732 113),(R Z6611 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z268,Z3719,(R Z7651 u92 92),Z268⟩,⟨(R u24 Z1092 24),(R Z4962 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R u90 Z2995 90),Z6746,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z472,Z3958,Z7738,Z472⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨Z2352,Z6250,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6892,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R (R Z4303 u86 86) u120 120),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5407 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6483 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7070 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,Z7420,(R u1 Z89 1)⟩,⟨Z952,Z4800,Z952,Z952⟩,⟨Z2090,(R Z5935 u44 44),Z2090,Z2090⟩,⟨(R Z2779 u38 38),Z6671,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R Z7675 u92 92),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R Z5047 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6082 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z6816,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z4044,Z7767,Z512⟩,⟨(R u32 Z1412 32),(R Z5207 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2380,Z6288,Z2380,Z2380⟩,⟨Z3198,Z6968,Z3198,Z3198⟩⟩,⟨⟨Z718,Z4464,Z718,Z718⟩,⟨Z1785,Z5484,Z1785,Z1785⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6514 u44 44),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3318,(R Z7114 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3620,Z7459,(R u36 Z150 36)⟩,⟨(R u24 Z988 24),(R Z4895 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2128,Z5990,Z2128,Z2128⟩,⟨(R u24 Z2872 24),Z6695,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3817,Z7693,(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5084 u86 86),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2269,Z6110,Z2269,Z2269⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨Z579,(R Z4128 u86 86),Z7796,Z579⟩,⟨Z1490,(R (R Z5324 u86 86) u120 120),Z1490,Z1490⟩,⟨Z2401,Z6336,Z2401,Z2401⟩,⟨Z3220,Z6988,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z742 79),Z4648,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5647 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6540,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,Z7133,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z7166 u44 44),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4716,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5831,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2695 u120 120),(R Z6584 u44 44),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R Z7638 u44 44) u92 92),(R u65 Z221 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z4937 u76 76) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2165,Z6024,Z2165,Z2165⟩,⟨Z2971,Z6728,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7725 u44 44),(R u65 Z441 65)⟩,⟨(R Z1287 u81 81),Z5168,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,Z6156,Z2338,Z2338⟩,⟨Z3124,Z6873,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4240,(R Z7848 u44 44),(R u79 Z657 79)⟩,⟨Z1536,(R Z5393 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z6455 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7028 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,Z7349,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4781 u120 120),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u104 Z2006 104),Z5856,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2743 113),Z6618,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R Z7656 u92 92),(R Z272 u38 38)⟩,⟨(R u24 Z1130 24),(R Z4989 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2181,Z6059,Z2181,Z2181⟩,⟨Z3002,Z6776,Z3002,Z3002⟩⟩,⟨⟨(R Z482 u26 26),Z3980,(R Z7754 u44 44),(R Z482 u26 26)⟩,⟨(R Z1366 u31 31),(R Z5190 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2360,Z6260,Z2360,Z2360⟩,⟨Z3177,Z6898,Z3177,Z3177⟩⟩,⟨⟨Z702,Z4320,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5412 u86 86) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6491 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7077 u44 44),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R Z7431 u92 92),(R u1 Z104 1)⟩,⟨(R Z965 u81 81),(R Z4846 u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2105,Z5959,Z2105,Z2105⟩,⟨Z2806,(R Z6676 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R (R Z7679 u44 44) u92 92),(R u79 Z328 79)⟩,⟨(R u24 Z1185 24),(R Z5053 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2219,Z6088,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R Z6823 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4059 u76 76) u86 86),(R Z7782 u44 44),(R u15 Z524 15)⟩,⟨Z1452,Z5288,Z1452,Z1452⟩,⟨Z2384,(R Z6302 u92 92),Z2384,Z2384⟩,⟨Z3208,(R Z6974 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z722,Z4492,Z722,Z722⟩,⟨(R Z1812 u100 100),(R Z5503 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6519,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3322,Z7118,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z162,Z3639,(R (R Z7573 u44 44) u92 92),Z162⟩,⟨(R u82 Z999 82),(R Z4902 u120 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2134,Z5995,Z2134,Z2134⟩,⟨Z2912,Z6702,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z386 104),Z3830,Z7697,(R u104 Z386 104)⟩,⟨(R u24 Z1201 24),Z5090,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2289 u100 100),Z6126,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3095 u44 44),Z6844,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z7811 u44 44),(R Z590 u44 44)⟩,⟨Z1496,(R Z5344 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6992,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z746 79),(R Z4661 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),Z5691,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6552 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7139,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7170,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4731,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5839,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6594,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R Z7642 u92 92),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),(R (R Z4945 u76 76) u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2169,Z6031,Z2169,Z2169⟩,⟨Z2986,(R Z6736 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z3882,Z7729,(R u65 Z450 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5175 u120 120),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z6878,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,(R Z4264 u86 86),Z7852,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5398 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6464 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z7032,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7360,(R u65 Z65 65)⟩,⟨Z937,(R Z4791 u86 86),Z937,Z937⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5864,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2753,Z6627,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3745,(R Z7661 u92 92),(R u102 Z282 102)⟩,⟨Z1148,(R Z5001 u76 76),Z1148,Z1148⟩,⟨Z2185,Z6064,Z2185,Z2185⟩,⟨(R u90 Z3006 90),Z6783,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4000,Z7758,(R u90 Z491 90)⟩,⟨(R Z1390 u92 92),(R Z5195 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2369 u38 38),(R Z6275 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3186,Z6922,Z3186,Z3186⟩⟩,⟨⟨Z708,(R Z4360 u120 120),Z708,Z708⟩,⟨(R u102 Z1755 102),(R (R Z5416 u86 86) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2543 49),Z6496,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7103,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7439 u44 44),(R u65 Z118 65)⟩,⟨Z970,Z4878,Z970,Z970⟩,⟨Z2110,Z5968,Z2110,Z2110⟩,⟨(R u63 Z2826 63),(R Z6682 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R Z7683 u92 92),(R u79 Z340 79)⟩,⟨(R u24 Z1189 24),(R Z5070 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z6827 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4092 u76 76),(R Z7788 u44 44),(R u79 Z550 79)⟩,⟨(R Z1468 u31 31),(R Z5311 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u102 Z2388 102),Z6312,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3212,(R Z6979 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),Z4508,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5595 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2596 49),Z6528,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,(R Z7123 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3645,(R Z7592 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4914 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2142,Z6000,Z2142,Z2142⟩,⟨(R u49 Z2930 49),Z6711,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3848,Z7703,(R u104 Z397 104)⟩,⟨(R Z1256 u26 26),Z5122,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6131,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3100,Z6848,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R Z7833 u44 44),(R u15 Z621 15)⟩,⟨(R u32 Z1502 32),(R Z5348 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6408,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,Z6999,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1905 102),(R Z5702 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2636 113),Z6559,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,Z7143,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35986 ok35986)
