import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 120956211920916) (lf 57349)) (node (lf 819750800901554310) (lf 7896026197850478526480) (lf 1062958370959065158) (lf 819750800901554310)) (node (lf 63227757764691) (lf 1135017065582231604) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211051) (lf 1062958370959122502) (lf 7584211051) (lf 7584211051))) (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9002839860469435924516) (lf 9740205138888510980100)) (node (lf 1417361) (lf 1116978477548339228) (lf 1417361) (lf 1417361)) (node (lf 103972048137830297584173128) (lf 8265123242996786741326) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434528969722038816768052) (lf 9002677715489687502856) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 9002956955159259398182) (lf 12013707411)) (node (lf 138001260109995) (lf 1008908577555300392) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 111057050353676) (lf 1843297) (lf 1843297)) (node (lf 16846250203) (lf 8707809033486695284744) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 109956800512035) (lf 8707908139066776682552) (lf 85837127537679366701088780)) (node (lf 13490512069) (lf 7896134299634698403884) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1062972118746890278) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 891820483057057804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3547567) (lf 8560199058696801173524) (lf 1335431)) (node (lf 1400875) (lf 8043744265628499492880) (lf 9003056054142271029322) (lf 1400875)) (node (lf 1089990970752647314) (lf 1117010363385823284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 115455096979538) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3309929) (lf 9002893903664964468772) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 8043744272225569259548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 1117024657037197396) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 7453232278088559411208) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981059645553156100) (lf 100059182333987) (lf 8560199070791429079082) (lf 10182981059645553156100)) (node (lf 680003) (lf 119852807913512) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 765693306889125908) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 909808493555515404) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 6420169578360718196752) (lf 127556905664586) (lf 221207)) (node (lf 99740291233317385788735498) (lf 8855446056262632734764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 1062947375842844722) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 1098989367538040844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 900805692213231644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 1116992771199762486) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 1044957723861254236) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 3375481) (lf 1098968476817227812) (lf 3154255887)) (node (lf 65424633258007) (lf 981879282806915112) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369947) (lf 9127583752) (lf 8389369947) (lf 8389369947)) (node (lf 66527500640313) (lf 8560090965708674318344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 7748542335944778924082) (lf 12282159239)) (node (lf 56630687883271) (lf 1135039055815114792) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 1007727) (lf 1044925280483049484) (lf 1007727) (lf 1007727))) (node (node (lf 6509830161) (lf 1134986279256391696) (lf 134156257230956) (lf 6509830161)) (node (lf 6241689613) (lf 8264979110216524578862) (lf 6241689613) (lf 6241689613)) (node (lf 8255266891) (lf 13556768842) (lf 8255266891) (lf 8255266891)) (node (lf 3391773) (lf 7231862348601457147924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 7305712384087305895972) (lf 9597689991)) (node (lf 25841409253391) (lf 9150359765465805717532) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 9150548940839411433544) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 882780298318807048) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 107763280150566) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 109955995041832) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 1098953083654496264) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 7748515291257270468616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959644171) (lf 1116988376039227438) (lf 115461069619256) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 7379517379178834346028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 90166329540644) (lf 15369543845) (lf 15369543845)) (node (lf 8658067577) (lf 945853783786012684) (lf 8658067577) (lf 8658067577))) (node (node (lf 94569074278532) (lf 8043564121643404345360) (lf 1098986069003272260) (lf 94569074278532)) (node (lf 15101190345) (lf 9298239972726016966702) (lf 15101190345) (lf 15101190345)) (node (lf 7584194661) (lf 107758515585092) (lf 7584194661) (lf 7584194661)) (node (lf 3309863) (lf 6789203541226405904404) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 7453367392674450538516) (lf 155655)) (node (lf 8486322024707295297670) (lf 8043618164838932889616) (lf 9003074066341757288518) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 1008919572671742004) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 9740205152083120300036) (lf 3490145) (lf 115459727441956) (lf 9740205152083120300036)) (node (lf 1466419) (lf 8265042150715703230492) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 9298276019115222040654) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104933028069) (lf 6789140484234552836104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 774708756574732316) (lf 9003001991155533185062) (lf 12013756563)) (node (lf 137451504287914) (lf 927851479636181032) (lf 137451504287914) (lf 137451504287914)) (node (lf 12987084341976450695200) (lf 6376062988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 1062924286098604040) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875768844) (lf 131952334995540) (lf 115461874925636) (lf 10478164982626875768844)) (node (lf 128106595147913) (lf 9150512896649229615148) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 882798991828877354) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260675) (lf 990899676335603724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3293509) (lf 8117513229723985657876) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8855419019271705673744) (lf 1098993765584666706) (lf 90068884478223274941366282)) (node (lf 64327403610195) (lf 1117015860944044084) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723048) (lf 1062964968028889170) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559947) (lf 3408241) (lf 9002902910864219226148) (lf 15944059559947)) (node (lf 29140480991253) (lf 9150593952646429409308) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 9150593984532266614870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 8707610875103090622472) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 119857706909736) (lf 11946098738) (lf 1237015)) (node (lf 1728707) (lf 138546787287080) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 1062930883167813644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 8264843985735028801552) (lf 127557442535506) (lf 188431)) (node (lf 1053962173398212802) (lf 9298239971626505338924) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789388489) (lf 14966784056) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408145) (lf 127550328864780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 8117315080136474017828) (lf 11074183301)) (node (lf 24741897609229) (lf 1116978477548240924) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 900822185693216826) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 1099000919389798492) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3473785) (lf 9003056033251550101540) (lf 9731956875)) (node (lf 101717107957927) (lf 1135001672419213352) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 891787499385962504) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643491687329514818043960) (lf 8560117987306438590472) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416376981) (lf 963864889196724268) (lf 945853784188928050) (lf 12416376981)) (node (lf 98531217821732469624815622) (lf 7895990184446622285868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 2105595) (lf 828753594659684364) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 7895981161854204739600) (lf 909834882774548548) (lf 352291)) (node (lf 1495254456089526284) (lf 9150512897748741242926) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 15906726091) (lf 1826904) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 738671708655091732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 8117369123332002562084) (lf 11208351879)) (node (lf 11745452199) (lf 7379481341585722294300) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553853078) (lf 8855446071655795523656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 74772696367112) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 3539327) (lf 129753513033766) (lf 1224996691971768328)) (node (lf 11511308765289750364200) (lf 119852807651368) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1135030266232520860) (lf 90166329114636) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 7453376393276635529224) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 119857706909748) (lf 129754720993336) (lf 10537361547)) (node (lf 57729259987013) (lf 9150404810258172526636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1062939679261450276) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 882806686598234124) (lf 8658034785) (lf 8658034785))) (node (node (lf 1026915284114751620) (lf 9297942718657935556624) (lf 8707908145663846449220) (lf 1026915284114751620)) (node (lf 15101190289) (lf 963870381587218484) (lf 15101190289) (lf 15101190289)) (node (lf 8389500973) (lf 1044942872669577284) (lf 8389500973) (lf 8389500973)) (node (lf 3162411) (lf 7453286327881157722132) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 9150485859658302554128) (lf 990902974870650954) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 117653516222516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 990902975072010314) (lf 16175194287) (lf 16175194287))) (node (node (lf 13490069641) (lf 3195235) (lf 129753378816036) (lf 13490069641)) (node (lf 63225878437907) (lf 8265069172313467502620) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 1117010363385823316) (lf 67626206978123) (lf 67626206978123)) (node (lf 136355885498596) (lf 7453223270889304653832) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 1008892084880695324) (lf 801734198066298922) (lf 1220629)) (node (lf 516155) (lf 1080973869248479272) (lf 516155) (lf 516155)) (node (lf 843877) (lf 127558314950668) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120956816408724) (lf 1080983768276009050) (lf 134153572876356) (lf 120956816408724)) (node (lf 15638012041) (lf 1008900880974118956) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642281) (lf 1044928579018416170) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 108857557303308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1062930883168370708) (lf 1409359877)) (node (lf 96218878664843) (lf 9150666003643397701648) (lf 1044956066809086040) (lf 96218878664843)) (node (lf 51132995624981) (lf 1135043453861691444) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 120952655151192) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 3506545) (lf 8560199067492894195748) (lf 24740957921293)) (node (lf 64325255864357) (lf 783720896249823272) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 8117333079141820743688) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 131952334995496) (lf 134152364916786) (lf 5838659591)) (node (lf 125907571875973) (lf 1008926169741606952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 891794096455729172) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 828752495148040204) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 79168327188496) (lf 15570108504) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1008901980485484590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1044936275599810616) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 1098999263142838284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3457357) (lf 6789167521225479897124) (lf 1105927)) (node (lf 11068532857727317475340) (lf 6715389547731715719196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 963880277192114248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896979) (lf 1099008059235991647) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 3309947) (lf 8560054953404329705510) (lf 13892706443)) (node (lf 135802102669479) (lf 95663149137960) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 945830694914506760) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554745) (lf 111059801817096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10067542152) (lf 1116987276527599660) (lf 990889780731117618) (lf 10067542152)) (node (lf 113812943986823) (lf 927836086473228332) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 14966620196) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 1062940778772611084) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 9150359758868735950864) (lf 9002920942854914785348) (lf 1400995)) (node (lf 12322920488879339913230) (lf 1008901980485746734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250187) (lf 15839518828) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 9002749779680795328532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 101166076067876) (lf 13356032135)) (node (lf 16040452263) (lf 9150368772665060474908) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 9298239987019668127816) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 1098953083653816328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 774708755769425936) (lf 882796792335859750) (lf 1204243)) (node (lf 2039993) (lf 138546787024936) (lf 2039993) (lf 2039993)) (node (lf 794719) (lf 101161445556236) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 9002902895471056437256) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 981884785264377910) (lf 9002893914660080746552) (lf 14698111123)) (node (lf 57729259986953) (lf 8855274919476792344620) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 13288128524) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540153895) (lf 79170474770448) (lf 8117477228414757322822) (lf 56628540153895)) (node (lf 131956429406408) (lf 1008908577555300404) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104396091565) (lf 1098986069003329604) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391789) (lf 8560090972305744085012) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 891794095985967124) (lf 1335429)) (node (lf 57728185999397) (lf 1008885487811330064) (lf 8560280153176907939914) (lf 57728185999397)) (node (lf 133605361344659) (lf 136347495596084) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040714415) (lf 1062960569982378058) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 3342691) (lf 882795692824231972) (lf 2885902347)) (node (lf 837769598262853778) (lf 1008892084881096732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 1117012562409111636) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 8707601867903835865096) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 95668450738216) (lf 120957688315946) (lf 10182981046450943836164)) (node (lf 2097336) (lf 1080977167783411752) (lf 2097336) (lf 2097336)) (node (lf 942187) (lf 134155384815628) (lf 942187) (lf 942187)) (node (lf 14020088513050675347548) (lf 747678904554258444) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270359) (lf 1135039058432458864) (lf 129755660517446) (lf 270359)) (node (lf 7181295691) (lf 8265105209906579554348) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 1004410480989077554) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408135) (lf 111056580591628) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 9003056024455457079316) (lf 2483134469)) (node (lf 102816082649227) (lf 783712100156768284) (lf 1099005860212703320) (lf 102816082649227)) (node (lf 51133264076869) (lf 8855364996966898057270) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177961) (lf 129757338239064) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 9002956954059747770404) (lf 80999653353768227677749252)) (node (lf 11363716797751741530132) (lf 900814488306286632) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 7453286321284087955464) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1499287) (lf 138549404860456) (lf 891810588660383794) (lf 1499287)) (node (lf 1026930679425286276) (lf 1080987063388209192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 909817289648668684) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 981863889644093456) (lf 129757136912476) (lf 1826967)) (node (lf 7315628107) (lf 819750795330633774) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621449416) (lf 13154115652) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 9002776810074652622884) (lf 4764852231)) (node (lf 15906218155) (lf 7895981168451274506268) (lf 15906218155) (lf 15906218155)) (node (lf 65426780905495) (lf 1117002666804412488) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 747672307484426248) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 828753596807315494) (lf 7600842263877932630150)) (node (lf 1107986675685277846) (lf 1116988373152940072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369885) (lf 990866691188293640) (lf 8389369885) (lf 8389369885)) (node (lf 136905641238713) (lf 127552476479496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 837765199141748782) (lf 9003001997752602951730) (lf 1269787)) (node (lf 118211393151111) (lf 1008900880973856812) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 909817291058266148) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 882798990016725004) (lf 2023647) (lf 2023647))) (node (node (lf 55528894341157) (lf 7379481334988652527632) (lf 9002956971651933814852) (lf 55528894341157)) (node (lf 16040714439) (lf 8855446057362144362542) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 909834883244310596) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 8560036929110215540756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 828752497295687716) (lf 40133315338247)) (node (lf 11745468561) (lf 85767544537116) (lf 11745468561) (lf 11745468561)) (node (lf 53332287332425) (lf 1080977167783460942) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329300565) (lf 7231790284410349322248) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 9002902911963730853926) (lf 5570453523)) (node (lf 11585104751532957909034) (lf 1080963973643681832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843423) (lf 107758515421196) (lf 1843423) (lf 1843423)) (node (lf 16980599003) (lf 8560199052099731406856) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 900822190994817082) (lf 9002956965054864048184) (lf 8043618171440365453450)) (node (lf 57730333745161) (lf 8855337969871575646252) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 2105593) (lf 14764703756) (lf 2105593) (lf 2105593))) (node (node (lf 88859811120685952419553314) (lf 1080943082922737680) (lf 8560235114981610897478) (lf 88859811120685952419553314)) (node (lf 1080987069697294480) (lf 963880277192015924) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1080994218402152620) (lf 945864779774967878) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440943) (lf 108861583835156) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 127553281785876) (lf 155653)) (node (lf 1035927981531652258) (lf 8043600150440423374864) (lf 1098987168514900038) (lf 1035927981531652258)) (node (lf 63228026200147) (lf 113255335444532) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211047) (lf 1062972120894373958) (lf 7584211047) (lf 7584211047))) (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 107763145932836) (lf 79791760605864921497911300)) (node (lf 1974445) (lf 1134992876326256668) (lf 1974445) (lf 1974445)) (node (lf 12691792317210438565960) (lf 9150593980134220103758) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 112434676543674628493180980) (lf 6125057697579801018376) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 1044926379995103270) (lf 14161191059)) (node (lf 138001260109979) (lf 1080966172666970152) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695256) (lf 122609103093772) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846250171) (lf 9002956938666584981512) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 109962102210632) (lf 9003056044246666379320) (lf 10478164982626875818004)) (node (lf 110514274869385) (lf 8043708252224643252268) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1098969576328912934) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 909834881834975244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8707773011286746021908) (lf 1204363)) (node (lf 32438747504683) (lf 8265105194513416765456) (lf 9003074068540780544074) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 1008926169741606964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 122609640079442) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3342697) (lf 7453376408669798318116) (lf 13624369291)) (node (lf 31339638579237) (lf 8265105201110486532124) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 1135039055815114836) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 747672310840082440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 100066497314856) (lf 101167015591986) (lf 10537312403)) (node (lf 1614019) (lf 123151745450024) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004396185324437524) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 945837291111350284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 702640710196887568) (lf 129755928952906) (lf 221199)) (node (lf 129207314800843) (lf 9150593961442522431532) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404873) (lf 1062972119552196658) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326217) (lf 115454627168268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 91270471270436) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 85767544438812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327403610133) (lf 8855401025763917086774) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952553) (lf 1062970465587028060) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 3408249) (lf 8560280132286187012132) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 1008900880973791272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869853) (lf 14966390792) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955258445950943320) (lf 9002812823478508863496) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 900814494413422636) (lf 909824987169898546) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 1135043453861691432) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 1062939679260966924) (lf 974959) (lf 974959))) (node (node (lf 1335331) (lf 774698304234946576) (lf 891820484265033796) (lf 1335331)) (node (lf 7315431437) (lf 900815588623450158) (lf 7315431437) (lf 7315431437)) (node (lf 7181262891) (lf 14966931530) (lf 7181262891) (lf 7181262891)) (node (lf 3440925) (lf 7305649324896429572116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 7453286336677250744356) (lf 10134560903)) (node (lf 61026049810471) (lf 9297933718055750565916) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 8265123239698251857992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 891787497707765768) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 3441023) (lf 11140792358) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 113254932578344) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295962) (lf 1099000913752653832) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410180968632) (lf 882780299661443080) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107127819) (lf 1135002774548742190) (lf 12348751928) (lf 6107127819)) (node (lf 8486466157489704943750) (lf 819749695819005996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 122606553071652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067569) (lf 97862440861708) (lf 8658067569) (lf 8658067569))) (node (node (lf 125355869642914) (lf 8264925050528321617936) (lf 8560280149878373056580) (lf 125355869642914)) (node (lf 16174932169) (lf 9298276001523035996206) (lf 16174932169) (lf 16174932169)) (node (lf 8389533805) (lf 122608700555332) (lf 8389533805) (lf 8389533805)) (node (lf 3326247) (lf 97866467393556) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 7748515297854340235284) (lf 155659)) (node (lf 31338833174565) (lf 900799095949033488) (lf 945866978328461386) (lf 31338833174565)) (node (lf 63228026183699) (lf 1080977167783411764) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194347) (lf 1004418179181199434) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731907719) (lf 3514795) (lf 11006574628) (lf 9731907719)) (node (lf 32439284441139) (lf 8855337961075482624028) (lf 32439284441139) (lf 32439284441139)) (node (lf 12691900407449987481672) (lf 981902372551442516) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1135043461982863588) (lf 90169080578056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 8707908129171172032550) (lf 14161240211)) (node (lf 137451504287898) (lf 109956800512040) (lf 137451504287898) (lf 137451504287898)) (node (lf 12987084341976450662432) (lf 14965997580) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727732084845) (lf 1098953083654438920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230805) (lf 1008923977362178134) (lf 13154058308) (lf 121506572230805)) (node (lf 15638012101) (lf 9298086849239174463532) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 1004410480452206634) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 1044942872669356044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8560235087493820203028) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9150566924451595370512) (lf 8560280157574954451026) (lf 90068884532266470469812234)) (node (lf 48933972369429) (lf 1135030259721961524) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200706664) (lf 1062972121699680338) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140957195) (lf 3441009) (lf 7748542328248197529636) (lf 1140957195)) (node (lf 64324987412517) (lf 9298167905236374257692) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 9150666042126304673878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 9002758780282980319240) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 123151745089571) (lf 120958225186866) (lf 3691175955)) (node (lf 1613893) (lf 1008923970718318632) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 14966489108) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1098959680723648524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778263) (lf 9150287701274697891856) (lf 129756465823826) (lf 778263)) (node (lf 981897982089117834) (lf 9298276000423524368428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 882806688410271800) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440913) (lf 129749620555788) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 59926403964965) (lf 1134992876326158364) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 1080966172667183162) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 1062977062656868447) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 3506553) (lf 9003074047650059616292) (lf 9731956871)) (node (lf 101717107957911) (lf 95661001654312) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 1004411577682149384) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445145505848) (lf 8707691939896383438856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 981879287706239020) (lf 8117513246216660074546) (lf 12416376969)) (node (lf 98531217821735768159698950) (lf 819749693805723692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 747687704472633380) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 11140382732) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 8043555114444149587984) (lf 8117477227315245695044) (lf 417827)) (node (lf 1495254456089477132) (lf 9298086850338686091310) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 15906726059) (lf 14967079004) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 8117306064141126238228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 8560090981101837107236) (lf 13355835527)) (node (lf 11745452175) (lf 783712102706954268) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 9150593976835685220424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 990866690986311688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 10939293736) (lf 134151559610406) (lf 9731956873)) (node (lf 1515703) (lf 123151745187880) (lf 1515703) (lf 1515703)) (node (lf 138553297944732) (lf 122606686879756) (lf 138553297944732) (lf 138553297944732)) (node (lf 8255332443) (lf 7748524298456525225992) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550643867) (lf 123156241842228) (lf 134152767569976) (lf 12550643867)) (node (lf 40136939708425) (lf 7379535393577343860780) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1062972118612672548) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 1044936275599491084) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 819734300642934800) (lf 9003056050843736145988) (lf 1368103)) (node (lf 16174932113) (lf 1008906378532012084) (lf 16174932113) (lf 16174932113)) (node (lf 139104396091627) (lf 1044957722250641476) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244331) (lf 7748434233061047418900) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 8707745989688981749780) (lf 1106053)) (node (lf 57728185999399) (lf 7896134284241535614992) (lf 1044946171204403274) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 119852807913524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 3228003) (lf 134151425392676) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 9150512887853136592924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 1135024762163740756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138554908754148) (lf 738665111585325064) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46732801122323) (lf 1008895937198424092) (lf 101166478721066) (lf 46732801122323)) (node (lf 516151) (lf 1117002666804314152) (lf 516151) (lf 516151)) (node (lf 942181) (lf 129749620613132) (lf 942181) (lf 942181)) (node (lf 14020102025499227619436) (lf 8707908112678497615880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14765236378) (lf 1080987066810892384) (lf 111063962566726) (lf 14765236378)) (node (lf 1044945627757707400) (lf 1080958476085788716) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129453998121) (lf 1062972119015325738) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 1044943972181000204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1098959680724205588) (lf 2483101701)) (node (lf 129204361732267) (lf 9298239956233342550032) (lf 1062970465587003480) (lf 129204361732267)) (node (lf 64327135158341) (lf 900819986669961270) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194345) (lf 122610311200856) (lf 16175194345) (lf 16175194345))) (node (node (lf 1946296333) (lf 3539313) (lf 8707773020082839044132) (lf 1946296333)) (node (lf 64325255864341) (lf 94561490010152) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817045) (lf 122605479125012) (lf 53332555817045) (lf 53332555817045)) (node (lf 9150697582724241866934) (lf 8707628889501600137224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 136347495235619) (lf 9002893911361545863218) (lf 5838921751)) (node (lf 125357748953282) (lf 1080983764853276712) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990851) (lf 1004411578487455764) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 11006148620) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 819734300642836496) (lf 15838576728) (lf 1269903)) (node (lf 6241738821) (lf 1080959575597154350) (lf 6241738821) (lf 6241738821)) (node (lf 1080992019110461640) (lf 1062972119954849848) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391763) (lf 1062977062656868364) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 93469494558756) (lf 1006706695)) (node (lf 1351139264859291660) (lf 7379472334386467536924) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1761367) (lf 981894675970031688) (lf 1761367) (lf 1761367)) (node (lf 8255332435) (lf 1099008066416705644) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3375485) (lf 97867675353126) (lf 11745222791)) (node (lf 135801968320663) (lf 981880382318559272) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1004418174752014344) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 115457848393736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12349259924) (lf 1135001675037114412) (lf 1044932977064869938) (lf 12349259924)) (node (lf 127008023060679) (lf 94563637559340) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1004410480049553444) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 1098969576328445964) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 9297933711458680799248) (lf 945863679793578052) (lf 1466531)) (node (lf 13893198023) (lf 1080959575597416494) (lf 13893198023) (lf 13893198023)) (node (lf 16846250155) (lf 16376389748) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 91269397528596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 7305739405685070168100) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 9297942725255005323292) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348809) (lf 9298276015816687157320) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 6051198663690790535176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 89619861766160) (lf 8560172046994641551398) (lf 1812111379)) (node (lf 1531963) (lf 900819985864507432) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 122607894986764) (lf 778331) (lf 778331)) (node (lf 114248065300118170422165562) (lf 7748542312855034740744) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 9002902921859335503928) (lf 12550627467)) (node (lf 57730333745221) (lf 900814489111822380) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 14966636582) (lf 16577798375) (lf 16577798375)) (node (lf 2105597) (lf 13556596748) (lf 2105597) (lf 2105597))) (node (node (lf 30239724199943) (lf 963849490866274320) (lf 8560199086184591867974) (lf 30239724199943)) (node (lf 123159128375440) (lf 1080966172666970164) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104127590573) (lf 1099000917779185732) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506477) (lf 9002812830075578630164) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8560181044298291658772) (lf 1597573)) (node (lf 57727112224777) (lf 1080943082922999824) (lf 8707854105766852788298) (lf 57727112224777)) (node (lf 1089990970954113218) (lf 138546787287092) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 1062972121162809418) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 3178857) (lf 8117450188125295378468) (lf 5033517067)) (node (lf 1089973376620322978) (lf 1080949679992766492) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439131) (lf 1080987063388209236) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 9002749773083725561864) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645553156114) (lf 3489988643) (lf 127554758180906) (lf 10182981059645553156114)) (node (lf 565315) (lf 1117005965339246632) (lf 565315) (lf 565315)) (node (lf 942115) (lf 738671709124853780) (lf 942115) (lf 942115)) (node (lf 14020102025498824900700) (lf 801722100888010764) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270351) (lf 1135043456478969976) (lf 134153707094086) (lf 270351)) (node (lf 7181393995) (lf 8855401020266358947884) (lf 7181393995) (lf 7181393995)) (node (lf 108807751456828358694338600) (lf 1004413779524010034) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457287) (lf 990902974870536204) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 9003074038853966594068) (lf 4630618117)) (node (lf 129205167055019) (lf 85765396955164) (lf 1099008059235991640) (lf 129205167055019)) (node (lf 64327672078421) (lf 9298086854736732602422) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952557) (lf 134148203995224) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 3277173) (lf 990882084149723172) (lf 1171471)) (node (lf 1499191) (lf 927836086473162792) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1004384089891045384) (lf 6241869909) (lf 6241869909)) (node (lf 66528306077753) (lf 7748434226463977652232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1761431) (lf 783720904101576748) (lf 8117459203021131530290) (lf 1761431)) (node (lf 125357547602052) (lf 1117015860944044072) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 81370236518420) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 945846087204503564) (lf 1056879) (lf 1056879))) (node (node (lf 122056126677134) (lf 1008885487810969616) (lf 134155183489116) (lf 122056126677134)) (node (lf 6241738765) (lf 8264961095818015064110) (lf 6241738765) (lf 6241738765)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 6567779561946705330196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 6789203550022498926628) (lf 4764917767)) (node (lf 15906218149) (lf 8043555121041219354652) (lf 15906218149) (lf 15906218149)) (node (lf 103367511432038939215151126) (lf 1135017065582329928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846332147) (lf 765686706262343688) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 3539325) (lf 8117396146029278461990) (lf 1187857)) (node (lf 1107986675685179542) (lf 1135002771930857512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218715) (lf 1044909887320743944) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 129751499767816) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 95663149137955) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 8486466157489772093634) (lf 1080958476085526572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676901) (lf 1004413778584485924) (lf 15906676901) (lf 15906676901)) (node (lf 1958111) (lf 1098971775351734284) (lf 1958111) (lf 1958111))) (node (node (lf 88255274378863047984037892) (lf 7600842263873569800208) (lf 990899676335767620) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 9150593962542034059310) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930667) (lf 1004413780731969604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 9002758786880050085908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293829) (lf 3391835) (lf 8117396144929766834212) (lf 22541129293829)) (node (lf 1433745) (lf 963856087936040988) (lf 1433745) (lf 1433745)) (node (lf 66526963769429) (lf 1117005965339295822) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 7748299118475156291592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82814444134824463330082835) (lf 89619862028304) (lf 7748542329347709157414) (lf 82814444134824463330082835)) (node (lf 11585104751532957909018) (lf 1135007169977434152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827035) (lf 122608700391436) (lf 1827035) (lf 1827035)) (node (lf 16980598971) (lf 8707773004689676255240) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1008908582051905594) (lf 1044936275599753272) (lf 1286173)) (node (lf 12101532535098123534404) (lf 9150485875051465343020) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911015) (lf 91265841168422) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 15570108428) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811084653856798556166) (lf 1116971880478572560) (lf 9002956972751445442630) (lf 88859811084653856798556166)) (node (lf 131956429357200) (lf 1008916274136809524) (lf 131956429357200) (lf 131956429357200)) (node (lf 1135039063399415980) (lf 108858027212870) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457327) (lf 111060607123476) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 129752305074196) (lf 548869)) (node (lf 1035923583015338118) (lf 9150404794865009737744) (lf 8707908146763358076998) (lf 1035923583015338118)) (node (lf 50033483997203) (lf 963883575726948404) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584211023) (lf 1098987168514957382) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740205152082650513412) (lf 3440993) (lf 108862657576996) (lf 9740205152082650513412)) (node (lf 1974417) (lf 819740899725983772) (lf 1974417) (lf 1974417)) (node (lf 12691900407449987498068) (lf 9150666037728258162766) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187076642734132) (lf 6272631650169745866760) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013723795) (lf 89620666974236) (lf 1098969576328855590) (lf 12013723795)) (node (lf 138001260044443) (lf 1116994970222805032) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600517664) (lf 115455096930316) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846119099) (lf 990866690986934280) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875817996) (lf 1080977171206242382) (lf 108864805060676) (lf 10478164982626875817996)) (node (lf 15638012103) (lf 8265069181109560524844) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 1099000915765919782) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 945863679390810124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3195205) (lf 9002920916466635718676) (lf 1335435)) (node (lf 25841543503883) (lf 9150548910053085855760) (lf 990907372917162066) (lf 25841543503883)) (node (lf 51133264076883) (lf 1117012562409111604) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657386792662171752) (lf 1004423677276291154) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624500363) (lf 3285391) (lf 891802892078989348) (lf 13624500363)) (node (lf 31339638579221) (lf 9150548916650155622428) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855771) (lf 1135043453861691476) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130775) (lf 8117315064743311228936) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 102265520603176) (lf 107764085456946) (lf 10537312389)) (node (lf 1630403) (lf 131948912214056) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 801722101760671764) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 81369766199308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 516123) (lf 7379400270195359711248) (lf 134153975529546) (lf 516123)) (node (lf 120410416439435) (lf 9298167914032467279916) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915977) (lf 1099000916571226162) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 1098993765584617484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 7453232293481722200100) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 1008892084880736284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 9150666024534118629430) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974505) (lf 1062972122370768988) (lf 1974505) (lf 1974505))) (node (node (lf 3154239495) (lf 3424633) (lf 9003001990056021557284) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 1080958476085461032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 882780300131205128) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 101164197019656) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 900827139401121836) (lf 8560199075189475590194) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 783720896652492844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 1098968476816801804) (lf 909407) (lf 909407))) (node (node (lf 303139) (lf 7379472327789397770256) (lf 8707755023276515573828) (lf 303139)) (node (lf 7315628045) (lf 8265042160611307880494) (lf 7315628045) (lf 7315628045)) (node (lf 16040960235) (lf 14966997074) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 7453223277486374420500) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 7748434241857140441124) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 783712100559470620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 8855419050058031251528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315731) (lf 909801896485683208) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 3473791) (lf 120957419880486) (lf 1224996691971784716)) (node (lf 66524279136297) (lf 5637570600) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155868) (lf 81370235961356) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056315) (lf 8707745983091911983112) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 100066497314868) (lf 120958627840056) (lf 6107389979)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 990882084351082532) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 990889780730806284) (lf 8658067553) (lf 8658067553))) (node (node (lf 1026915284114751620) (lf 8855220860888101011472) (lf 8707854102468317904964) (lf 1026915284114751620)) (node (lf 13893181585) (lf 900819985864507444) (lf 13893181585) (lf 13893181585)) (node (lf 68727060930605) (lf 990899676537126980) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375401) (lf 7231925398996240449556) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 882786896731209748) (lf 286739)) (node (lf 22542605918217) (lf 8265042144118633463824) (lf 8560235117180634153034) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 1117005965339246644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 111057050468426) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490004103) (lf 3539297) (lf 120957285662756) (lf 13490004103)) (node (lf 30240126951443) (lf 9150485866255372320796) (lf 30240126951443) (lf 30240126951443)) (node (lf 1794139) (lf 1008923970718318676) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863588) (lf 7231862342004387381256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 9003056034351061729318) (lf 14161436819)) (node (lf 137451504222362) (lf 981894675969933352) (lf 137451504222362) (lf 137451504222362)) (node (lf 17248821469) (lf 120952655151116) (lf 17248821469) (lf 17248821469)) (node (lf 68727732084829) (lf 8560280116893024223240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537353364) (lf 1117010368419266646) (lf 127556503011396) (lf 10537353364)) (node (lf 13490495625) (lf 963864884029325356) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738633) (lf 891806191083634730) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293443) (lf 1062957271447273484) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3162439) (lf 990873288056700948) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 9150593946049359642640) (lf 9003002015344788996178) (lf 90068884532267569981440010)) (node (lf 51132995625029) (lf 1117024657037197364) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 1098993765584724050) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946263563) (lf 3457393) (lf 909817290588504100) (lf 1946263563)) (node (lf 64324987412501) (lf 9150666010240467468316) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 9298276023513268551766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 93467615510536) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 123156241842216) (lf 127555295051826) (lf 5838659603)) (node (lf 5704851525) (lf 1080981565829988392) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975724) (lf 747687700647411724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778255) (lf 774698303698042896) (lf 134154512400466) (lf 778255)) (node (lf 1053955576127045770) (lf 900815587817979950) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803273) (lf 1004410481391730744) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457297) (lf 134148203937804) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 8707610890496253411364) (lf 13221798021)) (node (lf 59926403964941) (lf 6420241642551826022428) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 927851480038883400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679251) (lf 1062977070374420584) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 3187075) (lf 6567806593440074252326) (lf 11745239183)) (node (lf 135802102669491) (lf 900815587817930792) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 909801897895477256) (lf 8389402717) (lf 8389402717)) (node (lf 113643749955257345633878072) (lf 107761266884616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416360585) (lf 1008900885470511148) (lf 8560235103986494619698) (lf 12416360585)) (node (lf 118211393167559) (lf 837764092583641132) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778560549) (lf 1004400584444756004) (lf 6778560549) (lf 6778560549)) (node (lf 2105583) (lf 882796790993436684) (lf 2105583) (lf 2105583))) (node (node (lf 1351843) (lf 8264916043329066860560) (lf 8560199085085080240196) (lf 1351843)) (node (lf 1695823) (lf 963865983540953134) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 15570108511) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 8560027921910960783380) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 8707664933691781955620) (lf 11208417415)) (node (lf 16040452267) (lf 8264925057125391384604) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 9298167929425630068808) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1044909887320064008) (lf 2007157) (lf 2007157))) (node (node (lf 1187983) (lf 734172510832263184) (lf 7305793449980110340134) (lf 1187983)) (node (lf 16711622839) (lf 131948911951912) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295900) (lf 93464864047116) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255332411) (lf 891787498916200456) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 131952334995508) (lf 7748515317645549535288) (lf 14698127515)) (node (lf 57730333745223) (lf 837764094328520748) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1098968476817285156) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 1062950674377408524) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 837748699420852240) (lf 9003074065242245660740) (lf 30239724216359)) (node (lf 16175079625) (lf 1080963973643681844) (lf 16175079625) (lf 16175079625)) (node (lf 139104127639725) (lf 1062957271447494724) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 801722103438393364) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 9002893894868871446548) (lf 1138821)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 1062960569982320714) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 123151745450036) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 3260771) (lf 7453367401470543560740) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 963856087936303132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 1008926169741606996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138555110105316) (lf 8117306057544056471560) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46732801187861) (lf 1008892084880957468) (lf 8707691958588081111082) (lf 46732801187861)) (node (lf 516143) (lf 1135017065582231592) (lf 516143) (lf 516143)) (node (lf 876647) (lf 129757338238988) (lf 876647) (lf 876647)) (node (lf 14020102025499227619420) (lf 9003056017858387312648) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14765236372) (lf 1117015863829921888) (lf 13288276038) (lf 14765236372)) (node (lf 1663051) (lf 1116987273641623596) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1098971775352168490) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 1098987168514752524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8560280123490093989908) (lf 4630585349)) (node (lf 102815948431499) (lf 9298275985030361579536) (lf 1098999263142838360) (lf 102815948431499)) (node (lf 46734814781461) (lf 8855337975369133785142) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974511) (lf 127550328922200) (lf 1974511) (lf 1974511))) (node (node (lf 3020038157) (lf 3539315) (lf 9002920925262728740900) (lf 3020038157)) (node (lf 64324987297813) (lf 819749693805658152) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321755) (lf 122609640030271) (lf 6510321755) (lf 6510321755)) (node (lf 2039929) (lf 97865662087176) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 136350381572136) (lf 7453376416366379712562) (lf 1237139)) (node (lf 109964384813188) (lf 1117012562409111592) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990819) (lf 909808494965243924) (lf 1990819) (lf 1990819)) (node (lf 1153060609204256988) (lf 882795691481792524) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826971) (lf 900799095143464976) (lf 16375513176) (lf 1826971)) (node (lf 7315480645) (lf 1116988373152989230) (lf 7315480645) (lf 7315480645)) (node (lf 1117020816129425608) (lf 1098979471933562936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178773) (lf 1099005860212703244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 7231889378995314442276) (lf 2617319431)) (node (lf 1351139264859242508) (lf 7600833263271384809500) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48934106587207) (lf 1008916274136907848) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 666607512983797768) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 3391869) (lf 8560090982201348735014) (lf 13892706439)) (node (lf 828762948696850582) (lf 1008901980485435432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 74773166751752) (lf 6241820701) (lf 6241820701)) (node (lf 141303956283625) (lf 9127526408) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12349259912) (lf 95668450787374) (lf 1098976173398622258) (lf 12349259912)) (node (lf 118210990497927) (lf 963864884029063212) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 891802892548751396) (lf 15638241445) (lf 15638241445)) (node (lf 2056415) (lf 828755793682972684) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 783705503489703952) (lf 8117513256112264724548) (lf 1351717)) (node (lf 16040714443) (lf 1116988373153251374) (lf 16040714443) (lf 16040714443)) (node (lf 15772246187) (lf 891820484734795844) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 7231871355800711905300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3277145) (lf 7453313358275015016484) (lf 1122313)) (node (lf 1071952929991475342) (lf 819740897712701468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526963769431) (lf 963883575726997582) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306044981) (lf 6567707497755597504520) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 9002893904764476096550) (lf 3422724115)) (node (lf 32439015923739) (lf 100061195714600) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 778252) (lf 778327) (lf 778327)) (node (lf 16980599027) (lf 909801897425715208) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1080963977066709046) (lf 8560199078488010473528) (lf 14698111115)) (node (lf 48933166948361) (lf 7896107278036934131756) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 14093533196) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540203047) (lf 981863889644191760) (lf 9002920943954426413126) (lf 56628540203047)) (node (lf 131955221397648) (lf 1116994970222805044) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135039063399416036) (lf 909835982755938374) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522861) (lf 101165002326036) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 9002902902068126203924) (lf 1138823)) (node (lf 57728185999369) (lf 1116971880478834704) (lf 9003002010946742485066) (lf 57728185999369)) (node (lf 981902380672499858) (lf 1008923970718318644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 1098989367538212938) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3211625) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 1089971177395601554) (lf 1116978477548601372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139083) (lf 1117015860944044116) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986896951) (lf 6789149491433807593480) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645083369476) (lf 10939170856) (lf 129753781469226) (lf 10182981059645083369476)) (node (lf 581699) (lf 1135020364117164072) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 9932275724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 516129) (lf 702640709391581200) (lf 115462277578826) (lf 516129)) (node (lf 6107521035) (lf 9150548925446248644652) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205487591464) (lf 1004418177570586674) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178761) (lf 1044946171204288524) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 819740897712603164) (lf 9003056064037875679324) (lf 6862972516324592599178)) (node (lf 51133264076821) (lf 1008906378532257846) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952557) (lf 134155384815704) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973579) (lf 3309941) (lf 1044925280483475492) (lf 1140973579)) (node (lf 31339772796967) (lf 94563637493800) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 738665112055087112) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528305946681) (lf 801715506368626696) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 94568939159596) (lf 8560181060790966075442) (lf 12282159251)) (node (lf 1630279) (lf 1135030259721961512) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 122605479329812) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 90165859352588) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 1080943082922639376) (lf 129757942218856) (lf 2214830097)) (node (lf 7315480589) (lf 8855256906177794457646) (lf 7315480589) (lf 7315480589)) (node (lf 7315742795) (lf 13288333382) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 6789140490831622602772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 97867541135396) (lf 4765048839)) (node (lf 129753983303844) (lf 8264916049926136627228) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511432038939215052822) (lf 8043744296414825070664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 828737101985054728) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 3359103) (lf 8560118003799113007142) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 100059182432296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 1062924286098661384) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 134149546344456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 95663149309998) (lf 107764488110136) (lf 6107144219)) (node (lf 7896134315035445444742) (lf 1116987273641361452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 945846088077295652) (lf 16443547845) (lf 16443547845)) (node (lf 1153058960071049438) (lf 11945787404) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 88255274414891845003001860) (lf 783705505637187600) (lf 1044942872669519940) (lf 88255274414891845003001860)) (node (lf 16040714383) (lf 9298167915131978907694) (lf 16040714383) (lf 16040714383)) (node (lf 7584194667) (lf 945863680263340100) (lf 7584194667) (lf 7584194667)) (node (lf 3162407) (lf 6567806583544469602324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338245) (lf 3490139) (lf 8560118002699601379364) (lf 40133315338245)) (node (lf 1974447) (lf 1008892084880834588) (lf 1974447) (lf 1974447)) (node (lf 66526426865737) (lf 8043744299713359953998) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389332) (lf 666607517547266056) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 981874338628845584) (lf 8560199068592405823526) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 900822184887795752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827031) (lf 108858027065356) (lf 1827031) (lf 1827031)) (node (lf 16846315739) (lf 9002920909869565952008) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 8560280143281303289912) (lf 51129237020685)) (node (lf 12101460469257547055112) (lf 9298059827641410191404) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 122606687289382) (lf 16577781959) (lf 16577781959)) (node (lf 2105585) (lf 15838576652) (lf 2105585) (lf 2105585))) (node (node (lf 88859811120682653817520134) (lf 1134986279256490000) (lf 990900775847395398) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1080973869248479284) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 990900776048754758) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506479) (lf 115458653700116) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 134150351650836) (lf 90119)) (node (lf 1035927981061849222) (lf 837748701165731856) (lf 9003056051943247773766) (lf 1035927981061849222)) (node (lf 63227623530515) (lf 981897974504865844) (lf 63227623530515) (lf 63227623530515)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205152083120300038) (lf 3473761) (lf 111061680865316) (lf 9740205152083120300038)) (node (lf 131953073684624) (lf 9150404801462079504412) (lf 131953073684624) (lf 131953073684624)) (node (lf 12691900403601495457864) (lf 9298239990318203011150) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028083) (lf 6567779555349635563528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 85766403588124) (lf 8560280133385698639910) (lf 14161207443)) (node (lf 102816283967642) (lf 1135009369000722472) (lf 102816283967642) (lf 102816283967642)) (node (lf 106390194929471084095537184) (lf 122609640030220) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9298289549712696230074) (lf 1044909887320686600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164980977407000588) (lf 117660831105108) (lf 111063828348996) (lf 10478164980977407000588)) (node (lf 13490512009) (lf 8855364991469339918380) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755017) (lf 14966669354) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 107758045659148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3260741) (lf 945837291514511380) (lf 1335443)) (node (lf 58827026571307) (lf 8265123208911926280208) (lf 1044950569250914386) (lf 58827026571307)) (node (lf 48933972369477) (lf 1080987063388209204) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723052) (lf 1044950569250971730) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 909820593553129611) (lf 3375473) (lf 8560181053094384680996) (lf 909820593553129611)) (node (lf 64325255864371) (lf 8265123215508996046876) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407790235) (lf 8265123247394833252438) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130743) (lf 8560036922513145774088) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 109962102112296) (lf 111062620389426) (lf 85771907383428)) (node (lf 1663171) (lf 136347495596072) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 801722103908155412) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 1044916484389896204) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 702640712344371216) (lf 14093582418) (lf 778267)) (node (lf 129206509461643) (lf 9150666019036560490540) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803301) (lf 12348809272) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 120952453791756) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 747687704002871332) (lf 13221568645)) (node (lf 1417261) (lf 1080949679992406044) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 9298276005921082507318) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105585) (lf 1098999263142862940) (lf 2105585) (lf 2105585))) (node (node (lf 5301985295) (lf 3449251) (lf 8707908128071660404772) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1116987273641295912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1004410478170505224) (lf 6510321749) (lf 6510321749)) (node (lf 113643749955258445950812216) (lf 828737104132898824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659209) (lf 927836092177694764) (lf 9002920932959310135346) (lf 10134659209)) (node (lf 98531217785703672605851654) (lf 783720898799976492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1062972117538930708) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 765703198936973324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 319523) (lf 774698306382430224) (lf 9002902928456405270596) (lf 319523)) (node (lf 1495245658788495372) (lf 927837186387722286) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16846266603) (lf 778328) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 7748371182666264117268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 801730899531415588) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 6715398554930970476572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 9150566955237920948296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315699) (lf 945830694041518088) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 3506559) (lf 127554489745446) (lf 1224996691971784712)) (node (lf 66524279119913) (lf 117653515960360) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232520860) (lf 122605478772748) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 9002893888271801679880) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 102265520603188) (lf 127555697705016) (lf 10537361555)) (node (lf 48933166964805) (lf 8855256905078282829868) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1044925280483532836) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 12348489740) (lf 8658034801) (lf 8658034801))) (node (node (lf 125355399856260) (lf 9150368766067990708240) (lf 9003002007648207601732) (lf 125355399856260)) (node (lf 16175079631) (lf 100061195714612) (lf 16175079631) (lf 16175079631)) (node (lf 7584194605) (lf 1004423676336767044) (lf 7584194605) (lf 7584194605)) (node (lf 3457321) (lf 7305712375291212873748) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 8117450179329202356244) (lf 548883)) (node (lf 57727112241189) (lf 8855337954478412857360) (lf 9002956974950468698186) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 1135020364117164084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 122609103208522) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004101) (lf 3162467) (lf 127554355527716) (lf 13490004101)) (node (lf 63225610018867) (lf 7896134290838605381660) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398278219) (lf 1080981565829988436) (lf 51133398278219) (lf 51133398278219)) (node (lf 138555110105330) (lf 7305649318299359805448) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 97867943788586) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 1008916274136809512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589668572) (lf 127550328922124) (lf 140752589668572) (lf 140752589668572)) (node (lf 68727329366109) (lf 8707854069482969071624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120956816408724) (lf 1135024766928781398) (lf 129755526299716) (lf 120956816408724)) (node (lf 128106595131529) (lf 981879282807242796) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 93464864423978) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 1098986069003108364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3211591) (lf 1044916484390453268) (lf 872488965)) (node (lf 102816082665643) (lf 9298167898639304491024) (lf 9003056058540317540434) (lf 102816082665643)) (node (lf 64327672045651) (lf 1135039055815114804) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194349) (lf 1099000918718709842) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944059559941) (lf 3482023) (lf 8117477209723059650596) (lf 15944059559941)) (node (lf 31339638464533) (lf 9298275991627431346204) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 9298240000213807661152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 7453250292487068925960) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175943) (lf 123151745310760) (lf 129754318340146) (lf 3691175943)) (node (lf 97926681115941660810297348) (lf 1117010363385823272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 801730896981164044) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614215221262) (lf 783705503087001616) (lf 14764703832) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 95663149187118) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063176) (lf 1004413779926663224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490065) (lf 1062970465587003404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882795696851320965) (lf 3391821) (lf 9002758795676143108132) (lf 882795696851320965)) (node (lf 59926403915789) (lf 774704901304713244) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 7896134315027861192776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1099005860212703327) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3219847) (lf 93469628776486) (lf 11745222795)) (node (lf 101717107859607) (lf 927837185984806952) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1004413776705437704) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 108860778528776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165137297544) (lf 1080958479508570156) (lf 9002956961756329164850) (lf 101165137297544)) (node (lf 127007486189767) (lf 900814488306352172) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906709733) (lf 11006631972) (lf 15906709733) (lf 15906709733)) (node (lf 2105567) (lf 1044926379994693644) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 8855211853688846254096) (lf 8707773037675025088580) (lf 1368227)) (node (lf 12322920488879339945998) (lf 981880382318870574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943787) (lf 15838576735) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 8707601874500905631764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 9002812838871671652388) (lf 13355901063)) (node (lf 11745419407) (lf 8855220867485170778140) (lf 11745419407) (lf 11745419407)) (node (lf 48934106603593) (lf 9150666034429723279432) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306159669) (lf 1062924286097981448) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187977) (lf 89619861667856) (lf 7748515307749944885286) (lf 1187977)) (node (lf 16711622839) (lf 136347495333928) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 122607492284428) (lf 1826911) (lf 1826911)) (node (lf 8255266907) (lf 8707754990291166740488) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 8560172056890246201400) (lf 12550627475)) (node (lf 48933166964745) (lf 8264979109117012951084) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1099000915631702052) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 13153894412) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239321546759) (lf 900799095143563280) (lf 909835982286176326) (lf 30239321546759)) (node (lf 15101141137) (lf 1116992771199516724) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091621) (lf 1062972120760156228) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326251) (lf 8117369114535909539860) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7748524305053594992660) (lf 1204357)) (node (lf 31338833158153) (lf 963849490866536464) (lf 1098989367538155594) (lf 31338833158153)) (node (lf 120410953375891) (lf 131948912214068) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 1044957722653294666) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 3309923) (lf 7748515306650433257508) (lf 5033271307)) (node (lf 133603213598867) (lf 981870486714220572) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 1080983764853276756) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 94568939094056) (lf 11409227818) (lf 10182836931262867980292)) (node (lf 2105529) (lf 113255335444520) (lf 2105529) (lf 2105529)) (node (lf 942183) (lf 134148203995148) (lf 942183) (lf 942183)) (node (lf 14020102025499227553884) (lf 738671705165299724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270363) (lf 1117024659922944112) (lf 127556637229126) (lf 270363)) (node (lf 6107553867) (lf 1135001672419541036) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820872) (lf 14966734898) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3383707) (lf 945866977925742604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 9003001981259928535060) (lf 1409392645)) (node (lf 129205167038635) (lf 774704900767809564) (lf 1062977062656868440) (lf 129205167038635)) (node (lf 64327135158293) (lf 9150485880549023481910) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 129749620613208) (lf 16175177961) (lf 16175177961))) (node (node (lf 3020136461) (lf 3178869) (lf 945846087607533604) (lf 3020136461)) (node (lf 11363716797751741530148) (lf 837764092583575592) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057755) (lf 74773166129160) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295513) (lf 7305712368694143107080) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237127) (lf 136347495456808) (lf 7748524321546269409330) (lf 1237127)) (node (lf 1026930679425286276) (lf 1135026961187029032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056891) (lf 891802890870751244) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 79170474672144) (lf 127558113624156) (lf 1237135)) (node (lf 5033730061) (lf 1135002771930906670) (lf 5033730061) (lf 5033730061)) (node (lf 1117024664621465800) (lf 1099000916973879352) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195157) (lf 1099008059235991564) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 8560054952304818077732) (lf 4764803079)) (node (lf 11611234469) (lf 774704903452196892) (lf 11611234469) (lf 11611234469)) (node (lf 65426915254343) (lf 1080973869248577608) (lf 65426915254343) (lf 65426915254343)) (node (lf 111830139851395719213236274) (lf 738665108095467528) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892968591) (lf 3416479) (lf 101166210285606) (lf 13892968591)) (node (lf 1107986675685277862) (lf 1080959575597105192) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556701) (lf 122604674023432) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283577) (lf 120955406614536) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12349243528) (lf 819750800632234030) (lf 8560280139982768406578) (lf 12349243528)) (node (lf 127008023109831) (lf 981879282806980652) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 1004411579561197604) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 11408850956) (lf 2023663) (lf 2023663))) (node (node (lf 29140078370853) (lf 6715398548333900709904) (lf 8560235113882099269700) (lf 29140078370853)) (node (lf 13893197967) (lf 1135002771931168814) (lf 13893197967) (lf 13893197967)) (node (lf 9224444023324234301610) (lf 1004411581708681284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 7748380189865518874644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3293529) (lf 7748461263454904713252) (lf 22541129293831)) (node (lf 1433773) (lf 900805692213329948) (lf 1433773) (lf 1433773)) (node (lf 66526426882121) (lf 1008919572671791182) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 81372987424776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 8560181054193896308774) (lf 5570207763)) (node (lf 67623924949035) (lf 1008906378532012072) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1826828) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 8117477194329896861704) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1116992774085738550) (lf 9002920936257845018680) (lf 14698373275)) (node (lf 57729259970569) (lf 8265042159511796252716) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 720908) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628003266567) (lf 1008885487811067920) (lf 945864779305205830) (lf 56628003266567)) (node (lf 131956429406352) (lf 109956800512052) (lf 131956429406352) (lf 131956429406352)) (node (lf 9298240007368016167084) (lf 1004413780866187334) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359023) (lf 107762072190996) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 909808494495481876) (lf 1204359)) (node (lf 10920940896786378440712) (lf 1134986279256752144) (lf 8707908148962381332554) (lf 10920940896786378440712)) (node (lf 1089988771729391762) (lf 1080981565829988404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 1099000918181838922) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3260777) (lf 8707745998485074772004) (lf 13624270987)) (node (lf 1089973376418857106) (lf 1134992876326518812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733373595) (lf 1135030259721961556) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 4496719912) (lf 134151828045866) (lf 83418980840616371454885892)) (node (lf 614467) (lf 117653516222504) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 882786895388639244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 6346382602065745772560) (lf 13556711498) (lf 778273)) (node (lf 58829174300683) (lf 8855419034664868462636) (lf 58829174300683) (lf 58829174300683)) (node (lf 108807751488355205353373736) (lf 122607492595762) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211529) (lf 1062960569982205964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 6567788577942053109796) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 837755296490520604) (lf 9003074085033454960744) (lf 8633913991695816810658)) (node (lf 64327403610181) (lf 1080963973643927606) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974509) (lf 1044956066809110620) (lf 1974509) (lf 1974509))) (node (node (lf 1140973575) (lf 3252619) (lf 1062939679261392932) (lf 1140973575)) (node (lf 30239992635415) (lf 963864884028997672) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 1004393985495842824) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621024345) (lf 8117369107938839773192) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 9002902918560800620594) (lf 14429642899)) (node (lf 47834058006599) (lf 1117024657037197352) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 990882084149297164) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 1116971880478474256) (lf 134155988795496) (lf 6509830173)) (node (lf 7315628101) (lf 9297978763947629002798) (lf 7315628101) (lf 7315628101)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 90169885884436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79187223900077411688054791) (lf 3227987) (lf 7231925407792333471780) (lf 79187223900077411688054791)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 9126903816) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 3383707) (lf 8707691956389057855526) (lf 18143082815497)) (node (lf 1515577) (lf 102258474123304) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1062972116733624328) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 7453367386077380771848) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3959644179) (lf 1080959579020197934) (lf 108863999754296) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 1135001672419278892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1004418176631062564) (lf 16443547813) (lf 16443547813)) (node (lf 2105473) (lf 882803388063301644) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 7895990169053459496976) (lf 1062957271447437380) (lf 88255274414894044026257412)) (node (lf 8781650092016033906830) (lf 9150666020136072118318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792478765) (lf 1004418178778546244) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227943) (lf 93468420816916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 8707691955289546227748) (lf 40134926016521)) (node (lf 16174669969) (lf 1080949679992504348) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769417) (lf 8265105228598277226574) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676557187077582258228) (lf 8559955857719852957704) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10403094675) (lf 1008895936393117712) (lf 9002920926362240368678) (lf 10403094675)) (node (lf 102816351084699) (lf 102260219002920) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 122608834625548) (lf 1827023) (lf 1827023)) (node (lf 16846315707) (lf 8560235080896750436360) (lf 16846315707) (lf 16846315707))) (node (node (lf 10477894764999764770828) (lf 1116994973108994106) (lf 9003002001051137835064) (lf 10477894764999764770828)) (node (lf 12101532535098123517960) (lf 927836086876094508) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 1044926379995160614) (lf 16577781927) (lf 16577781927)) (node (lf 2105569) (lf 16375513100) (lf 2105569) (lf 2105569))) (node (node (lf 100617059360903) (lf 819734302656217104) (lf 1044943972181147718) (lf 100617059360903)) (node (lf 50033618231379) (lf 1117002666804314164) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135039063399366828) (lf 1044943972181205062) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3162419) (lf 9932832788) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p32639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d46f95351a00e46b421a9190883f043420f52bf8ede4afc99e8536a69f0e4c1e98362a69b3dd478e84351edd4d2e27c87710a1d4d260d8814ea68f108420d813f08d14d162df80950a3a08a444c87ef903e1fba9a1c10308414d060328206a67f13ec27e841aa67b15fc2bd875c8527072c149533b8652040c20f53398df60c2a95fc76f257d4cde3b98318a66b0ca420f53338ad6015c2cd8085266322843d0c87f0f4149463ac9250a65f04e416d532d839e15dc101528f81820c4c303876b259618a43fbd28f0fed4cae0608266a6531bec186532782d6064a992c5d5014a090a991c4e107f54c863b086730e2907a60e6855f03d147fe29f859a9f5f11542434f9b839202541154f8d87260f641b14f899f1247741b891c29f130ddc1b591fe9f073e0c7c68f89076a3eba7c6cf831f360ecc7c6531f86ee14fc1974f9b87723e0e7cf8f9b077e3e0a98ec13b08cd47961dd83b723c94c6e0d88150a633196c32f8308905321fc41453178362055298ac561009a079a989c55f0d194c4607b803d056a10dc94c930fa52a04723ddc87f0f754c3632186330eb94c2e41587bd903e1ef2984c04d24d54c1e294852b0e0d1e5e2c08796912704540c147eb8a9e15dc96a47df88f6141a3e5c77f06311eb63b987308d3b07043b584f10c0e0c5406082f31102221c46f88af0f961fdc46e87ad115a4c1413380e501ce189c31482210ada015404a802f0b7e14ec11587ed0fd621fc45f878d11261f7c008851d03fa04ac34e81af0e8e0564372830ca60b181c18a80c104c94c0e38b93018c4e235446b88a8a5ff181c2f28626a5fb13c43b58508a5f7151c2df81c9012a4a9411487e90fa54be619284ff09fa0d8a97bc6d30db61d7297ac44302394bce04d82288fff23343ff52f18bce178c5d252ef839a01240f352eda5da152c2a391eca5db427c2a190a0a5d714dc34385f4a5d3043421142c586260b12973c79f10494b961648796a5c705b40b483aaa5c3237c3fb52df89e214240c092dd91061f0646b87c0a5b704ec0aa52c78d364b1a96cc62925af4a3c42952d58dee1bd429b4205839e08123cbc1cf0f2d4b4e2a886d90b614b460d180e496931be426f87309393272413d8281169127264ef827713914b3e0ae8494a59b181c31452cb8c0e07b413352c98a9e17242fc488991162222963c31303da181c13381a9058d4b1609c82eb02a94b0e378816505f54b0638192bf8c161d7295ec4fb0e0a1d7219bc04b066d4aee334810d05394ae632c85370d461a4295bc54103b94ad62b7805d06914ace04192b18faa1e7e467879ea55f015c04252ad82f61234371c70909d51b7e371874b0dbd4aae10d9246a5531e0c41152a78e1e112434152a5838a00e412781dea547187414352a181de0fd294fc0ef01254a7600e80150125076e01d81c9049215340ed529b828e06ea08fc43701ee047a94cc54b056a077a94bc6b1028a119a94ac7d70f7322943dc46cf8d9e1b543ae52938d96201c46f88c0a50f1be4255527f8aaa078a92cc32724b149960a481baa4b3175405283ac905b1c0c18440fd81fe03f40dd4005818601ec03e882d00091e3e23086b283cb1ffc46688b6800b00d4019802f005a07949328f351e860c8c2ac833724ea0e047a28f3d1e6e14f435c856b0f1e00120f2c02d0676073401a802f005a3e3493f855b03c91cd627f861907bd0cd619183348e671ccc3a487348fc7074c92c47938f261f8a939c7e1106b21fc41a482d80fa01ec0618035006600bc016882d1e6a0c8c94392731e894a1e932853b006600bc01a92871e694a463a3862911ba4a3e46f88a690832334420482d805a0cec94747838f0620b2947c035005e3dba19dc3230ac20cea428c7c5115e21423f4c8cd0fd14a360118126a517156419d478f906a166c3c788a0a50f00b49458783250e4a32945c033005e00d479a8323005a20b4002928aa51b226c191859b0ad64a2e19a83811e6d218609d81ba8f171e2c4304005800a000444ec56b068d1e1e3c3889ca513166c28b867c90031e2c400482f8f0e20ba943c6b91e794a162aa926aa5070c8c19c5281870a16ca93bc3230675499601a8033005e00b49328f3524ee3d0293fc25b1f1949f60e681e6a4f71d8c31452798aa649de191838b066d49d619192738aba0cea938c6450b6507860e681e0a4df040409348498f1e2122936c7670d8d49969328f350aa63d023eec8cd0fb949ae0e681e8a4d315b42cd52678206049a932c5550ac23e2a931c0e924c3221c92fc8af0f5917fe09f8143005517ee2ff85210bf504f60a0813d0055497609b81350055496e37c816d09551e5e03882068f2b181c3b584f3018207042848881110e1e5c3ca88790f5a22b424a80e5077a189a34ac10105391a3e34a85230d1d285e50e8a1908ea285a92cc1010cbe0a7292bc1b10325495609c8154a4a705a40b683aea30f0f0c8c35251831606ea927c1b3032549369268f7d078246e2926c3c3077e3de2776c36906ee0dcc7765247838a076a922d2472489492e7ae8f3305563dfa923d24721260a8c89852498e9208d41865247854e0ac482e5245a0e2448c155916aa48701a403681baa053109c21c90289cab490472a802f00663c5a72ad2411ce600e472a5241806200dc01e8e56a46749047d583c1246549061e183bf1f4d) (ReplayFast.packedGroup 6 0x1fc074537d87c24df407253c989aa30629e3c04526bd4f169db850aa787068c17e53c1a68e024a9dfc15d0dce0ffc24953bd816603a29ddc6050c514ee628493b7911222c29dac8530f4d4ece3048266a763039c9d7c7b10c514eb692f87c4a7571e2c41353a9836e05529d3c717274b22d44415395a73e4e1e93080e6a6fb030c606536d80924d7e2aa927ca69f05b46125263838202d49318508a68f018403181baa68b1e343cd47f58fea236a999c54f0b614b469688184a65711b460c531fa4c64e7a988c1af112922ce07286270f631ec445952ff8a924e1a97dc54f26c54bd61a68468a5e71b9c44552eb808a078296fc76509a2141a967c10d0cd20a7a963c151257f004c00f8126a56f073c95f52a7864e4d3a94cc1c926894a261949346a3cb155c97551018a7a4a223cac4b50f2923a60e7939491cf073c88048e586e24cca471c1bf25bd238617292c691bf073c9be48dd80624bd23efc7690fbd235e3b192fe91ab150c95348d189e64db2467c3bd23c9233601a931e918f073c9af48bf862a4caa3f5c1cf0fd522ee0e29310915f093c97d489d8b864bca445c4f3259d21fe18e889c90fb00f494c4821838a4ada132c31504c908ae0e4822a845b07241164229839208a21d0c31f07411426278850886870c741a14349863a0d22163c313058d07f60e381fc83f3071c0fc41fb838e07ea133c31504cd0b0e18982c285f30c4417c41dd838a07720efc1c503bd0a560e5829488230c842084345863a0d121a3c31d068d0d2e18e834a881b0c84206441586421052207c321081d12562798494879f13dc1e7481d90422072408c82110211fd641087f48f6320843d841af911606ba435c88b10d51f1e44587c690b3222c42c481f911621f23d7c88b0f5d004640f80108fb7207c3ed47a3903e1e8a3c6c87f0f1921de43f88768f4b21fc3d2486390fe218a3c8c8af0f2122b645788ac90af22bc42b483f915e20fa3fdc8af0ff51f9e45787e690d3231c4344805918e2012437c8c710dd20f6463883c81f7235c07d48b591ae235243dc8d710f5219e46b8866909f235c427481791ae205a3f8c8d70fe1223e46f888e90f3237c43c485391be214a40ac8df1029201e46f8806914b229445d4875914a21d2409c8a51025211645f884490e7233c43947cf919a1f3a3c0c8cd0f01216e466885a8e8f23943a3489991d21d1a44bc8e10e8d225647387469123238c3a3488f91ba1d1a379c8d10de5195e45a86568a3b225428e47d1912214723e7c88f0a391ece44c851c8f37225c28e41af8fa206ba3ccc7cf035d03ee3d980fa80bf1e6402f47918f36017a008c79100211e363c680108f131e2400847858f0a00423c0c78100214e8e1e983b0a743012c93b42fb86220bea17ec31105f9124e279849288b713d422d445d89ea11721e8c4f707a1104e19084128a0f13c4283450389e2140a282c4f10a0940a62209028a70707449c1528b86464a2a9bcc4fb26f10ce61918338a50f13ec9435341839e4d0298ec4fd26394d0e1949342a5cb1604972539f83824bf2971c32725c54ba633492e8a54b151c95252c386224b0a93fc1cd24fd4ad618e92b4866f0c8c19b525b89be496a9cec04903c1078e0e681e287bf13fc1ef423d83a208f2120c1d1048108fe0e8823e86670c8c19943b1864e0ec21d5c32707550ea619383a88d2b074c34a441b8652106a103c1cf040d080e0e782028413073c104424383a2090a14cc1d305310a760e9829c88470ca4211441d86521072100c1cf04010d86192836088d713f4235446989fa11a2233c4fd08cd0a860e982a08537074c14d429f83a60a7a122c1d104890d8e192836286bf0c941af435b864a0d6a1aec32506b90eb619383ac875f0c9c1d7442186521082231c4fd08c5119627e84648a1f13e428744af89f612ba255c4fb095512a627d84a8895b13ec2565253864e494a069c32501a54dd61779374a67f0ca499f532583a24c929cdc55f25dd4c560e69314a52f13f494b52bb83a64aea9ccc04b24e94e5e0348204a72b1e5c103857707251f363e681aea72700fc1975391a6160cba9c7c5510b624e36295868ca20304ec88081509017231c40541e583ca0a4a9c5c22f060d4e260b5818c83cf080410180130a3e079a9c3c681270b0cbc41488bca1df03d49ac4fdba1de3f6a9c1c26b013a09029c0c18d02da138a9bfc7bb11794df603480cf04094dee2f585ef0a6d4de60ba9286a6ef0194038839281a701c42c08362819f034c067802a865f0c6c19753758d4e4dce09c82d8a49305cc9245371a6e210a4221843f20154dc69b88437086640329b8d0270896474a9b7c6f909be1cba20fc329083d43be9b78fd7089643ba9b7c43708663f521a9c13b06a5475e225843723ad22363b4847b09964d940df888d03061f2641087c8a6db059437883ff09254dae37d83088a1713c4285460d88f611c45954339808e0ce2305c60d0c1614da9b4c13905a94d9e44288c5918e23129b2c4f1037e132c28353638aee16c29b0ce771cbe05f476b535f84d208fa9aec55b04b649aa7d0c3b507863e82984c56126114d6e7d28f2b08563eb29acc31b007e0474985832e883f19a420f535782d206329aac76f0be21cb21a9c4fd0d5a0d4c234510189fa1e5c9a086ad08d13f6e7ed9101086a43d29a9cd491c5e)) (q (ReplayFast.packedGroup 6 0x1b2c3a18622a8f7181431352f1a8f64bc45d0547ba5e217a465754798b1e2d0a9ddc591277551de0a2846aa8eb1a64363521b82ce06328e5cf83119e472c1e1921a820f042c08381baa42b48547d583b723bd51ce2f385e3175548ce91991daa8e30e349be546f872216da54fc4cd099e131c54f546d82d606eaa35c16b061951160999444a8d30a2c88754678b960902a32c16b2671518e32f8690a8c3057425f88928b7306cc9c1830c88bb06f43b180b308b916de2db851f0b714b460de87af0f8e4b42a2fc0b3037a5036a06945da4c203923afc76b03821d7aa2dc1330d3e06bc40782c4a86b50d407254598aae1a32a2bc05503f951560df940ca8a71b9c38b545190ae221aa27c28b2585513614582faa897040414c5449828a11a2a23c13b08d14e9e3b293a6a88b1a7c16254438ec606f42f280b1116551063e48184a87f1f1c40d48db82b61ba446d8184a7bb17949ee543d82764bd2a1dc15f05f550763c38824a7af1c0c11b830ca68f010c9a3802aa79746d47ff844b23154f269d28506a6fb011c19a534f8afa0d82618c13902a530b60b684dd032530a61208c258a4214bc3484c218abe078a606c1e103c60054290824097ff4ed41e74bf584420c325f7c5510d212ed643d888296bb0bac3e54aef81860392540d403065d1d7e30280c3116511762f19412833b1174142845d033a0fa460683ef17fe13e4616827b01da0a045da8aef16ba0c5406385930bce189445888a710b24b849e5942b2596509c6108c2517de088c0a28bf502ee06ea0cecc2d18521dac22e875f03360674077827b05022ed45778b5d0bce2a049628bee9503181c96587f70c4d1d7e616875f185127ee0b3816900551d7e3b5845d0ebe2a0413d8281176a2d7430385e70c4e22c44448509096212d49a7475f8ed6133c2848887115a09ec1408bb516ba181c2f3862688bb27ec22e875f0c8e18d41f683e717fe3034061828318622bbc5ae87a700fe02d40714c3190a64b8413e8bb50c12509c9e48266983305b40c9475f88ba1dfc287845d13f61d7c5778197033630b49be84b109ba13846128c1918621b9c3b185e3283a30341f08bff00fe164c1968625115622c4454883d103e22d41bf849308521c423afc45d27ae1d7c9be8c2d0ec630c4a0cc4e10a1d4f5e616845d13f64f5c5ae80b50bce50640618c0d07c22ffca1b8aeea873197499d54378b2601fc31287b101d150664fd8c2d27ae2d7405a85e708ba506457753d7a7ae09dc5da541d8c0a0e5ca0e5435a4be1e62a0ec62725ae0f3a42ac87b10a94f5e616860713f603049be845d0efe2bbc9958bff07c23034287860709ba13846128c312856178c42988a70c4d4cae2c9807f276111769be89fb18521174323863f26562d7405a93d7283a070406080e50f4e497c97088870a121cec3b28265186208841118bf5285f05ac99453d7899a12d46188b4918494cae141845d985250bc1fb83fb050e035c30c8b5d185a4f5c2f389fb016a1dac0e0939f110a220c443886f109e497c45683c901ca189c1ca81a90e860f7c19e834d18424cac22e54338aba1a42a12c6070182220444392e124be22b4982942501c950be13b942e8f2b05943788794a8631d2c3a88730a85f2ed46148c2d0ed627ec0e08aef28164f5c9cf542d8d521d72a15c397285318241e746638cc61d72a13c60904c950961268626a847012493554218b36507e3c387d4a837174c12253f58e060c329a7d34f03254df64fd8a8127ea4df4323863507da0f9c5ff8c0d2836507613e8bb4a83706f405980c301ca1e9c42992e10c1222fc13293c987a20f3c19f839718424f2461254158df2136c39853c985062bbc5ae81ed04462fbc5fa86b125794df654093c9282a30c49fa89fb150202cc9be8aeea77b06f42c9807f0c4a1ec49de541981ca22cc3d786051162303431283e10b262ffa9bed37d1ef1505e3c087d303bd505661689fb150202cc0de87630bc6504c5da8277185a178c38489fb150202cc2fd8f7ca827030430388b2a76b4ed407253f593f62a040598c29099e4fd461686470c6a06f413e8283176a2bbc5ae80c101ca1e9c92f92e1110e50342848c310e76099445f8221044607b45fa8bef0df64ca418481b5266e0b343ae53f5899e02cc0de93f4a8230304072540fa57612baa06c4d10eca1422a05c887115a497c44092e10182181c96688bf042a039aa04d28725764ce2a03c55d2505218627e8860a80b0494091802a85fb088c17e53cb87de0fa45ff93cb18194f169e28626a8071f6c4155401a4c2142a9ffd2e10f4d4ff6378839709294fee06383d0a7f31c1425753f7837e02c49fad39f27a6221c0d1925f01c94fce34f813308b94fc60ad84d1037e220c3e080b303094f4630293d091b71c5c3e4c7c911b54eb60c293ad01c94fbe0db8150a7db15dc9f5c06504094e9e9d38508a7d3156419953e78ab6078a9f2c16d09594f8e30283cea7c316041b053df8dce12529e9c1bf27a54f763b193dd273d4f0e37488d70c0e088c45392e1102a4f0c132462b8eae11a2312c62b0e7618929eec883110e22d445693db8e2e1d0431353d98cb21a429ebc4c718314f56022927ca7a74e7c96e8184a7a3030c1e753cf82b606129e6c18525ba14229e5c605067e0f429bec1bd09b63094059815d030a1f1492f937d17fe) (ReplayFast.packedGroup 6 0x14e42148fc90b7a10a480f45df89c605b427645dd89c613b40b684ae8b7b0eb410d824f248e1f4c3c183cd113a10a41e990188b130ef481d8429206107f679584291e4902b6016801500263ed40568e771e3a401429085390a3e07f47e885891f8654cc1de8fc48b1319341de8fc5075e0eb424683cd113a20cc3c5840d08aa3f220fec21b049e491c3e9878303fa0ef481283ad07a60f3444e901c83fb07f41de8ffa83fb193410d824f248e1f4c42d8783075e0eb424683cd08261034004845306c254f45858379203102b629085390a3e00b400b8015002607f40568e8b0c9a03dc19081c5056a177473785890822104c229848d06c20ebc7318e650ad616f4247851d1cd622943dc8683023e1c240bd84ea8b130ad40e288650f16216c3ed88b7104221f434186810b12177c28e45dd856a07142ee88650f7a1f6c08f80b710f91776a9c864d01ee104422983611dde115478440ad81ee14e487f85dd261e193407b85210a72147c190879310fe072c15687b30f76218c46e811f2a92015c056878c90ff148443f885d105e0ef483183ad07a60f34830889d8ad60dc402b834690ff104c24683af077a418a3d9c8bd0c9a535ca8d87b510b655123c9c64d01ee41b41568793117a538a3c9c0f72971177629c851f297e177410e82150f2641fc94a904c8f27085410e864d01ee148428f87b30f26410c164820520e6097c13483612a66414422990750392093444e841110c61fb23d9c51f040e410a3c9c37100ae0ef43c983af075a12341e6841329da21fa3c9d075059241122eec51f0a7252fc32680f70a461484190954705660a743c9883710ca228c208841308a612341b083af210a15ac1b88057068e16644c083970f661774859479385761e4c8b99043059241c2aa5c5bf049a3e6aaa4c41108a60d8485255478a3e14e4a5f864d01ee551c45b885b0822114c585836106e24212aa3c539297e193407b852129c7535ca7195458c9a03dc209848d075e42fcaa1c3bd215952fe07b930f856a4c3a87fc0f721fe3ccc987c21b297d4a561648206a2ef1bec39651738ada515a87fc2b51e6507f60fe8f7ea1f315ac1b8859a83fb470476e80f70a46148429c851f005a005419081fd077a42d41d69533079a42a42b5837100ae0d1c4c088370f7a0044056811883fb03dc0168017002a004c0e2824f0436491c94a87d30fb2216c3d0930f055207f402a805721f20d84229840f091a0ebc1de90fea1f345cc89f954121f143fe8bb914721fe5506164829c83fb216c3ee8783005a005c00a801306421e0404b9541053a0aecaa1837123360d842298411081e145c24681fd075e43fc1649176aa8702ac0415541802a004c8a383af075a12341e6840f08a60d8489f953d86e221faa9dc5e318ad3ed6291851f005a005c00990031f6a46fc07b8539005a193491b90bd1f52071412782b52a7621f420987d90fae12343dd88a5023e1a0c46a817b0e1213ac918553b856a538e43287bd02393ed61fe94e306c2114c94b8fb52a7a54ec91f4fb5aa763ed2a9ec0f72a764324a9e953fa61e4a92a9ec2a9053a456aa9dc0f70c9a104443287bd023a0ab415a829d20d5538ea718f93214e48149039539849e22eaa71c0f708aa54e41b78f131e2a3a5c736864d038a093c20894e310f954e622a83fd18a254de09d8464aa6b10ac2149038a8ef1ac4a3b55338a42147c1e9835f2a6300741d6552f8082077aa96c03900663982a95c65d03e3125c9a141ef838e07bc0f89344aa531ca4a93c5570d25549615e82e8aa471f643dd8116aa0b1484a8255218a56148c2da551f8bc622caa8ec4330d761a02a8dc0f7023954661279246aa2f0dc495755158ad61662a89c65d266954462978244a5cf4b9c197550f8a5217d2a86c5570d16542e29785f4aa1352843fb88beaa0f155c394868aa1df112c87755058a5e1a32a81ca8103b953ae02b94eaaa0317540528244a9ff53ac92354fda83e1662a7dc5bf0f9d53e600b9276a9ef14a41d654f5802649daa79c0f5055a53949bf88dca9cb14f415694e4a9e30d2428b8410a9df1044a76c78b106550862a09421104153ae9588084a9d34ac492354e78a7a1ae44724785905e1e12a72c64f29ad538e43187d8a52b00f41579294a4e3154493854e187a64962a6fc455192153762b58342a9b7019c1b054d98c7217eaa6bc6b908861a02a6ac38b0665534e2a98332a9a3043433482a0a99f17242fa54cd8cbe0a6aa65c25724d55326394868ea98f1ae40ce5295823a4a5441054c586e215aca61c05706910ce62ae8338a98300f4a5fc11d252a0772a5ec3690ad647faa5dc65501f21042a5cc7bb023952de29194ad802e49f21c7c38f295952d62ae94b3808e49daa58c64f0d0152be2a993a0a95b154c19c54ab8cba4d0aa54d2612911529e2af927d008a0542a52c0450abe49f2a51c065040152863038626a93f0c44374888ea807500c92346638cce198aa4ec69b05160b8c16147178dd21c5aa4dc0b3037a0612a4cc13b0a1e1d2c23454978b9617d2a4ac0c72851524e09d815089570dcc8ff40cb82ee1c1425540c98192032c01554918eee143aa47c15b291b1ba417d548b83822bbaa44c1c10a15521e34f8133058d52164058818a907205c44b548189a22ca2a3fc54d065d4e969d2871aa8fb221444388c5115a))) (q (q (ReplayFast.packedGroup 6 0x354ca9c8df299c700b401d935d1aa50a562479173052a4c3caaa8d5a918f172c1214295a6b613e427d9549007234442a09555052a37cc667882b0fb6491c10c821b1b6e05346714295807234442a08daf2aaa0a54667882b0fb6384caae42959a2215040e28daf2aaa1d3c3ac8ddb1bbe559c6cc831f01f21954155955d0fa61ffc3e782950b76170c1798d8b04b2231c6ba820f1c1d36beaaa8d110eaa06d4aa281012ac636bc12d8259061a356c0e28541007254743e987d91052333c6ed8df31bbe559c6c5831f0c9a170c3e74ccf9a22333c1db8e0b0866387a667c4f909fe0edc1978ccf06ca558607783f2aa3b00e42a092470432083c14c8da9059235ca6d7d5551b5e40946adcd53076e356a6fbc64d05625472667ce0b1bb6333c70f8321086623326d7cd111b5e37dcab0820f0436053465f5561aac65554ab055638cbe54a2ab0c74f0eb2383e36e84fd157e13e45618ac708ea378c1db8e0e9bef1d3c18c4dafaa8a555427e84ff01a655846fb82192ac636b41db8daeaac71d540da82c9061a512a6fbc0390a8213f427d924715822afc3ec88292ac6382c6ed8df707fe0da4197556389f62b0427f8397157555863a7826928ce007410082c90631537e1b894711975102e3c0840b0f9d45ce8b9848e9bcf06342734d4189fa13fc1b2837706ba019c65d448f836a55842478d41031e379a6f5c4fd09fe15b42b58d1f01a634ca6f3cd491a221d3c27c87591a7a1b7435c843b2ac6327425c8a9c891f379cab0848f0776344470f94df1bd61ae470754df8e9e1d6436e4deb9c3e4d6c705842f1a22383c9ad8e0b29be31641bc836d199e37ac6fb54df89fa0e04a6f8df6a8035004073556789fa13fc2b6856b1aea034c6eb4e4580ca0b241348200891f379cab08d110e9e1d6436e8e451bb637cc6f186b90876558c2479565a6b6377aab1c4fb193139161e08de69c270aac6cb4de79c263914aaa8de69c8b0ef472255619a564e64ab095631bcf0edc6f355638776558670983c11bb5557e9cd8d5eaabb150401c81deaa5f197ca74c101053d535e2a6952e8f131e2c3c44e17a6ce1b2a688d4d71c2e53a4688555b8a42090aaacc06725f1555e3aa874f09f213ecaa9c72d09c539361c681509bd713f427f8e4c9a2337ac68855498e52138a726c06707060d72720c7292a9137ae72695531c8245ccaaa8deb29ae0edc70b55558ab24e828b9c4f9036a13ec8b95553a9ae0eec70b442389fa13ec27f83ab0752008c2978422aaa30bac18c54d79f6a535aaa7c4fb09fe02942ea83b0aa9b197c14f554989f213ec27154d79c9a535c6f5954729d2385aaa3c4fb09fe0eac1d480150a4249daa6bd4d7076a385aaa2c4fd09f641b2a9ec4fd09f613fc1ad835d0a5200741d8537f823a4dfc3415427818e509aa9cc04903d154d60df94b90a114c2e9858118aa37120c4398824a9d30ef468854e383720542a6bcfb51a220f0c72654bf8ed64e7ca5cd3b70c51520e3789483289d5066a748088a7c3341c9adc4fd09f643fa987c55b04b6508a956c65d267d45ce0c684e4a1ff040c20e50758ab6096c0f1506d86524ba281dc04526b940c615a81dc99ff33fc0698ceaa04b156ca114fb589f613fc787c5c907513ace033835c9d631dc4a0c4eaf8e0a05dc1864e878a220cba4c0c07127c121f627884c90ce21f7c40bd3670d8d0d063ba86e083ef1b04109859a826314f4a6b40c5849e21f202fc09503921fa47cd82290642216c3c08413082204c406281f706824b0c40b805e917b205c17d487f84923aca3dcc7b905560ab473947b99cea0ad474343318aea0d7a08fc11f066116f600483488663011c0258e76823f011c02685bd06623a2c21b864d01ee07f4023802d038a0ad42a5887f1302047c3da87b90f76216c3eb88bd082621f4341824704921c242fe85cb0b923ac42478eae930321fc023804b26c121fe0e281fd008e00b400a887f10fa091c12489811db23ab431c8e6b8b9617e24c0c1c510fe21f412482b50a96077410782471d3e3ab4134946690ff152c15a84370c9a03dc43f48dd8fa6491a46ac63f0bf11b8e2e483ac8b7b07f4199838b01ee07f41998365008e0134016801500260cc432684370b7a3a5c74c853d0dc6217442d8787116e0e047478e930ad61ae4431c67d0bc6165a3d9c6b90b2d1b8e32681fd06661044023804d07023a3c22a8e928b7b10dc32680f7056a152c2de8f13254a1f4c3ec87d710b61eec4528413023e2354341848d02f61b8c78645bd8a960ad421b864d01ee16f43d98f0f10c621fe3e987d90fae216c3dd88a50826047c956868290c70ad40e2887d1042091c124820f1d663aa413482410a5208123d9c2b5038a10dc32680f702fa047c3da87b910b61f5c209887d091a123c1248efb1d661e4e2ea83ae8b7b0ad421b80f72a7d1626a0f92468663011c76e41fd808e0134025802d002a15742ac83310aa602b40fe842b086e3c2c00a802d03fa10dc1fe935b002a00b40fe842b086e430400a802d03fa162421b842b2475162600a802d03fa10dc8df8589077a46922c4c21b005a14e412792470fa61e0c21b842b0a4200541d683cd113a54cc90141fd83fa54d481741fd83fa3a042148e7c83fb148429c81fd0b1240142de8fd1204a086c12783ad248e0f343e98783113a0f4c80e45bd8a42) (ReplayFast.packedGroup 6 0xaa49ac405b8372054a02cc11302222e046038349090e120c004805b00b21afc35b86c1023206fc26781b909fa142444288871016497c16380e71402334e175815299672c7c23a8b2290d74ab46ef48018cbe1a323cfc2af03b91e766cb82a91aa10e7e3aa81b50cbe0b2414e829b003e0e7a218c2af1b5110066be81b90b0610c43ce8d750f3e044420081508f3b160c3ce879f817233aa3cec5830f3e14fc2188b8106da13f4089832f104e22943ce8d7908aa31423cec4fd09f61e723cfc03f068d1476000832e886333ac28e8d7508620edc6bb479d86524ba49568d7129ca361228ecceb0372160c05c81111c9910c6aa38fb51b0233ac1e18d748803011c0898b8106da1d3c3ac8583280e1b742008c5883cb03d432781e529c910066c286b91af90e7e100839984d20c32089c431080200f42a081c502262e0418e8c0709fa13ec27f83991aea37cc15a84371bbe0ca4974841d267e36640788023003e14ac324852f0762376c1cf8cc726820aec10282931002147413485c31b150e662008541038a044c0888b81063a301c27e84fb09fe112c9a98d8506524ba420e933f1b4a03c4011801f0a56192429782a90762387c1cc82930576081a1cfc541038a0c7402b8cbf0fa61e0c3c087cf073e22721ccc80107321472200c113080210c43ce8d53089635ba3cec11109fa13ec3cf844b0f3a4d4a3cfc4fd09f6377c3cec41d296e4cfa218c40102264ab46ef92ad0882388a200c113086a10ac6f141138226148c99f855d08621564aab4113a9662e0427e84fb262a32cc08994f90839044e0898cd30856335a089c1111caa551c19581131abe10ac6b1411380ae0dc4258831d180e07142a0821b255e23943ce87a30f3e1e0c45187d5113a0d242cc8cbf08e21a643b382b5055e044c3638781119621ac22684010f9e0e7c6e144318862392421b8e24886311242188e2e99c720d43ec4cb399664ab46718e49088638ca671c449087a38f2659ccb3087a10c47114cb39c4a10ac7194b818b062e046598ccb8222538a659cdbf0ca70e1c3294c078aca15b42b58c07196655646654c0780ea06e46038cdf82220542667c2c9053a007c94a4c078b06301a665c56b1b7d32fe10d81dc970302e45c04cb389fa13fc66580d3197d301e05c8d110ada15ac5c0c4fd09fe33fa46ec7dd0f39215e02095028b7b1e0c2de465389fa13fc75946519b520a8c6cb46218f4620da2edc2c905350e6627d84ff07360e6460344ab86da0da46f1448f83824c7a204c1c90a7653ea1a3c0b919ed0a56080829f0a4649f2130cce7017302e47da80b904c20a54aa383c31a5d0a5668882610a7602e4aa784fb09fe551c9ad8295068e10246c595671bbe072412685bf06421f4494c882f04be0eac1d4801d0a524be46eb836d08aa4ad41028d748847176c2cb4409878609821a3d54f07864d6c3aa81b51bbe193432a8df31b320c34a9742958786378a131c677194509861308d111a8e35ac131853d068d098e68880b91a8e09846b5935b1c56553c6c98263084613ec27f83a90b761484aa38def00760a54411832f08660d1e9cd8e52852b07241a382472845098605c8d11052a333c1308d47084610249ad8e2a884713f427f856d0ad612aa204c4092a9e123c2a081c509f613fc1a385bb07511026aa7848f007215043e992471042086466f814d1b650d1e19087e90f9e3e6c32a864d05e6368ca978e5284c70d94a9e8e0306da38e2130cccf0172553c14a848f1a2223742118d2304c20d94671953d1a5e537c699426189fe13f41ca8cb31bd634e41308d1f01a634cc04a803909f213bc131821b197603bc1f983c3071a34ba131c3210b7e15040e292470fa61f543f487830f9e1e1c11486530ca2166430f86210e8e1fec42b8267292a01641a34261864216fc04a80390a82071427e84ef09f613fc10792470fa61f543f487cf0f0e08a432986510b32098413186210e8e215ca148b8308122e02691d54f03aa0972211c4230171338e6a083691a65237666780b92a9e0a542478d1109f613fc21183ab07520074294852125f20f0c9d080390a8207146eb95671bbe0c7467187d32a32208410c88dc99c716fc3f487cf2a96195432682f31b3254bc6f94ccf8172553c14a8d231b26553c27d84ff075214849d083c31b15123e12782491b250a567da80b9a2e60a5424780b9077a370a46eccc7029a36b20fdc56d00aa08540fd433b80920cea05cc0b9007600e46f793151ad502e66ad8cdf1c36344405c882b0fb620846b5931519c520862a092aa8173356c66f8e1b26b634444108d6b043602e2410c049104102e62a080b911b920869cd927d262a14e46678dee8f4b532c18640b99042025c18f81c50a821e0492380f10fb21e843d280b90096338a05cc82109f213fc093817b0172021406d836507e5356e3a7814d0631338e1db8dee904313f427f805700aa12ae70180d31b01123e14a8dd1049e091c14a9173091e35443aa874f09f213ec02481e92aa50a568b9848f2aaa0a54255803919c512ae9878d511c8236bc6889555048e356c9ad8ccf1ba6209c4528d11048e36dc412878709fa13fc41081d71bee52f46df80d31ae615b42558dc89bef1ae46e4482190561f6c410821b029a330a6dbcd112aaa356c9ad8dc51bee36a26d7d5551b75356e2a0853f0a7a)) (q (ReplayFast.packedGroup 6 0xf141e091ce917b02cc26793cc901322f440448a38f7a228aae4c7fb1019236e3b088daab8f17142fa55c59fea448c1549070ab8717cc29b40e181c2142297cc7690d3211d497c55c1821a10822b7c05d0add56fe3398677143d51460e09450ab7b0d6403955bb87b2511aadcc35100e54f2626893c8ab5b0284ad655b79eee467c1db918a8e571a4439555b58af20d8a809c3b7202556ce32f829c98871a6434d8c42ab6356c41b983791d9956c68c683751db156be8d8918b06ee3b52ad6c5cf048956ae2bc835aab53147cad44f8d9f1a15e41c955a98a42186a5f4c69917d1569e34d8816ab4b17341d655a38026005406c557180d60d7aaacc5cf04814ade59d8473165d38e605081ba8f931d343ab94470a1e15e43e4481788f6205a0c1c6e7098a05740c148058b9e08fa0bfc15b0cee045415c880502fd251605b9570928725144a185369b1707b4a4348978ae216ca3e4d5591b151bc6295852f0c35182e27b8e390de2225a0c1c1830f924c8216ec7530eb61d5c30592b703a2074c16e414185b20b5c0a08204ab4305cc12042ddab420b72abfc4d72afd56263b095888c471d9c33985e30c461b12ac4c1bf2b11224e0ad8892ab4306c4187559f839e074c16b558989a219ccac48506ab3b1d4c3a6872c912f21ec44b525b8ae216c230bc5c50bf1184e30b8612a347468c92d918e8e731ce45ba8b7b08e22dcaacdc46708c6050c1af5599855a419a0b2c6f102ca124aacbd597174611cc5ce559788fe11dc5cc47398e7211dc2378b948e732e3423e8b9c8d9b163c2ca8ac48d931b3439c86c89b1743dc1ad835f2926007c6c5818b024d56560b68420ab1f1d94ac7559382da063a40bc7690cee131c40b55918cf60454227558f899a140aac6c6770ce62ca2ac5cb4f0b2a2acaac4c8851106231445a86c70e7e4c82ac3c3c51f0d5576234955d08c5561604e8240ab0731cc62d86771801390671c88551c815606373815d2aff1c543e48182aafb19ec0ce557b8ce619c457253c9a7921c5aabcc4d30cf61c6aab5c6732ad543ce6bb90f2902f205c28155778b2a0dfaabac4d32ae70cb41e553e589be4f92a41c4f3290555c63b086730bd213640c387c90e3555be3b4850aaadb02cc52955698046007c06c4d9d8ed219cc6ce4d7d9af235f41b8818888b704cc22d4d9d89a23672a41c31329053f0e3b48b3e9af335e47e1956921913bb602b94c50c42020a0c4c1891dd955ae389873f0d8d55a615682b520d53b0674b82ab1d81559e33991beaabb04fc2105557816e133caab555980260d7aaabc1bf279d554e9a1931c918722d4461554b8ed6142aaa4c76b0a053f0e6bc8fcc9afb35f47e1553f90160b1a771cf891dc554f62b59420aa731d6c3ab82dd05fe06eaa96c4cd172d50660199418aa4b0d3430d470b8e16223aa8ecf131df20ef4736456f8ade0d2aa8cc17702de1082a84c03310420dc402b92b2aa07051416d52619e2647a41b5920481c349840705293a526521aa7dc807058d53e690f8fb3076e47a2a6fd2371f520f0c8ee54cb820e1082a5ec15d2882514a3dcc375231d06260ea87b91d020aa47614187830e065c0c454b7807a491a446c1151119516e0368206a1530bc42db4fc3a1523f0c1569060a167427c7a183b7216551463b4931ea89301c410253bf80da4efa776c7b91d35098e339826290fb1a6c43e4ee39e0e3bb4771542b9de23c541b48ee6900b20143e15429a022360481c54078ec219cc36353fd9f720ab481f53bf859e081a9d2c0311d194e4e91c902f055a454a9aec5e316bd4d4e34d86c68c47188c46451c586e20ddc8e2533f96a62e5c3398b94a63f11fc97cce170a154ba634d86caa5970e2403383308c4722b431152ab876e487a7b9cf73076a3dba94cd289212a0ef479a528987860ed479c525b876e3df2911c67b0cee2eaa8f6d1ed24460edc7db5173820a0a728adcac50bd22d0287bc06706bd07e615d81f8a06b0074120501d807254fa7cdc4f528b5394e99f928890fb1d8443e4e4d8c0e5422701c43f1c0534ce0e08d32997f150465f4e49807254623cfc03d0f3d100629f840083cb0ab40f240c5838a0312720c0c7285538e60b293fc9c6712fc9df41e7839a079a3efc4f10fbd38ae18a92ca84530934114482180662082712c0412a59233618d88cc9c3f04441a34e0f89f6496a114c0950b7e08a2705c37508820cba701c54906ea0cba6fbc497075d37ae07e81269b6f1ac4a244db38ae215cc3ae4daf84160a8ca92487d88f621f26d6c69b05890f46284945107a136769d294549b2715e41af4d8b8eae13f40a184691b0b01ac0dd4d81888a112c81a4d7d9afa0aac154901c9afb3f9c15a913e9af335e48ad82b51fe135e615582a9207135de1bb836b21ed35d65758ae108f22b926add33d2486081a6a0c663053d0ae614582b88c27184c29b4d33818251749cf4d238bca1d8c3134d1f818618141e84cff8efe143a675c0a3093e0eba66bc76d0db9332e25a939e94031814a5f486b8856110c220886b1be51afe15a82ad1a9910061b4939280b301641cfc55d273206e4a59815082271154a5d40598b060d1c02c8dc880b713e427f956080b3100466580751b76044c5c084ab0a7e00fc197882710ea20ac3de88230f060444077805908aa016ca52839f255a357c6ce86b781ea) (q (ReplayFast.packedGroup 6 0x490e44d88210bce5452090c6b50ce21a3c91c40c7818e0482344c6870d12184a82fc6a70eb91e4e05287928b0301c42c045a78b4e168429b4209a48608227f2d05f056a0aac7f24fa99f0e3e441b48fa8aadb02d4ab64f659e7e0aac7b245818b020d7ab19c6ad08d1417e7e082ad20bd58c629485210b6958be331829aab07560cabe8bf70ce63162abec6712af958b60ae949aac571994330875cac531aa43ae866508d5589e2bb8206a5870a2c96148c391864c82b12c65b0cb21d72b11c1bd01620612b10c55f0d2512f637384bd0e214ece06393b28d471a8c3508536ab8717b4ae1561f89ba143a2d6c2ef265d0d062d68340858b0a34162561d8ed652221d2c3a507bd1fde2c8876701824b343fb8e2aac371a94178813b288e4b6c0a980432c330e1c4e556178ece52244428887118a22b436187430c51566e3438cd68833075c12a40898d4a11a2043c419095d00060448001010d4cae30380c12655557628f85232b365574210801f06bd26e64dc8b0aac2b15f43ae56139b6616ba37bc5210a5e1bdaa34d58d28d1063e98d818eabf7156494155238ac24a0aa4ac1250246033c0dd816928091cae2c88d788def1bdc3955469833a2c9c33d8b429457163c5764a29839e09d2304d32504e9048630494950242099a0a7c139029d282601e952303b9280eafd91ea93eb147c29485f693c306cc0c849cb80ce024a4dccb270b1e2c92448c1bd016252f2404c04b066916a62e883a8832f06640cb8808847f1d2418c86f9047e0bc4515423f8df22244b0989e10df6282437a86f713ea0a0c4e5823f0446444c1758a03053651a22d1c5a30b524b52448c6f914521d9c37c89e10c0e1bec50483110dca27d499b82eb1372280c0f6869b293a203440587fb112206b471556138df227d417389b8824321643fe405980b2344208dc1210006046a1c4c575071216cab08c54f0a52171c97b85b0ac1f096473555358ed654d2b06c1a3079d582e91c8371240557862ef818d09d957761ea9258abab112c54055bb8b261892705c0311c153b862a68ee0aa071764aea53fb8c124fea701c0351c0532fe0198cbe9c93151c72453e58df24f92a24c6b12a054ade2c0944880bf145c02f440b8642102a7c6d5bb1f194846b0592b718d611b46304b2b965657726c9c3d91b2545f631695e0a0a3093c82850db8ed2141a7d3d1db1f4e0edc908504984260864824507ba1b645f4107907aaba357bcae852b7ac1611ec95b560b98aa316423a8c50a0ab2d8c0f68b469eb33d64127824d20a93d667ac824b1e6957beaf78f3304963d5aaf7c24f2bdd58268749091041e46f2b03c20f2bf5581628783f08ae315c430d5603a11e3dec124911aa1c746c4871820f211558062c88c9cabff011c9454e8180ca3a02afec4c3099e3252251c0a3094605e27c2c4371f0957ee917843520713c367868f32abf310cc22595f9041e40aa7eacfd5041e475c8f555e5abf257947e855f98866112c7e355f7a37e43ac1079092abeb4384841820f23193f567e08fd5041e4042af9cf4d1e6a083c7c553b9a47a43141079108a1bb152401f844b270a1a1225fc4cb097e2cc274ace9521ba086c10691068af715ec101503da1c63b54106908a9e8f1dac9dc86269d0b4c6c0c64e6d9cb63d1c742903c9cb339b41098e589e2757cc78982131d5157ce10e8211221544562aa925a9edb41fc7b6824922293d1e1278f46abe33c1c751820f1d2557be12690529d0b09349584e5b9d0a396a7a3c20d1e8d3a16126824f1d09412e825910b218e0834789504ba0963a641078ea8a097086c82555ed8af20f6430d55afab6256baaf5c37706d6481aaf4c5950b2632829bccf772116092488b4f0da1060edc8434ea5a6f21b8a74acea51d2a083c78655e79e8208347a754d79cb2083c73652b19e82085479650dda18608548244a81a9ae15340208a809dff22ec77f5045a1620854822504ba09a08548634f0381ee10d49ac4ec98066020495881de9d07150491f4e7b9e0639ec74b8e8304263a2273dce7b0432082c7534e7b9cf63b22781cf03043a084410b904a9e073c0c820821520f93c0e10d820d21b93b862a2853f218d3a762a085470a9a47a2740c57b040939ee1078e9c9cf33b8473c8e7b08663a02770cee1089610d47814ee19dce10dc77055e5886a42e2af1d5e31db23a2c1078e9eabc7578c84782152085578e106821b21cd425e84b8fc1086e4282af0c5712bbf153c2d952b788e2317a86ccec720f2083486c4b2ba56e11dc23f8b2aabbb2c4c3068b0aabb7009c0e9936b02f1434686c917b042a3b1a82bcb13161611ec587503da0ae085410d903ca0af415c10690d09cb7396c1258e569e8f092c7a3487f9cde21fc74c52b380664acc0ee55d9a4ba055297fc03f08964bfaae0c6692b81575e01e8e78abab151497655d39ef6093c84755d19efa44741249090ab9f041c20e55ab8eae15e4acd95aaab9b1a6c1615549aa924ede9db8624a78b1dac9e255a1a6d6568499c55bb864a0c8c1c95525845e51aaa30c7572b7550fe2bc9524a5874b0ca1f9460ab97133428453cd836206dc053925ca39f17341ea83a8901320246d648998eb6173c12295ad013a06ea40ec3110d360b8c1458899102220748e5cdad03420bea45ec1c111793e0e7d683bd242d233e7c191cb119e) (ReplayFast.packedGroup 6 0x37dc8ac47bba0d237dc8314413815a005c93b85530a420cd4011969f262a0ef42098649a832454a209c0ad002e0cd498a969f06ca49dc2a983810aba03c401b8413088610ac8a0441382221eec8358d79203902b63248413015a0d94b4f931507160e043dd912cacb7157434947bb806e1eec83391492d5644e23ddc0370f764184832805708aa531407b8837229b1ef43d1811901660202056d69f00ea4c5408885d929a60cccb318335015a452483296a32299104eb4b864908265a7c98a83bd078a4cd4b53969b08a6418cb2d94d3228a5a8e1bc87baacb70d941c583812cb64512b4bc4132d3e4c541e29069049e4544b52914b266a114cb5182b5018a1f5c45296972d1e455ab52d31520d222ecb51915908aa598c1c0913a8c93104c1de83c52d4a5a9cb4f9315006e419c8a481c5049e0c8407b843722aa598c324838110425aa489c56ab838a093c410832101ee5aa602b95090fa602ac3c056a7a2865a6c8a856a1ad420dc489d969b22695a8629d933508a6596cb4d96a120d1596e29d965b20c55a96209969f262a00dc1de83c5088610ac8a0933508a65a8cb4d9063228e151cb31836507160e048a2965bacb644d2b51d31522b241a4b31854706ca0e2c1c091572d4344ecb2dc21b2c6a53128a0d31520ca453c127966306ca0e2c1c0914d226e208410d94ea88275a7c98a83bd078a14bc2919277066600541b2965b0826110c215838122820e2c1d796a122ae125c8a65141a28219748a356a18a5e0eb41d783cd2d42197424b9158ad4314ec8329137043658d444e565b877a1924a0cc53b06ca0e0489c90672286086c1d69635079a2272324c38b22a5104e2919277002a0ccc29786492d3e0ef41e2941906ca0e2c1c09157228a44f46fb83ad075e015c8a683cd091a03dc22a965b08255066b4f852306660d9493b80150a5e192498a83bd078a1eec8349063075e0e042469061283237dc832541981ee104ca7682c28f7714ec01b824f1042086c3ec94190f761e84059808500120462b4fd4711d695a7632e969b892e1082b4cc33326fa0cd42908ebf1d7200540fe8df71d755a5e10d803d0d7204c41bc851728413f8e15582b51fc55a5680382a9226116b635385aca82706f40599412ad2719cc38d54bd898a52f2b33c7792ccd5a46290852f0d2556c6ad88ee2aa13086ca84568f8aa65352b46c54f0c6e17d2a16c4fd28595a2e33182a0aa3f1d8ca8f56898a4617d2b1cc26f0409066e230836281d3010cb1c40e381c6066c07456878a0e1144b42c86711055a0e37d87acad0327d49994255816e17a412a567f8a3e14ac3495035840608042949034acfb4edc9cf567ba382093488f567983620632b3bc63f0bf559d60b684df032559ce03f8f06a997035cb1594caace31da42844e39847a027471c557b802a08f2a91c1ed0182181c45f93ff01cd1d6e3a9875b0e9a36cc96954fb8c0e52e63b594b92c39523e24c841aa8e714a4297829f0281507eabd8af0852703e41495407ab52571a98fc5c9075d4ba629885270bf94a160e881cd04b944ce0ea8fe522660aa480a516f8a9a15048b751cb884e10fc7d24f598a9e23042fa4a298bce17a46514915a8e62e9c2f48cb0918314a429085b0835706ac8e148a38a5a149c2d845af8a5214842d7481d83a228a240ccdb7256e5122408c9fb0319200e7ac918e8f6f0f4c96545998ada16623c8c0431bd6062c94d419988fe1da42ca82e503da4ba498f88c1033253ea389d5c30e59195e024928485f7072404a878085f30134a9142c388aa531215cc3871d650ade2a786390bed06ae901843323ed069e2ac94ce832f09f41fa41618a82086c410941f21f1057e171828b0d361ba43b086732396200c46088d305720adca0386c50e2a1c4c088803d038a10f429d84b1032e2064a4782fb05f2068c0d081a702b2057c0b085bf049636b440e880d1022159c0d585950436083c08c87b50f6e21cc266848305861f3c3c0865708aa1e42161ccff032224520d5c03d248e1f643dd8118832f19cc374876105160b8c8e588d30e261c54258869b11821b1429d88030572501c15b803d0222065c3d3880b058636b4107856d035204a40d5812b103a187c4518cff2ce1228e21e84d108fe04644518598ace32ce40a8828500ea039c4dd419785c60a2c0cb51cb900e20548e5487b8d4a118a436c87b10d9597e26d928682eb05d4b2f566f813e0eb2b36c78306855106a208714acd7155c2fa566982ee1c14185566785e20c62b32ce29086a37b297ac6a525e9598e2ae8332aa7715443454c5baa76316ab30ce350886350ab2fc1710055594eb289652acbb597421f843b0852379424b8ddcacbb378421984451c42125c71853f982ee4fe2380c6fd0e0214dab2dd4ed068959662b986a90a6d595e13492b6acab11147185641ac82591ab29cd3f088638c2b28c43b089234eab27c6310eb9026e27b84f30136170c1d0564d8a5217e2b25c6a50db959269d5832eac8f13cc27a864d0819591610d9634ac8713d4278842b090658ecb20c85b10e158fe43a8832a9bb13dc27a94dcac7b21d4241479f84321e7ab1dc4f309ea03dc2075639820600aa115c057068902663f480990456057c3c042938caa0a4ab1bc49b0842107435494468117022c0aa4083805e020a921c7d3248558d641b87830fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc26890daad33085410d9046996718bc31d96248c1b1834659509fa13e4cbab4bc56d0a82083c2cd530b807e4c2ab22c03f01ee4c2e985832e8c93314c6248c510c9230ca9b8d37126a158360238092a3b313944674703842a3f6a2d3c01b0dfe1c0c2d351d5887e10a48ea4425887610e421291d8861f074c0e88705061d514631f825c81c306fc26780b301c112a625784a90df213b29efc01b036e034406a815501d2054a90ac54f0be947b62a4832ea1e70bc499b50ed8c7e3e9a6bbd0f31aee0dc4876445b8d3e116a8e8c4cb1125396e72d887ea2f31d4c397514b8df64d52807c7510e5d3e868f68fa123a20ef47c7460b86221d9c305500b8ece504a305c6050c15116e1ff845a9fcf165417294509f2f1df418c4d8b90b2207c1cb960d27bd263e18487490631006e00d9214931b0b846c5498b8df61cba4c3d029201e10ac8ea490f884a402a44acfe7087e109c8bc468b831a14ce0d881528a4b0e4436f43258ed618141924329872e3e5a192c895111239d2191c3b72349006e8a5801b064a243c4c3898b131e14cc29283230652599c4c6868b0ce246768d684272321262e7588987131611ecb33898c80530bac34a401ba2960c944c3817b00520c8c00d96452d2e049c7fb4327acce0672192d19d064a0edc19356978052006c1949645084e049c7fe564586460ca4b1ec42b08824622192c323064a0ca48c484552309467619283291ee211547ba5193816634ca193c325064e0ca48c9845523394bce1cb92f2ac6b06d43ae55e7849e422a16bc6a705ad55fe0b58306aadf46541b491b0882b13d427984148023004442583a0aadb071401c8097282d547e31f85f4a42b0c8c19395b69f4f4854a8f956d23913e667d38f9923920eec7c3551f876a547aab6c3bd1f0d3e661d983c11f31547e1e18f98a90b18e42fc545d8a9a491aa22d2a9065d42b685683b71e7950663a8872ca80702d407153cb896a39029e2c4b30fbd38ce0e080e4976b0704a2e85088a0f13440df876508da38cc5da8506a7633f8cb4a53918ece4e429d3d25f110e14229c8c0c30c0a16449d8538585a2081a9b4c1c11e8d4ac61759336a53309f41fb52738c0a547a921d2b10436579a912c5d90c4d472e2f28716a2ef07049e2517187260fe28b6c7af01cd3d967b28fb090ab4f8c42a888aa2b3045433d957ea2af1ebc071514f8166123a8a6d22523b610cc91a514b864a0ca4a9b473581ae1cd28a3c2ef1861450e2f18f46a1674a648595057a0ae450c59d847d1645450e23f8479164d44fe2ab85f8a277401484882b5238144de1db91a0a26b1c9c390875ca26711fc60a511187a61b8a84fc57d0d62536a84ec2eb26d1066634d8198952f12d426784c7152d41be26881bf274d41a62be86a529b5419e26684c716513f96196837c8f9b3f943e650658b8a171c3ae4ff18a9a3fc2819c65d0d253fb68198fc905563fb2831c2b123694186575847b15c940563b686e09fe70abc22088569dc319742104e9d9d3a3b8484f853b21393fc60209403065d3fbea4a81529fd74f2c7f58ff7087e401a7f5c44108864642597c47b08da2cba7f4c77322ed3f9e8b6842922e13f7680a843b201d3b0e8e58fa308663eb275fc5d306151a0e9c2868290af153442b4ebb8e5259aa0fec33503fa0cca75cc13b0d4a119a73ac1bf09721422693c4cf1e8d34960e0956e8fa304e4a2d411ba722046a3e6d13321411eee24b95c08c930a2ca279485288907de2b681f68b0301542c04119885604622c0c2110109146eab689c483d3095c0f44423913a49cc0fd404d809a0f0c89244098ba212741d7412d87a6160207dd62b0841037eb1e883281bb027c1eb83aa815b12742d440998c8a16da026c04d101202b4026809929a63fc204cc04d077a0f14b4c853b077a02b4026906905f21eec1b888091f76026410d8feb2c6a0b0c7f6404d8f7602b41de838b071a01347f491451d72450c9d093990ac2451c83186b9049e0582026c38d07160d943dd80ad08123fc473a8fed0a7602647f5800d05863fcc93a804d2c8a3eea04cc7bb00ae00bc29d80ad078a3fbc6938d25063a0ff424b93150f263eec7ee81c5049e086c04a85bf2a12490cb1a878101be037404c94c5025a03ec3e64409871a0e2c1b287bb067a0ef41e29399009610248ac8ebf22ae45442a1800d2296040c98a92770a465a82204d39907164e8429c85210a4615840f8912d071a0e2c1b287bb063a0ef42b58ebb084645548338ebd0c92193410d80a5248610248884423801a41bc761821b2c6a0b0a006c4550ad60c7435c84290c9a146c0068009069220cc3c1882f114a226c3e884230cf93aee8328ebb049e05848a786b922911eee05683bd078a45341b287bb0a760e341c08eb71fce44ec89a913927424e642918561227e418435c824f043620843eb87d5114a1e1c2cf85e3220210a40f89136a29b41a443188091fcd41a64048fe890c754cc1e9928300260054a7b835e8f770e2c1c0913c8a3719342b5854308aa1ae4208885d10b61e1c45b8862823303dc190803700ae0dbc22a87bb0a36145c1a488370f7a1e8c0088119015202023ddc0f7006e015c22a8411229a2192209c3d306bd02b61de83c5262a5a7c056801701e2008c19a92770a4215742a984130c921eec834844322830ad480e5069a28e) (ReplayFast.packedGroup 6 0x2346059828111fd189e94281e583ca189c46882850a4e14c40e780190bf249dc7a590e907864382313c1e50c4e234601381f5127e07b448b462791e224240e780b31e950afe01380c1062a074c0e78f4b1eba0afca1a41e581c2009c11181e503a607440e1936b0c4e2494188872b8c722582313c1d303a2070c9b585270a5a2494468896083cb009c11181d3039a07440e1936b121a02dc79940e18e56009c0f28283050a24244a6891711e203044a886270ffa099439d80e08c4f0a0c48b828511e2254401380c1121206fc8b641e58e56070c01381e5122e241449689310502181c3b588ef260a1ff49708889114e4e7c73a8627096224a42ec82258df21eb20f2c72b044a07940e781d111f6433a112c1d1004e073c867822503da24fa0f2c1d303a2070c9b58027050207944be88f70c0e1dac98292e1114e489494241e5804e074c0e781d12cce07d445181e511d607b414590cc91d707444bb89750b22446a395c68d0e55234e10788d122351cae3958027050a073c0e890cf120a07b4112890a8e571a3447681d1016a3d5a346c1d10a6b02dc7ab4227839a073c113430f92c63cca147c1cd03a25142113cf4b041a3cca0e1c1d303a2070c140828f122e089c18487491285089e0e18281051e009c113891703da074c0e7894105af24f415bc28b21a50a3e293853103860a1414085f70621089e293853103860a1414085f703ea0c4449f41d983a6073c0ec4225839a149c0e7852d03a2433c829820f0416446c47c91128387089c11281c31232200a146c15b22b1089e0e1828311fa234c01381cd03a223bc49889390382181c266886d1e8d08960e182830a6a074c0e685272cce07d4451868d044a24e449a891d0ce649140a696aa844b149c29a868d03a607340f29245044a05344cd872b133107960f288f2844b009c0e981cd039e49140a695f70ce63f8c4a4897683cb009c4b689030339070e013825f050e1df40e18943122d076617682d68387070c3be80270a6a074c0e685270a62073c0e881d9044a599c18c868d029a57449bc82b712c257dc821905d211e3efc0f681e4844b07340e88ead1d16200c12586391db507d60e981cf2139076647e88d303a6073c477893903821d940fa892503b2427449141f591de074c0e681d1061e55fc49489052bde02c4a5e41d9804e074c0e88223221e0a2c48e41c38efa254c48b893911d6009c29a81d3039a149c0e181cf03a2599c18c8935123a1a3417586731246424c89890eb223e07cc0fa803303b20a341478227044a4d124a9c77d128601d40e681d1100618e4ae84951839a073c0e890cf041a414a4a7c027039a073c4b3896f03ae25260f690429287009c29a8527039e254cb33831912a21a3449e82eb0ce624fc493c1ed21d52466141832891fb23f4013825f039a07441438919124e200c48b92e92ba1249e013825f0c8a0a1a48cc0210032257a481c7f712c923f614181cd0a4e14c40e885f504b9234e49681cf11a62534141899311f6599c4ca88a30b22439a47dc92d004e074c0e781ed213a25ca47cc2ed0b61234e49688ff039a14c40e8824711a6244cae880b1056e258479948d3804e074c0e681d12afe25ec111905303ae25aa468d6670b61009e48c827b004d21fe1089046903f1644314481d82760222401c1cd039e578a38bc63f039a574234bc76b0c0a4ebca454329acce228a013c9190e2e009c94c427fa1be4604107907e804f246413e8277004d033692194d71cad009e06685310e2e00941d685270bf209fc01383291d621a5c40183111211200e38b80b3037a0c444a3894b0c0a030c1cb8bfe8d2f0c4447843298a4e006426d9277119d0c460e681d12ba1009e29885270bf200941d68901130a253c05a8535004e073429381d1003249dc4c48fa7119e200c21384db13221084194427f84fe24044a78999016a17a47be427f91a209fc38b81d303a20c4447c89030c0a1d8c69188b11152207c45a869711da55fc47d88f709a6472a34bc76309b24bcc8e588fd061e23da188c0b51ef909fe468871711e2251c4a980c309ee18143b1947b1162229c42c8d1f27c60cf41cb894b061e2504a4f86970efe143cb0f9447096224241888948819b14c438b8025075a09fc066827910fe2072468c5e70bc6254a43fc5310a4e17e401081cd0a5a074400c83ef01de364c94185b31f4e234449389171262200c2f3837510fd23460e690b30a6a149c29881cf0a5a07448258e6d129e250c2c9951d041a35da436c5d904b91c5e06b86191039116643688d08623056c18881bd09ee1ba43b1871711b2234c42c81af111e116468f4855872e21524b0c1cf12c23d2c4b1c20f1ef525860e781d10492433c107911a92bf0fb40494959839a07444abc5f104b925568dd908d055644aa49dc6f90e5d24660e981cf123242744ab4919acce258c4ac81d3039a255448c828b12c2257c141893b03ae41724b0c96312b22584145891903a618742c888a322595a9632285b092c7074c0e885350a4e25549b5830912c61d2418c96a52d521a4cb55c1d3039a5a5484956a992c65a9429a81cd0a4e073c0a696670d1a2464b53d0eb2126083476e56a592aa19cc1788960861f05dc18746158c2a09d2b51c2f10d1d5a86352944702760a1417892db02a61c6e02189ca8e331c6c39b8718ad3f)) (q (ReplayFast.packedGroup 6 0x252602a805717010ee631f83b8927b015c49e49478c9a193c6ef95451b310ee642683b91a2a0eec70d43b9878a0ee4681484daa8e21346f783c519f521361df83c11a2916b623d936485df0bbc35385ad0dc215dc9f59254878f05741cb83c7109a214c43c83cf0e8212524a1c61909fe532a4a0c219042e547249fc4b525f918f631e964e927b115407b848310e21e0c42d94f08d07153402084330d05237e75782a0827f237c09f84649003154436c88009273209c41288a50f0e440249ac1770e0a3abc18580a512634aec9fc44c1899a130461142fd84ca1d0417e492d81625032494c2b51fc124963b185e32941248e12690ca92331b645f74917899e464a489c7c12c4524360de80b1284e4ffca08490b86ce3e4a482c62702a1240e2a8869292032fe45fd846d17ed23fe2a785f68b5701bc6c245a58b56169429b4891898a224247ec0b325a123ee0bb87050196107c18548f982ee5022052c0a50baa090247bd349031923d614f924491e707ac99e857700b123c684982ad20b923be06a802a851b1ba414648ed83824e52475c5510cba1b6434848df88c636dc354829c91a71be439648d1899a450a2cfd4ad2a9916762cf85110b39228e018808488b715e4b0a445988b2116a00dc01b1fdd21b600d95c281d3006c074471380361c4a380c01b0e01218e00d965882eb006c0ba481180362042401c01b13f51a8e00d86a28fd7006ca4a468980361a222d1c01b0b451f2600d95d88f3f006c9e646138036184a16ec01b05b9032600d80c88e57006ca02471780364d1a38ac01b11bd1c4600d937a8dcf006c3f546a180364792346c01b257119ee00d92d4827b006c09e4627803649722ffc01b0bfd00ae00d802a8a6f006c29b4535898218142f187630dce362c46c87108a6319ec264871487d71344a5f43299e92083c7b541f3837e07ca188c1bf23a10bde21d91d485af1a6c7f342c582560b12160c04128b9066e2be819a857f1994a47414f85d6053a0b8c5410f3d022e09b808a810f05c404342b78d42566a113c38110c5033e00d825f004e033a02fc51500bd05fe171817e83eb1d84ab541f38eca4f220f2c4c52b010766a3087c883870dc477640e186263e6a012c4d52bf9008606a95b88033074400c871703b10066070891703b200941f58021039a073c00c864507c6024caf140e1838625640ec402583b2070c0e681d112ae070c0708531004a0eb49f281d9044e009c4a3894b27962534270863f051d07660ec80db044e009c0e981cd039e07440f281f5056e088c867910f20a607b40f9828b2cce228c49a911b0a82163c95980ef1d590ade0fa81d90502089c01381d3039e245c0f682d683eb07d40ec8281044e009c0e68527039e14b40e8893f1246088c86788d320a507660ec81e5844e009c0e981cf126225b40fa82bf12e907660fa81c301c2009c1609675044e079416082b7004e070c0ec891d0fee43cc0ce41d9844e03840e1802703a6073c145944f21a6206c0f688891996076215bc0e1038659d4113802703a6073c49481ed056e25a2160c227004e074c0e788ef03ea23cc47a82bf83da0ada113c1d303a2070c9b58925044e25040fa894e844f07440e182bf039a09742f88226857f074c0e881c326d60a142938531050225042fc8310851f06540c99253119e4e643994227804e074c0e881c326d623dc4be892503ea25bc3fb966712fd07964b887951d6225ca0ecceb1125903860ec828f065203820ecc1d9121203840e685270a620744a4295d081c3076407081cd039e03bcaf1890481c3076407081cd039e1f2c48281e52bc5076607081d9057e089c19487cb03ca200c4774227851e089a15fc281044f038411382bf050a0b041f48946857f0afc05b81cd0a4e14c40e895d11e661cac2fc42c183a607440e1936b1282009c29385310bf20bd44a584c31c810afe0e981d103864dac0138925122e088c29a422783b2074c0e881c326d6009c47882c111ed076606d822703b20afc48b82c1004d0afe07087cb004e097c14381e50c8a200a0ecc0e10f96036c27c81c3004e097c29385310a5a0a0c94281d903ca200c99985b30da633fc89a83e10c3507960e180e109f2009c12f8021004a074400c809326960f840a584db01b2576c0dd41d98506089c0ad81bd126202cc0f28cf50ece0afc49a81d91245089e0e881cd05ee09740e981d103864dac17b8925050625f40de81cd039e17640598f4b1e66089ca1b820f1cbe25e41c88f7a85ef036c0e981d103864dac013825f039a250405895d11e660a1c0e981d103864dac31c896112490bd63b894148583088c34641e5804e07340e8886d282506be3fb819c81c307940fa88d101c2074c0e881c326d625bc485815b05020a0c47a88fb12e903860f288d111f2074c0e881c326d6009c0e681cf01c20a0414188f712fa2494a9181ed251e086c82140e183ca009c0e981cf11fa434c14580e10c0e0a3c4b640e183a6073c47e90d301c20bdc17a802703ca234447c84f1062a189c13381af050623aa0d7c7fd0ff606bc16087468c4f079446888f90386009c06086270bb217c414088ed1a4e240247ec1e511a2009c0f682810506241449888ef02b623ee3b588bc91f307040df828111d923ae3b4876b2cce265a468c1e503ea25cc48988d1004e073c7a581ed1259) (q (ReplayFast.packedGroup 6 0x7a422b8455036a0d9c19581b9068e21ac200882b104e20943de88a50f0e52940da832b068e21ac01f8d1100621d3c3ac86dd064a38bcaa28da501ea0472192c1b5065621ac01f853f006213e427784fb09fe1ae497f87b30c9616fc65a8c7b193a3264192811a8b7f06d4195886b006255144b244fd9a0e4ab4aa28d1929ca33ba1a0c3410372194c68881b506e62e0423985bd09fa355a2dec1b50062083c42b44fd9a2206e4018874f0eb2529436e94c71c0d0d0627f81b9072213e4ab041e9836a06e427c84fd06ce07a462f839109f213f42398c8c83d307a41a081b506ce13e427e87a524210d060da832b037213f4688834104c202e49ad814d19e61b042de8621084e2cbc4ba80588b7b13f46484341836a14fc6038367065600c4435840126b216f441141e9836a0d9c2df81b9006213f43ac8bf9012227cc0f48c1f05e20d02340c1ed018d16fe01884fd09fe3012239c1b506561884213886b255a25620dac473036900361b6853d001911ce0dc84f909fe0e34ab041b5836a378a02dc05b03710ee65fd847517f107a60dc8075077216fa0dac1b50c4237cc4a381b900ea00c41dc874f09f213f43ac84ff08e6344436e853d0d7207a43408c9d18f6484445c80910f0e285c3d985bf818623b2239c1b50c4206e401884fd09fe4b2c6eb83910b7e304427c84ff08e60cfc63b439f88e632420dac39f19f606d405c839f1bc64ab46ef84ff03724b2c6eb8455006213e427e8c1d0f4a304423c89008f4b0e440dc41b5873e0ee46e5811109f206d427d88f30f4a37ba479c39f1bc621ac9568ddf01ee06e4018901d294a354a341c64d0d051e963948de6837306e46e447558faa1e1ca8a41b983720bc4018819d0eaa00c427c84fd0f3b11ec2388c1c8eab00c427c84fd0d7f305423a8c108ca3148c2d8462190d618846f98d49084e4d6c717462190d610fc21495651a5d170e01884f909fa24022dfc03117ed12ae2a48978837306e40aa42fb8a561a4215cd3f12d3d07ae310894a83d30d941b984aa80630bec2df80591a2207ac1078541006207a427c84fd1b8a1e946e4803d08560e7c6dd8373065e20943c3860d2d2d07ae01882fb03d61e746a6865f0b7e0d1c0f480590772372ca94839f1abe358c21584fd09fe0ae46af8d571ad6354c1b3894b0a8a00fca2245bf8ca20bea0f5c1eb19850b6e05c8d0a83d707ac70f94e283d70bec01881eb0f3a1b642a882db28c6353216dc2fb05b608342a881eb0db21e74a3189631ae10b6e17d855103d61b643ce82db28c6367a16dc2fb03d61b6416d42fb85f6374a2cfc42706ea3fc2190c4271fe10bee6e480311aa20ad469581eb029a0c8417d968f1b750bee0188d51056a34ac1908cc306ea380c41587a3006235443ce8d9703d61d540da839905f635ca1ccc03300aa083404243218062354415a834685f70b249968399289507a61fe92ad26b61afa018c79d05f600c495695451b4900c6018879d262a366467784fb09fe0f0c6d18f0f076e366a018c2fb03d625ac6e28d2b1ba60c8407b865f1232167c67b954f1b86025c4b58d2b05f6374ca528cc30062197c6888059180e252410a81c70f1a1f84a2b82bb053a005c0f4459f85f6374c2af8755036a0c342cf42fb99ee13ec27e88f320da0bec1a38dc501ee19341908d110a7a301c01b89691b0e072404a85bf0f361e344a48cc3262a40ec6dd83c31ba116fe27d84ff0b7e170c6e88f0f1b8525a64b493151b7525a6aa783b71b8523ce3ce8d9685f7155493e801312e649fc9e3896b262a25dc4798dc5198636ec67b8dbf12d20c8407b84370a92015c197882305f6095c6c348f392d64c546978ce7078641d46a341eb83d636a23cec289037223cc08882ad0f3a529c6e9496186de25c2479c2891a561e944b78d5126da0d1a3d2c3470ca307ac6d484318db20bbe2a88bef0a565a9216dc4f909fa2584306823b965e2cea0f5c23b05b64e6c0f582a51a5507ae11d81eb0aaa49f400b82db0eaa06d40f18257061a55346cb42db847607ac6e982b326da34aa0f5c347056607ac02c8dd283d70d1c1598dd304760d1c15281eb05be365c2af875903720b6c3aa81b50cbe0a7414d80170f4908ee4be82df03721d6411d81eb05b6261211dc97d05be01642a8843112fa0b7c3aa81b90e9e06d43ac86512b3e0b6416d865f28c654bc479853705de08ec18649858ca2054a4bec97d1aa125fe021812692fb0ac46e9465185be1f8c3288d5092f74ddc1034979855a43ba4bbc977007e00d465d49779a5e00c466344319aa210c4695497389fa13fc4b949758416557a4b9c57506c525c622a894b29da52ea4b7ce131ba525b62bb85b292d74db470f47b3980e1eca4b4ccc306d636fa255c4ab09fa13fc6f18dd706f23acc663494b88aa4ad235fc4fb09fa1afc836894b1a71259e2c78593149125966e994b11b2d258e322936292c313e427e860d164d257e54c8a9508ea2a724acc0b91a0d255e06186050bca22ca4a9c4771919254623a8ca4929f221c92f8e32929b0a0c1fb494b9c5e0ad46af46bf8d7e352468e82ab1a511afe35f8da5055235ba426c52f0a4617e21dcc94f109a25344a5838b077213e427f83f0929721344a5894f877633da426cfb51099252e4a5894d9bb60f04681494b877213e427f83f103720e346818cdf0171) (ReplayFast.packedGroup 6 0x3cac10c820b21cd2e6673b8fd3041a3efa2ebc7510bad2e365c68b9d174611c45cc4b9d9ee611b45ce4b8d972a2e345c84f939db20db47674f81a5b6264a763d07922f6086c7634f75842e082c7514f7388f62e3623a8b8c9edb2dcc5ca847f172107a6294852f0d6607a27abc45b1add1b4e3ba86330da6169a7aac4c72a593cae86b820f22cd3ca600c8193032a010c4014f2384923ab2790d48114853c0e08e93789ddf107c9b84eed860604241504eb39ece41c412491129ceb0c340b7899b061139b688c8f7904924232341cf6f1efe3dd43418f329c7b05d44be44c9899613245254e39899e131c5214a078a5e281a331c6632c6614da717c03f1e2d0ca61948f309c4701bc09d83629c3f08548674e1ba08a3a42187c30f1e95384e28f938c9c0f10fc6e5c2b110ad17fe2ff813d1b9537ae6f58f729be707440a480fd009606d403980a1005537be10e8217211d12ae25591c09bd70ef48c344aba31e4014255912e9bcf43a476d82152379378e8b4824d2225377e27288d309d9376e8b48f67078645726ebd0bd043a3a4a6e9cf6d1ba609348284dd39e62092c7aa4dd1848214841994dcb8ae61aca6e4c76f0e5937160ce913317ed370e0db81529b7f012cafd4209a58a4c5c1044dbb88be06e26d9c0a1048536a62a785f89b4b11cc9694da38ece1b2a657c7690ec232ba6cfc5490a9a540c8654d9b8b7e1a42431cd29206d08262bb82088baf175c4314d998d461b726cbc1051335362e3c887068f67155c3d986929b0f1de43de4d858b7e51626bbc03106c535ce2e193349ae316fc9894d11869a34426b7c03106c135ae01180d88c1b16fc348851f0d650476306811c9ac701b41004d5fa9261aca355c6ab0371356e840905b055a3ef26abc1e103c60054aad44fd8eda13f2677c1e103c6004c6774d5385b6081a09fd2bb027d1ab6a1686ad0a6d26567f689952b3243026a8c52f0485242e4858f8106da3e2a485c373121535362258fac91bb23740424a078a4617f24ffca1f13e228744ff815f140d352621a844b1f49351e08393349a833c7c79584331e4534f680990229a733c7c79483b51e4134be64e8ca509a22a72695c44b0892476a694c441088610f48f3470188b60d7a355c6af0d5614da256c70102ea12b2693c5d10371348e3b3876918d1347636886d7037134662e585369a2b42647e484472175344667f83f69a1756fc4f84d07868e1a52661cf7b19863dba4c4c06f131133de8ae837322c51aee67b86bb237e1af48d846bb8d761b048da4d039a0646341b691849a070d9c1b9919699f749848e28ee506d23bba4d2c0b7016a269267bd16b22ce1ae48b14cf38f221d742fe4cef8a3e081a673c57f2709337e2208e0b261620ac00487a31145332e15794c0998f45ac15a8ff499870ddc72f459d9c061ae42ce8824852f0a5c29b4cbb8e4616fa65ac3df07ed32ce2ac85f892731ae421f89391c0532662df85369923052c0da4c7b856a3dfa60ec2b32125301e40181b4980b04040154bff8c4e054a053c0a700552fee2a5803d20612e062ff846496eb58fc2404b2f90ea12021dcc3b903392a56051809f09f125de34d897693f70ad48da499b868e0a721d8c4a70761225e3198896876317441d844a5894a58d216bc2d713850c16182824293330c1412249978df205e22d3c5a703710ee61dc847f08ee30724cacfed056a0aa48aa4993ab2e2dec5ba847516ed264618e805d2ad905ce0b9816f005516763c3859c931311849a749859daa0dac8ca497d81460eba4bcc6b52afa11ec264923485af2d645a582d7169d25de0f682e5252525d609c81b492e73abcae048f1a76223c47df43898c6e153c1c449718872120a4b7c77109b6143a4b5d37d101205424b4c13b02a52596067827492c709a4052495987a6034a036c06d00d206d24a4c10d0cd255024a3c53d24d124661c889018c8a42a235bc54d0d6d23cea24841e811311a404493d890d702840da47eb856a5752373c6e72429196e2ab95272d22196432d863d0bed1ef635286e08b570e1c2344031806216aa22dc03108b518f6018863c8f6700c465947a5806258ba3c8c03120c903ee01880fa8ebb00c489a401b8062006a3acc0311c711d3e018968a8e2f00c43c846cf8062573a331c0312c51194e0188d408c9700c4b09462180621faa2e1c0312c5516fe0189624841300c410445bd80624f0227fc0312c2113f6018905e89f700c46f544f980624a6a277c0311ab511ce0188db288af00c498643478062198a1a0c03128d9041e0188106864b00c438b42db80624cf2130c03125ed08ee01886ce83d300c496041bb8062499207ec03101f906e6018875c836b00c40dd411d84762c9a08dc15b0dd2510202dc0310b560d7a02cc7772c9500c6018836500b500c602c81b5037200c402d83911a2214fc08d8e231e060b6a08dc05926b634f40da92ad2a8a38f42558d9e80b301640da834106ce06e41c885c281731914a374059868207a422a805904c202e49f04059836a0d041b381e908aa047423980591a22100441388a509fa046caa28dd3036a0d042008827114a14fc01886b912c9046e0da8d1106821004413887510561f6c01f836703d2115408e80590a7e00c47178d5f0d724bfc86e864b254a122c837811a80b3344495680590b7a357a08ecd110682)))) (q (q (ReplayFast.packedGroup 6 0x2b142f18ac8a50b1ca42fd5283816e02d44d35117936a02c452047078ba61c1a108c7cb04214366082829c9fdb1ab47f686f50df24d0a868c04b09f5084610890a59f2e4cdc2fd4211a66e055c9ce93a9262e218410896670d1e04747ed8ab320c7418c8b1505b8c1a06e2820ce2307253e06ad78ab89d1326241ef4dd7958e2ad41718ab29ba704747ed4b6996262bcc1718ae0912b0d54039465795ce067423a8aea8423599c44a821102ae4b140aa8f970cae3d24a2d851f1ba6508c5b44dd3a66e27d25b4cdd71ba63e0232bc8950cae055a44ac2110131195e9ce8e7a8423055c9628155026e225432b8dd704224c2447446578cae589c43f4895acce4b6c44a8b8c92c30b9c1708b68912b055c44a939d258a055409b8f971cf63d24474945b0a5232cc6e94895871622540ab865702aa04dc96296271ee522560aa8137258a589c0ab86570c8a194409a92db053a0e145f7933b112a1afc0eb90411d12258482d46bf8d7e0672304c6190e6a035c304505981824e1a81ac4730a6d21fe43f90d89ed7519c9bc4ec79cd6185c13a4ea3816e02d44ce4211a1a208447638ea29e0f18646f74211842608447834ec7843a08448814e939eee46cc12691169baf3b1c6eb8219250539667498371214937be06b82749bc7378c72c821d04223d3a6e9cdef1ba53d2613490349cbb06e422d86b292473d144919058810300d40404de39ed6397410a8f48965f378c7b34685904e1ae4597467f8d0a144c33f48918bca1d8c4485283842e3c1a83bc557109a1a42839c8c11b51347e68f80c327693dd613695589cb74edcb0e487f9eea21fa6f7cdef1cb52586839896120ed49a694b879708c611942bf945aa1af083486b52658aea16ca43fc87f1d254986084830ca0c7418c8454cc7998e41c292ec105053d456e7b39071049e45a28a8c5e722b51d3e3a782a10a46571a8a4d381032942ee07a80f7229142861549124a053454481682a92175261e136825c921f40a44c3843d121d0b6616c8862a12f10e421d90a09fcf574c8de45f78a5e17da7eacfd5212d237e46f95c09fb746ccaf38f769fab3f6c7f38fd4a12f579484b4fc78852110c7e35039a4ba48bc2159038a4bb10a4221902a9faf10a42218fd69fab3f547ed50b7804a2a627e4d0b71f9210dc8604fe7abf2581a2bcd08d21ca083c8db42b7856e15e47f3516d8bda45b287ad2552321428687a91eb041e428292ac43f08524622921cfbf0882420a91ecf1f03bd48c613a86192b694896b3484e6a0131ddc3b8868e9a7b2ae45bd859116f134e669c8d3d077a0f0c80443a98a5e0ea28fecdf70a5e5a6a252c4a520253606ad98105821204140da4a2b833a1a1c570859117f91a1e2ca8a2a8b9b17342e8826111811126a148d81089116962ab8687003216943098fe69f4b1dcc7d251e58de216fa693c5cd1a4d4756969877323a31c74239441d892e10720fac8c5116a07d28e5d095211d1626b4b85410b114716b48966a9a3b174c2e78d1ca32b0ad4a6346638a3e543a315c62b0cc53c7e0208f1ea327446490a4d81a8523604223923ca30f0f4ca7b90f6a2f759a43c942b7856e21b28b6c5f31fcd456699a9370a2ab569420481b8a287137c0ca513589fe36a2899c2ff2a220a82895c40907bd1abe35793eaa23314a429085b2a05f4774817844b247138be01d8e2e9e3f00e401e8f1ea20305ac80e50ef8f2659a4a8046518a561942216c42d24513f9e3b68fe68bef148c2fb496792ce2ab42ca8a46889347ac22491e2a1cf147cb26509b8a5e5a2284ad12d0552400a79fd0b1228a0aa48104f399e723cfc84d83bb1e693cfe1d983b71e7d3ce679c9095078242ba104d3ed0411337e1ba8cde92730ddc49c459d86e616722d3c7750b4d43761b792aea19f135cac850cd886a5912298c7650a61204600c8810a13b179c9ae5047899e411a3c7c57d0f1d34ae2218d2a8dcf171c373429580920a52657c767195d3bb60df92de93171dcc4c545ad8ed216b237ec04128fd066e3338eec80df01bc0cd40878dfa021a840c4970a420ebc0118523084117be2f785eb003214da83fc57f0371004618f8010a0f31d9ca3e506581de3e6a806c76727753f7626795349a531d84b4945c5821658da27fc5c509fd2aae2698aaa846f2a7c8238a9882df05bc11b42d988720b62431c8631a523f72431d1db23c2112480642d9887e218a09ec2d92b3e04f282fc0190e5606327c1cf83247508de00c8237061938f671e81b492a7254c64e505180320322823c4d509b2327a822cfff21160aa48945037aa863cf2818c73311a6139214bc7610ce61b1211bc237052e0c2a7f6cfed26393c1691890bb23fa5424782502391a605e2732d0231cca0ed4737502387860edc77d501d814209121cfc47908fe0e7a324c64917ed404e08380fa9fdf207409d92cb02a91c462f7876f0e2219eca1646ad8d5a06e27f6c7510d593f9e3518d990e3a06e27f1c0a3075501b603682049fc33d545c84d8b82da362a7dec1ed16953db62df8bee96ef3db47de8b7708fa2e8a7dec47908f62dea7dad2b71cf53e9637c81b89f3757c4b4c9103041a42f26c5d63502d6362a7b9cf73042e08448214f739d16082c74f4f2b9e563dcc84782171db13dce10c821d1d153cae8b3907104363b125cecb9d20e2410c109908e973b) (ReplayFast.packedGroup 6 0xfdc00c8393069e0d34af683d310da170c8568579134e34bc08e879d0cd702cc0664613803209642f9872109be1d74a1783dd0c26470c367866aa45b153c932521f831606d230dc7210eba116c30d52179786282c62c87f7186545de4da8b1114822c4c8058acc8ae715cc3ae4b17964a2b445948b1727f64b5c4924dbba68612646dd9176a41f1d9c4bb50fb9de6083487d520b8a1a1e5c2f6872109c2265c277827904e209bc67583df07e942b685690f52b6d42b676190ad23cf10fc21383b7241d42b676183b7241610cc90b40a786a20f6c1e980a69ddf42b421f8eef1e8947762399332a3af067453c89f1175e402c60b51c9a10644941559190a38f199ca354303836a0c0c92e445995ba2b7c5738ae909761162012ccff0049470e14c87a5053604141ee86f0a2ef170c99d514da8f22d02212c4d509a6292a17bc42505ed12de60d84b7182510be25a8c12885b30542678a78884b10942168445085d10b6212842d23c13c867908b22a16f2a5c85b50f1a6ee23a24c8c74b1321199675795c10cc90bde8a682f723ce109c9165079898e135453e466586120c1c3329518a09f16443124fed8b224b32729c4bb09aa2a9a57ac59120f11d4e48783f68e5f3c1c1fb434f869e0e4a252d2b70406358c2bd857f036206cc252846a804b09dc18b82810112006412d85d92cce00940ce909705d639343a985f30e5e1d4437a867b0df2262c57a904f256e0e4c1fd4af58b6e15d41a98e530d7e45324c5c4c70976308a3a9cf591b16413a012d66704ee0c5c14080890032096c1758af50be617b4397898b0ea61bd437c829b11e225546978fed268610944a9802525f64ddc1004025829200641fb8021004a269c688c19302d21caa1a7c34f07ed2bd617585d921363d646c590c915ea34bc827811d20ae34441c94af5abc62bd2864c695053a04d40a8502fa05e570284cc195264e53a2260c4c1098e30aa726cbe7182a2ebc5728c1713e207b43b58e4ca12f418474d504fa09e3e6a15ccc2713f229fc61782b917e5362e1018d63040215ec2bf852b2636362c95f504fa12e3a526cec6951b2e054257acb2716462bd45948d9d02be269c9938afe92a7254c908502f9d5e4b3a815c2031ac6066c16d4e9b95da2bac4d88acb0c0e45da251c10b09451d3e74d90c9042a413a044c74f0112155c804850f2a521ca4a8550118da233fc3c88eba86bb27e453f8c2f17e606f41ae4b1f8166038a3a7d011029a022412c825b05020c5c13b82eb2cce42a467f929d294640ac4788b1f2646486c3a7502b94560674542902f08fa3ce65f28bfd15c22eb43fb89ee963f0fd447892bb1e724dc44b78721263e56dc58f8e750f492c7ea30902b16162c9c23b8b1ea0573c34afb95f5056a407e78e83b71ff540460a6808f011a2044048814b0112006412c825b062e09dc175966719fe0f841c38f9911e2067480885f30bda136c3158a8526e2106c3788a22a02320447cc88f11fd640aa7cccf390e423e1e7c3829b0de21e927c3c30d1cea06cc37890d89e73426c2758eaf05351d3e3a793891d5e13aa777c3b7216938f65768aeb13622b2c48b8a3a9a9b13fc90a4d2fa36a44a4155908a811303bc04449918ea21d5c356497d8b9225f2044c08906ca0fea4a9c39f12a50226175808912e703bc1fd490f9e0e1e5c39a44ad87ee243c39a4089829a0222217c42f23a503c64b994d0811309dca518317072203bc1c3801905e2052c047808d07ee12b448780f12992155c04484498d7e3e62078c01904ee20441fb890f04b6091c22484e52bc21c840ba85f30bda06d4257862b07ba1afc6b980f10af234bc8ee90f1238642647c391c90a822642697cd4d076e407c2259216889306747cc857920c211ec2248591184d243e2e483d71c7915e65d78a79182e305448b89f0895b0c5c13b881107ee006412c825b0af217cc2f6862b1a5e532434894630a5616fc32e83d51e7212b47cc9095023a243c10789a7004a4392697c8f11a5e1cbc4c58667053534be95d801909ca1c8475781750f4a0f54257457984b6091ca8695e111e204fc2bc4a85975e2b9460b8be70fee27c22bcc8f11dde404408e89512bee15e43398d2e934f2a7454d8a8514d6269c3fb8a42a057306c5d78a79182e11744f84c9388b614da4a8cc9312a2327a808cfff211646d43f5918a9f1f0edc1e1921e932f080c16d86fb040608046b182db003a007c4cb4a039406475c815843320213e16a1595eb238e0dc48f5430581420c126a4d469283e06726a0cd411a923e147c752b983663d5a95ac4d714894ace4e680b314b949ae7ce83b51f15460621f8f7e925b07044965117a22e2ae21f9c28507e5375e060945e934b19ec3964961806206d402d80d1005521ae04e886a91b7375c4b0819d05ca2d2a329c1010ca50d7605988da86b70d6c1ae85292a61146e4d2851aa2af0f5c0da470786021c1a271d66909c5169e3ba80190b4e194a792c14322ad35366a68f24a2af0354ade45ef99761c7422d85ee8b5351ac75785a8a1bf148c93540c7a766031c3fe83bd22ad3b2e76590df042a4602956c19d08e22b9a511c5c30835285e2df953a8f3b285c3ce8a2308e228b294dd1b5231610cc8d34985930a462a3cec47b08da2892254c4e51ae612a235fc19d0f3a1afa94cc80902ad4a4e2c98ba6a51f)) (q (ReplayFast.packedGroup 6 0x1a2c0918125033a198c2ec801904b20c6413b874b0e923d6484b946b29d205041018e7b011a3ca401583f701a21c5a1aec019248a0ae4a7481010d2a04940b58975061b23bc1fb4309803a081a15cccc713e630747df42b782de07ce99b802522da59e4aff8150834f023c046802a82df096c12c8459056e1564184909b0bea571c0b7916d062e45e48bb88f104ee06742ec900b05be15e40ce81f305722bd4692416f856e156418485f50b8e571c0d38f592136198c12d827708b255541868e3d248a05bc1c6814e861b0e3465a93971cf50c2622c862b266d0ade12d825904ee11642ec80252082426c1868309056e0d744c78eaf0d2a13a440c906d05ee2b444db8b25122e290a1aed4e9248a38f2184c30d20823d6484d8663004a096c12c827708b2176418c874b0e923ed49f5932f0d2a0c24922835d033a15e4805435da9d249141ae430da082426c331802504b6096413b845906ca0c643a58749061a055c0a98075036e497468a430d931e0c340d9934921b24fac997435d833a402c0f9842d06ba1644b3e4d1591e213b468a5041804a4cda7dacfb507253f461c283de9a2b091c2168fd105b234527e8ca79182a305c8a789f09f33133c8a7457988f615e24f9c2af0562401a0b7c29d02de0a6a1b1c39307c20d8a22cc4592136198c3e58cff16ba00948b68559071a524c3598f108be741040aa44598ee21f2c67f896f004a45b41f0838d0be6009493b80130e42477412d825904ee1764175931b2926354c7cc8fd1060e06748eb8459019a3e6c23889f288b34ab422c51ad809213ea315d0750c5541e608282988c570bac13b82590ee617b48b68019004a15647e890790276524c1c1862aa0f3265c1c590789fa323c4aff8fd1238541e62ec819d201638f4aff8f9b20f203321e3c0c3078d4676a1f8462a3174fa40125127837a02cc45950b9a24e469415590869fa34c6c9944fc79f8e42e42158fd0a2ef45dc14d51798b8e20b473a9177859a1e424fdcfff13f6422a8b6d5550049455e032960c996b32d41fd51298856110c8d650f98d7214f487c510d870236da87fc18f249e01ca87dd60b1e1532d61c08cb49a07340cab7918aa1eb005c862d5410a564a521aeca7f185e13641ae50b79fee0ad48c84f5780ce0e1c6c94d1590c63d5c68a50ad98ae164462c4be98d362fa24f6c3010ca507ce4fb89fd134607cc4f6493192620a6a333c2990cce0c3260fc475183d394e38e8da48c971c74391864a8043394c3138020a0f311d44f94e9b816605fa57ac19d15ea09dc74d44c989923c8282fd05f236910b683c842c9a232d0c59d84d11491063e00c8d11031d253e0598a388a07253c281505f9ffe0ab4894500b833a2ec453e8c27201627da363c7690d8d40f652480b3137d403e92a919c8c2756dc30986b91ef644dc8c64d6ba57e13ec6b581269b77170c6dd4f57a05a1fac91a46138c26464279cc193264e4072788c50d0f2217d2739c035007e39ca786caf50a153bbeac193509d57177c82f84ec9ca71cac4824a97952e394c85b4ea583660632726c3db072529ee04f86e293e729ec05989f286070b2c16683032c6a06d2305c69b0c15388e78a820d2219362e10d820f1d5535368478cafa1161ae48494ca984024cb49bb4c439e1a492c8e483b70c260aac8934b179e22431410691088caf195c74d4afd995e1d943b58cb091df034447744e18e9a45e215bca4513762ce456a900b167502263a5900e804b00942708089238a1b5c36c80190e525814344916c8113009427086d9011247141c98557003217b415b4af39886311434f8caa950b3a947874a2388fa11bc65444e1804a0c8c67f80250aae1a44328868f0bda0224140827719760fecaf6839286471ca4a86406f8c0e1814567402581120c8c037802509c2288c8c995ae944700642f985ed0e4e366435188970eb91386191806f011216dcad74323acce09dc18b828100de0bac044825904b617642db8a230646426c6c590c92bc62bcc58a8b1322ee057cabf8afc86470bac037828104ee288c01283f507f60c5c044825904b617642f6920b09c2136c542917706460f543ce81491b2e23c2191c323242e315a542d02f11e2040c87f81d901f5288e79c819c90db2f943fb8ae08f3b33ac8ab461b95ca30445d78c17241e2f9a24dc2bf25723d5c24d86ce80df09dc0374573a43e05421a7d1e71d850c8e81e90f51d86109c77783b721f5021e043829880df0d3c17580250112096c1f7850d07c201bc26e8eb11e1e3534331909b280e0e4cb33833d0406367471181511b7615cc19195e3162d15ce0ce90ad150901beb33802500de153c999925b0ae63d62037c2eb04b200941a783ef07c214347cc80890032096c2ec8393067a4adc03786632136501c2758e231d5e054495f8dbb06c61e7430d85c919d6444404f88608c370c8c30d479d93fe269c3358b16864734bc19190f51a5d186e85691d680df17cc2f687212bda186c22d86ad00de4b1c1b14323887e0c8c925461386463dfa1a7d667004a0c5c1a793331a9a1c84239434f81120d3c140802507ee0e4c1ec83db07a60d3430995e10292487a309c2eb050200941fb831704b2096c2ec84df285e184c51191c3215a3934478814924a10d3e175831705020094044825904b613b42728721132e3abc8e191dd0bda) (q (ReplayFast.packedGroup 6 0x3f6cae886bf11e215743479277267255ea254c4e509da24d47328cb30ab2185c39385c9095139969848fdb2ba21afc11e88f1002a49d26d1cb8d1e09020602a8080983b399460e4c67a6ce368a546cc670b223192253d58d0ce22bc2051c3df0146129cb1a499989a24392050c0a12c6a174c4cc496792ce29045468591151516ce80e825c8a5b14b429385b2937326e4af490ac83332dcc55e819917213d56abe922316bd1fd614c829b002e437a129c7190fea094a6cfcd9f25d92236af1888c839f073c038802a866f157419b4c0581460eb2587cc051fc1129e25383ae83332d1c5b18199172922365708b0b16262c3c4468a409ae7351c3788d729afb2ae46be8ab285f7147c17d4f3d89da032a792cfe920453c3e14290769aa3028417f8d5124b934f632f8108820b041469e4f0d855a46fa771c2eb1cff4cbc5fcc74b06312f9617f907892ef06745158be517f22b845d683b912ed263e4c78ab29a47428484149779a4625da32bc6571cfd307e60f819c8103020401a92e69cc33b8c6f983b89ca7055c9b692ef0a3e17ca69ed0d90de2266a635cb0f1cc231aa366ce531a7a1b349494f03893e3f8a6f5cdeb2345387e70f8eac9dd73baca7c4effa55647a2775d26b1d7b0ef475e4ee59ef646f476fc3c323193b06145804c9d7b3e3c8e64db79b6e41ea73cc6c111c937ce73c8df28cfb14f433e4e8f8a8214f429d90ca9cff2a0c2678c2a9cf339fc74b836f1d1d37ce87d8df31cf242f26f9cdf305563af41b8913883370a14175827b062e066a75bd2691e493a5e7608f149d1f429c90382ab227939fe1b683791be63adc1558ef09cf30aac8a9419b8f7a066c7c34e618b2a164463446678cce432272cd5d11e92578a729cac70d9a2ae2720cb110bc62c5271ec5592c1d37ce72c837906da3a3a6f7d0c90de2365a33ec6b90cf9047e08f8def06de3c5473f8eff1d2d047e1b683791dd6047c73147bd836a04143de4459a1b2561422c4defa40e47e480d88bb214d36de861820b220d1c2e7c9837906de465a30fc61f0e1535de4de85e31381043e0db810f11dd357e06e8fe310c13466af1898e9a2b092c7ad4cc7a57a0b34b344c93a32244941568ff698ff190c6934ab7956e3dea60ecee51dbe0ef4730413f9b6e04fa60acd2f0d2a27ea5abcfd3055a434a5a6cb51168a2d5c7208b4c980b3d542698ba495fb1e44649472f85e21cba57ac3ed0bf52ade72f82151e952a5e5b18b95172e2d4c0af8b6c94072d4c7ea8ab292fb02c455747039cf21c0c501472f828218fc54b8ab712fa1ca467f82eb0e5d2136af18f028e5f05042ab863f050e2bd4426872e95eb155c17d472f92f61c4c3974ab78c7e0ada274c19d0d7e13a254bc63f13e705042fd498f956e2b2455a815f158d262e830819c92fb4754b4044e989d22b924abcab1156e2aec7208ac0927b3eb47b182ab1e79241627884f509ee31fa264c4c9256a2cf247cc08d12091a36101857b260e41fa32bc4cd09b229f22f6c5ed182a134c61545ed898e133460d45a59cee400c10d8fbe828323e41418317004a05042d293990ab209dc12d92772a1a004c02387290bda394c0ca8cff2a1a1ca4a3185d900321a44346852b0cba32ec102919d0cae2a5c98d92868caf3a5432b811d205116963689011238a1e442d283f6927746d48d384371ffd23e60a082832cce4cdca8641418c7e599c0a048c788f611c455144c1a03e3fda25bc4c1096d20663b18956902310ac49e45a9a4b216a23dec0a122651d7e1c391868ea7140457e47218eee1ef2139c5cf04e50ec605183b08e2f074c602471383a23462335c14d1be518363a5860c8c5706f49d645d78eae175a309c0190e25048638481208a070ac48ae44b7896e3052277c2b90d2a4912230c8030325116614e9261053511260808695238e0a620b7c79302dd0f6605989c6878f11840da434f87ee1cd414342b7828217ec42682b708b240948399555266e053417583930d2a1e5c1ec934b07c210bc25893431e1e310c22495b72bc62b9451d89b115c62ba4751834f078d112655989c30cd6293a1ecc1410bf64cdc1758459029a41cc3b9955507261e5c143884d07b20fdc2778721069a0f4c22444ef8282213422c86950292409415b90e70bf60e4c1fb834d0c32393478386b3036a1d740508955118e23e454b4459856e05042fd90730a06067499b877305d60a1c22c934b07c210bc39086130ab257fc6598e6b26364fbc27786148c273c3c30944ada6360e4ca498d7688b311642ac85f91cd617243a94459a0e64f9c42684ad0296023c04684588af31d7c60144ad833a0e4ca4987970d7e3e6c256450382824f9c42685fb11e20ae41758287021209ac86c44e9982a29e460b81bf0ed23c32256ca3b15d62acc4d88ae51d4613543b485031a8202ec6a3445980320e1c25643d987260fdc1ec834d1cb9042614e829b02124ca2217c77109b624ea216c0b5134509ce139958486a3262c2178c14856f0adcaaa81410bf63ac400c9073050e4cdc0a4814d072618841a883f6861353a434a813906810ade7529679068205040c68169118e17ec8a1897d1d620a1c99b82eb0ea505be787931f0c320c246f7414182de0adc331909b028200948b685590bea0bac8a4877f0f2257fc6af435d811a20420a0c25b0f9605bc15b909b06ba) (ReplayFast.packedGroup 6 0x267e6be876714ae35e452e861d0efe36cc045899f0c5222ac458883d10b20dfc52983e114aa4f441cb8a5b12de294418c437f865a11f41bf4db380ea022c4cf8dd31c3e36cc1088a5194c60b7c52f8d7914ba28dc1f08a550c0a0bac1788a5114c2293c34d85910c45387e6e98a5f1af2297403a808b133e1dc451b807f14a6143c1f084db0422295452d80c30c0a0e5c1e78853114e40341788a609bdf0e5c9e84dd39af22974045899f07da36ca6bcd6671af229826d9ca5300fe28da6d1c81d14b135f62c88a369af3022c4cf81c11af2297c3be8d7d14c60c6416f82eb14a221f452b4d79811635e45318d7d946e293c173933705d6294434d881714ad35e64cf84cd0eca07042848887115a178c51b904f1ae7599c5304d518b9244fa68ecd1d0ed63f0a68ecb390ece2cea66bc4e3037132c67b58fda942f2d147de8ab291ff08ec50b44ff89fe23fa63dcf1f1c5d2dae9198b6b2b0e477a264c4c91e412df61ff8eb915cd2dae1e083bf1f55288e2ba83850825254e083969c873f254c908839f14452d8601c924696ab00cca7f48f383a2189c1218241019e0d02078c8f301e128261348c0c8127005c00f80928e2318bc388498980c203624bbceb115e9043e0d9810e909b05048c542d185a2080a3dcd5550e5d1d7672f8f231d151c1e31f80248d4706f405981808a5b14b41b683791de119268a8928e8be7379c55b824d1c3e446a2d9cc1d043642ca296d20706de3c52293c5931961138e2e9824089531ee476d43619e3a31ec79943519ffe3ddc0be91ae852b4ce49124279859635440da41cf94be13545c941998d4a335a0c7cb4f16fa2d840af8b6a83130d1c38381b8820b0f0c76d40ed88be15f433086b2812316dc88c852d0a9e45f48c986a30eb9022e142808b0122599c2db40d3982e178c60d40c98ca22fba048c08b07160f9404880d3050a0a04108913501da03240da85731ae5032606981492cf1022e07780c916aa20245aa80c9031e09e407681890116055496d83611312041417d418981a60494091814906a206d40b4816d039e52ac9cd82f101a60d040da819905be1a3c75882eb04f61d6478795d128624c740c44279831e2d5425480d3024604940a4835121fe0bc417d827b05d6080a0ccc285004a09742d985210a5e3474348418f895203240698b55024a048c14a80ed050a05241a88341036a05a40b6818f039e138c13c82eb05e209ec67f831728961d6429383590be60bdc0cc93792bc6415a2f9d3430de203ea293c0c90d9e578c17b8ae520ae34ba13cc0d3029203b413c44e3a5de4c3c29084a5a746233a14acb5501da12a496280c901a60494091814906a206d40b6829521fe0d0416f944b094a207436782f72b621922252c0c9050a09ec67f8317094a39844bb92111a5d09e61a0828504f2009412e9501119d0a560a480d321fe0d04142939d25de4c3c13c8523052a4d0c17b89b91dc90d56a3284e2852b0a549ba81e686a3414490f4135a1762822064c0c907ca2d541a886df273217cc1c9851f0a5615f409a435185e2032625480d316aa048c092814907de036c1aa9315070255549d093990a42148c29380c9068206d490f830902da43fc21092690b6636ccae88b8d1b4634bc1a845b384f216ca1aac0d316aa048c092814907ca0fbc16f83931af24e740768341036a487c0b4818f039e0d54175827b03121d644264d7981a60524142802501da06d490f8d73a5c6233a5aace8501a51abe39f86c485ab0b543579372911b11c45aa46e3ab0a3afc3ac40d381de034a274c6fb0ee21cb2069c0d309530a0410841358dbe4054349411f92061c7c11d4105a02a59fa069c0d32d1e03bc069813505024c54b318335066625ac40493e9002a147c2908523036206dc09d8139277e35bc6a3827b21920904ae88d7d20ca041408f8b4e826b034c09a80ed21a104d617882eb07ca0fbc14080d3262a0b7c142949302a24c6c09a813704f60c5c1008def031239942548cb31e1e17ec044879083131b8c2744105831235e410d821527fa1d3a069c0ef01a6041414290a8820b034c14080ed111a0fa467f95af04f60c5c1758285020a0bc46e98d7302924afc0da82011e06578c6f58ae11e1e310a6b9c2852926054498d81351ac635ccaf18b0b1572290405b934c9ba74e7461093e71eb5223607680d3050256bc13d82f105d60a146e98eab02924afc0da820102b22232755d49302a225dc908813513f656cc8224dd3a73a30840f081e3181a524c98d80170a46199c6a3897724224dc44dc9392940752642e295368c3726e44b381151455034e142828101a644d42c183e507de49fc07682eb05e209ec18b8651118204145f7861b02924afc27d80fd036a005479283ad1d56233a30dd49311e2351c0ce86bf26e2186a371cb8d20c9066e72c8dd281a70f941f7828105be3d8c0698149257e03b427d81b5002a0bac178827b11d2066c7ac94670dc63c3c50195e326f2310c4c54f5984f63e1c0528f590eb13e1e7b182eb11d20bc416f95d11407578c274cab3157a2ad456195a7158d034e14083e51ec60e4c1f782df050a524c0a893ef095a034c09a81390a560a746a382f105f64dc447884e91406179c60b4f63a73a078c28f84ac9eb70a147728feb13713d660bb91d89e0b0eb46f545638032158c4d24e65a612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c41c43a5865631ea068c0d107491dbe2ae8d9a88c3006423045ef8ede17ba4d2c019134926b604589ac9117293457a47bf834622f21e7c1c101ca1da49d34397818605741cb86a30f7e214c43c83cf0e82222a573c86b04812b865598abf158e1a645638ac3102e2af256fc04b24cd293e751833f016626b2504c7670ec631ca498c259123f146cb07491d804a17ea233c46708ca15f41af491b81662a9244bd4a91c651f3e0ce82e517d51ed612b8a088f0b0f4c87b4777843a39e22e6cc7f0b991dd610d8d728ea3085c5aa473f8a3617e2387c26104211bb613e82eb29451a1e2a0837714a919e62ac94d4810f4aec49893f9010d192e2e484971bee473c011842101f6148c393863b299d17ae02b87852989170e1418ab88b673bbc5fb417380e605ca2d0c39318b1063e0c78b7a8b1b4c9c13b82448b0f45ac8b2870f22d1138e527828685231bb4148943a89bf155c2f5864a894f04fc20f449581160fd2235d357034f00640c6921b034e4c6a02cc05915c11136066904b0b663af2224c09d04e6138c130432580320c943e4430782d6112418343c784da15c21cdc3c703710dfe6c0904486070d1c181437ba1d2093c7a5417582ea10820d5c5c91965059601c8135841e162208bc2b9033901f60b9932880f34dc462c405980b20d9403c8aeb15ca0cb47588af115ca134c0bd807d09ba2ba408b96630d1e04d48e9865d02c504d61fe8b7c822f04d48f081fd022d04d65748ae5123a19e4abe877702ca3ae457383ff23a64c54404833326fa3f248a390270a46432409a416582c614bc29185c3112e36620b1c08b0842106c9a180932925045e8f0922906664fa48408f8280fb3ac4a48868f2afa48d203cc3270a0201e41bd83650d6a026203ccae5011626c402c81c10b421414441884f110221e434380790cda129c3b7807d022e2b7c0b2936f15d1045e8a586fb1566372405a85d92ae501f603c858315ca0cb402c85a106ca07f40d591da80f31ad4572832d011626c402c81c10b421414442886906ca11341fe81fd00f22ba4707868f23c101e604589b100b207042d08505110a21a4572832d089a1da4b4380f70d0e05ec48f891b080601e49318ebe80f304442c68587038214144408879110a231403a807900fa055c08b82df0f6a1b1c3e787810e7e0e6c0b1849483572b94196836503fa016404589b10b420704282888510d2220443c8d750a020dec3438769107a19b425384df15d20ffc573813b06fe3f9403a81ab0ae60f6c1be437f867a0dc423592630ea24d54559437b95ca0cb404589b115d601640e085a10a0a220443c888510d220f41b2877506fe0dec19e8d75244e07f47c44d7595ca0ff422684a709be2ba4ae0816528ca2b7a3bac5a106ca2b9419691e3066a07f44048333002e48ac2919593084116862638ae480b30164773819c80b33bc4787877506ca2b946ba846f07ce587c57380591d7220740ec85a12ae2404a787c36515ca35d423787772c3e2b9c0458eb9103a07641fa83db20253bc61b28eb11ae93b9e23e8ae49dcb0a144d880b51d7f0a0c55942d18ea21d2c16d82d09d571d2c166899a9d130e5c9e892d7201939967cb828694c329840124e618ed211fc03f940088c7264423142398046005411c89649c5f151c52a429385520a4a70fc3cd07e9374e1ba85808107015c1b580829b6f0504aef4db380ea08423aac541043620841b887549b4715043aa94b69afb15046bcc21b06e235ce02b8b548e630e2c3984d5f8ac252ca667d5ff0e5d32ee65d8f151dce0dcc7854cbb99760dd41bb9238997747ac1bc91e094c7338c4104a6194b24fa252fc65f061129763a5941886bb023c1ae4a5b81160fea52cc08b0281295e392871f0b7e40d252ac055041a2d52529c2fb0abe3262398c55312d919ee399873105f6157c33d4a4f82820fd2526c3ef028126064e18b4f00fe2aca41cc1b71d111a0e17590d88a37219c2ac808b13021cbc41c863f0ab6155c2a785230bf60fec1fa896f0bb21cbc2fd877301ae186418189430d061c240a6851a8d0723c49b88c1713e229e457293bd17ed146ead7851b24961a0a51bd0eb20860aac86949818116260431f899f8f960fea4c0c63f0116155c2a786df056d242683d90491b6d219e31f883f81160a1a41dd33505ed20e6045863f0ab24294397883919fe0fea41cd3230bf50c0e18190d88c5b148c28f8cce86a306541a8833e8bd71dbc2a8871d0bd618b465d90348e2301144e546c3870e26021f9c6371b510fc6287877b07e90df61f983f080b301643528eb92aba40ca19fcdb314ae35e452e86c314be0fb4529837d14c20cfc3888fe508de5a8452c471190720cfe3618a5f1af229741be8a6107ce29541f68a53067a0cfc6d1437d94ae35e452e86c314be0fb4529847d1b660cb41be9577146d0df61be8a571af229743618a5f07da294c196883f14aa11f4484883b10ce20e419f8a59027654dca4c963312d60ff4258844d0ce2298c4b787111abe3e9a41cc83910a620fc52a86c3133e297a1beca571af229743618a5f07da294c196883f14aa11f46d9833d06fa20e4429899fa7f609f4526483f9af2297436183e714bd1b0e52b8d7914ba267c3028a5507c2294c3a1873b1b66293cb338a610b1e11f41bf8677107e2324361499f933e35ca528d3010e31) (ReplayFast.packedGroup 6 0x98e60b826319412616339918292db17947a3492986f63cb244cd4471719137e00c84de8d571aac4cd46d39ab65a5415589288ccb32fc01994ea86531b4c19444a38cca128a36dc6db0416086488547bd8506267a369c6d3041608647a746dba18e084c82646d39e82084c79646b3a712440444c85290ba61acc0dc46439e323c5c1078f268bfb09c474045b3aa4254ea2d3c4d1037e515496e93ce8983111c260457190d60912084c10926d5115e00a928c8893010c93743c786e63fca17fc303188616ca13cc5cb011605042fe41d184f2115c17f827904da074217fc27908ae04045268449078e1b6c4c283dd05fe05243de44578db6098432986fb03110bfe16582c92a7222620c4c101149a341c3298cc7031109e60808a4d0b4e0b2c13c8317130a115c32888c129d20c0417f81b9036a0f742b845cd9e8a39c41068f5288af18cc4f684568b4f0c5c4b64279859609e4435938304d6173432188c0889318cc2d341d183a21124176808b20f21b4c1434985845e09b4329496d8d2a341c3198650803704e400d49478cda3fa2470c0d100550d6e1e9835a80cf011c03348df887e110480348558c5a49f23aac42710ad1cc684c926e8b4b26142d2836f06ce3b322d2d18506ea3b3a27fc6450e61020e42a8ff701065a3c801408391c23efc42a8ff70116020c8028583128e39dc2d28f1d1c920ef43e984ff1ff61e0c11387551ff2187470f889c89ff1f643d088e11f7e251c73b80330b06169442a8ff7070213fa3aac9471cee23847df88551fee020c80282271ff2237c3aa494790aa51c47fb48e190aa238246fc24f1e39215604188df200913062229006874b473c1ea84db06f9020e0418e772bfe0e9426086798a362352041cf1d01063efc1d293e689ff545c7fc4083805e020c801821b0cf218fc71e8fdf09fe150a400c381066519e67fb86790782400233cc63f0106400c7fb821b074a4a1480385fb0e1224e47ff43a58106400c123825b1e3a3efc1d28e7710421f6441486791fee23341e084c1200218fc2e4864b1d763ff421990068cf3020c801825b1f7e091c1d28e770b4a3c7401c882109ff1f643d095171ff20e049f443a58106400c12d8fbf1e3a57fc31f80ef1fee00940a08ff504323ffc3458373136a02cc52040838c721e0433c8ff709fe096c7df854d074a3c7431c80251fea091c2a78e77042e491c3ec87a1100215dc4b68db7070a036c0418ff8900339dc7fb8fd315ea3ffa27fc6390f0219e427f82108f03599ca3744ff9cee1d7c7fb854f0c7225b4012922d09fe3fe48ea8feb06d62c2c9f38b98815f3dfc849824f238102a605780a926891d6e52380b115890f6694183d9067d1b6626188548b9b09cc66b45438a8209245b044a988aa12a2255c6770d361b1a254d4ef29850b7638f872505b505f632f965a810301540be86b9010105f61bc88a281034cc44a3402d805a4c548c7402da78e3b6c218802d262a4db46cd402d805a02048e0402da6be005c526817d005a4d7c00a9315236615245be91ab1bd60b749264081a6be005c2aa80812a9a5a0c40042dd8b9a37da0bed36d200900b69b69005262a4db49e391b3005a0a240be866d09563b6a0bed1c102fa15540e686d905ba4e3c3ad88c114ad0b7636c86330c863db2016c02d225e4d7c00b855502fa4704040ca4d0cbe2004ad9954d0e4a1c7c0dc82dd1b4900b68d9935f005a005c009931526da4f1c221912f1db6463c7be84a90a86431418d8e0321d2208c0e38055010202a43c080f72356053c95d4e0fa2f64c926e9d19107863dfa4a3c215128d366e8d984aba31e0dd42554d9988ea436a6bac3c31cbd05f67be817d237135ce8a68b149a5715d42aa9280857f0afc9b845438a8615248c74cb38116272c2e285bc8ea71d4c2844c7f90c634ac16c8447246931ee8cb86b923352c368c883c323812a3607783651396340a4a0c55b04b623562e488d48ebf022c397438381de4a743af404d809a3c6a033c06707064a7a470d3151fed237e1e18f1c859f0b3c6b148bbaa7e1fe2403c8a725c2201c470481f8d362d9a357ca8d1619099e30382668cd31d9c40f464f8e6e1aba2d4c56b06da166a00fc01f002e0e1c94f441fa10249dc00a801723f90c2604f88ef07590436080926f29d216a447783088017002c1de8f7a81eb598ca898ee1221a126418b8d52812b03d4327937e801f002c1de83b51f16002c1de93151e81002e2ec8f9d1d7a002c98a90b08017002c7ce85d91d7a151c1279175001e52d4b318ef906ca0e043a8805723e5003e7ce803922ea488415881df0fb21e848ba92131f3a00e4a388ef9128243748f983812531002e7ce85d91d7a51c47ce83c52432176475e8ef9001620249d08149262a0d9428f85392162093c52a90fd00d215cc868400b9f3a176475e8ef920424c54858824f0a8e00bc90993ef26360254b319221088622ec8a0920d0016003c0048c7b10c2107a04ad021262a42c40178365070229548f990fd063a015c08c920d012a448413482d1288e107c79f8c7b01563b2204ac221012a31ec08682c90cd2237a63dd0b1038a40848a28f3f01ea505a62cc50d0e4a13b25bec375219918363ab860c80fb006403e43c78b9e0f1a57ac0351ba520461b7881095d3022cb0d4a4d8eae3aaa3c2c3870f0901a603496389073)) (q (ReplayFast.packedGroup 6 0x3872248c2c51ca257fc6f88e3b06970b147288439084e15c20e1c2c51ca2070c70e834b19c203bc0a086788697124472781c31c3a0d2c6b682c51ca2086c2a68e0529c20e046ca8d171c7637c4124859f078215c6716864b1c8d15362488e4f069635b410d803306ca14aea6e88370f46545a248c1c31c3a0d2c6b68365058a39441c8838b070a18dc9648ce11be2381412380250a9a015c3a88db48387345c1a58d6d06ca0b1472884f500720edc6f895ff07020e2c6708e051c9e086ca6e81c3106e1f6c05a882088c313dc278828507da0f8c0a08b8486970b14728855b04b6235470e8d17076e0d2a20bcdf106d70edc68b435d87224a7a162cd17058a35b41e1834ba62a37c2162c2c51be20f0c68b42ff89ee13d402b836b06890b1668b82c52d1e393a162c24f058a13dc41087d30f0622741de8e05044e3872162cce101de338468b82c5078637c2162cd170072093c2a3838f071a393c1628e1d044e381417f91571b050bfe2b584f709ea083c02e924719c60d2a162c3bd1a2d08ce1f28140846322ec45f422587220fea0f7c08f011a1cac5ff4189a13a2d6c2f48c2e801f003ca7c4077810644a449d406d9de63c041de8e6680b3004c00e88f8804301b4010808b00b20fb475889f3003233fc3e58e8503164c5497781490246049429081b5061237aa036c22506ba0162010c05908d601dc045805907da3ac44f9825d046201641b2808b07da3ac44f98077048e0974091812503de062c05d8225046649dc29c851f00da0bfca5795e324ea30b43c980190f921cac01082f100a21434ad48189058a002c20b83bd1e662d5472f4417a33e42e4a6342ff9db6424452a90e8858b46948e083bd1efd08ce02c807701160fb475889f304ba30b43c98dea846321ac0a487ca844b05343e540bb8032033c11880ba80db09a403641ef824a30b403b808b00b20fb475889f304ba1e4c230924f0326023498b88cf24ee0e04335852104d23ce203bccff00ee049409181ef243e033c045805907da0a1a0f7c077032f05240a3821081ab0d740a840d1911a2d4a03bc46b00b307bc03b8cff09ba0344045805907ce4a741d58dea80b301dc06a805925d608940f7814d19fe13740688eb10116024c143877f05e242a4b5182eb0532065c4a188f126e22d4c51589f101a602d47d9422580ee03540a6938883df0164758967680b30354068870700ee089402280d5029a022c67f938909ba03447588ea504ba0b1429785cf0466174c0b182ff05e254149b8802703de26e41758683239627fc02c819d17ce1fdc60b41ef81a201dc06a814d19fe1374162852f02c63ac4112804504ba08cc178950526e2173c2e982ff0a524fac3c98ea5031a004c0a583e70ef6119c05086b3059a07ba17fc2612c610b1603b8225008a097406a814b029a4e2413b8570844b01dc04580d10b7a08949ea852124a640ec6f5422581aa03443838cff04ba13743c980d11bd507be17f88f100b20674608847721c5035603b80d5036e01840a98125253d035603b8cff03de035434541ef8032004c00e8137243e2ffa06ac019024a051c60340d1a6fa01de03b8cfe8177189c0da407780ee137404580190f963a140a48123024a202490f88ef01ba43b41fa40778f96137403b92c51d62022c00c82f12d463a140a48123024a487c47783f50506026431f8739273a3964057946900b101de03b813b003205442b98123024a062c03588ef12c2119c295934280ef04ec23284690d52058a015c3e1070a0e1c2564027acce022c4ee883d004e01dc0e0802a80ef009c41e8bd5011627741f6828317a22d1c3b483e30c7e2f1c05a948b24be221c28484b1096a13345e7822517ad00ae1f68bd0804f2f4c5ea883d004e0f845e387cb0c0a022c4ee82df05d62ee45d78ad10d3616447448623179e25bc5eb402797a620f45ea895b12ba022c4ee8bd103822b442c8896b05be0bac97c8bb9175e2f340158bc7287a1d5c013402b8d360c4c2c881c109e21d9c3028697201a4e445009291005e22ac45880771016231442c82c50d8a0a5c9e886750cde025c24885c103de1e34a4e86f2804f0bac1a982030276009c06a808d1129009e1a69537027e1aa43a5813b06a62f445e980270056054403a808f0176238421040bb81162774083841701762f3c47684b909622784535402b975e2f4404589dd004e05349a1810301a200ac395804b009229ac397839325a602cc2678ddf1ec925ae5ea8bd315a2164404589dd038220f40138baf05ce4be45e6813b25b6054c03a808d27222f1ca1e834d0eae54dc4b58a9501d120f604589dd107a2f1c0618bc317aa27b45e8808b13ba07047308ad093db2f5441e8bc301162774568807f0b2a125414180990c7e2d1c05a80e30f521f044f68bd70bd23eca4f6ccff0962022c4ee8eb112de29acb168bce92d704ec23293df07bd20f65ea8bc3107a11fc5e883e708ee2f3409d896b133e2f545e18bd30b1e022c4ee8ad10b6e01fc00595bb11621ebc07180b5168e1ef40128efe933f04ec1e983d7140606d241ecbc317aa022c4ee899f17a21da4a448885110e20f492f88ad13da2f4c568807f2b76038c1e1957693db267c5e8808b13ba2f543b49489110e497c568808b13ba2f0c03f828328062d1a4cfc99f07ce2f4a4cfcbc30c3a16dc5ea858f2361) (q (ReplayFast.packedGroup 6 0x9e41db8e4b1c3209240cc8e008493024421f84f509e20d9ca8d91ec833313dc3db83d319ba0dd46264161806e0664123826102c237b401d82491c0238dc1b28037012210fc13c91ed1c96208c1c887830589058601b809107020e2c1c68e011c9638dc66e86b902c24c546b442618332091c1b2809109ea13c4242838107160e34130854d0766147435c848110e21e0ca6e83bd078a150a28ec4f709ea37fc66d8057068a20dc3ed83bd078a14721d9c4f709ea153c419855b076637fa2adc4f509e21ae4a6e84812c8237e22a7c4f509e21e2c43a964709021ae4713454d885215346fc8cd11c4e4c5435c81611ab909866fd8e3519aa537441b87db04c24c546b0454d8876153466c841f077a33322a6c43b077a13dc27a851d0fa61e0c11585439bea107c6fe451d8a3a38fc13093151ac9147620f93151c2a09846ac4485878636e20ccc19906ca00dc04884851c6e37b41c0838b071a38047258cdd29ba14f435c8783113616a410d93091ad112160cc8365012213dc27a84850a3a36e41c5838d1bfe38d466d8057068a20cc3c58875077a38542a1854d085210ec9d08e27210238fa2a6c38b2c8e389c20f83c51c7d150e71a84f509e25984241451d87020e146f4448583320244242851d0702150c2218429087634b46ee8de507520ef46ec43a987a659741d481f08a8714741c080910332121435c836509ee13cc27a84f1090221c442d83bd2c8e37646ee83d329c236241e2824d1bca125c5c1451d8122066424286b906ca13d4278851d1baa150c240887110b60ef4b238df51bf2107c1e28dfc8a870244214843b1bf237f420f83bd1be9147624286b906ca13d427894dd106621d424444919ab2359420f8d5c890b0d946f08381071a37ec66a94dd106e1f6c9848d6104c3093c4104199806e024401d826104f20662130c091006e0984124803b06ca00dc04891ed10461e0c1e18e4b1c020e44162c2ff19b9092601b8385058a09241e18e4a858b00dc0488261887e0662124c091007600dc1628199878638da01bc091049200dc1308199090a18fc1b284910e5e33c427a84f10a36247c68485f919da10fc35e85c90902340443888410135124627b84f107de0f9463b843f1a1112161248037090a11842e4873e88c313dc278828508c20f8c1f680b514291216130819906970edc6e04279887e0b12130c559006e0d94124809107020e2c13c88d504c109e61c583810ab20d9427b84f309ea13c41a58dfb19fa37fc04b86b9090a12044388873108222e404d83a11b1a146413c87090cf9121622195551a610d2e2ac94b309ee13d41a594dd07670d1402b8cda869720cc418878310ea211444d809b090a0d2c1d98d90869715ac1a544859b1e0ece31f891e869714f42ac84f509e21ae4240859708861874aaa8e6b1a41098627a84f11c2a37d470686b929ba20cc43a84810886555469a4199806e0d9412484f709ea146c0cc8391070a33146ea8057068a20c442286371cd64b246c4809b1bb106666f08cf9006e092404884f71bd21ae40cc83ef07c225dc39786df171202dc5494199806e092427881990e5e1b7c5d180b51459066601b824909ee13c414283e50bf624140cc8c82806f09849f4803706960edc1d98d0c87e710fcb2a434b99f20eec6f24037849202449f48261006e36e41a5851b0a920edc684843f06ce121404d83f319d9121627b84f5108621044178823089714741a2434b9baa0edc67e40378492112c28d841704c200dc9f48091090a36ec1a58de11bba10a4b23885f108a026c1f98d8886970924225851b082e02449f4803704c212146dd8cf30afa0edc6848d051d86591c1a5885f0e122114503809b0e2633b2242cd2d076e3392225c63b0e4e17ea20bc62f0c2d0d2e048843f0c9a591c3c5885b104e22dc701867d196e0e2468742618696370201bd3e906960924048826119ea00dc20b8dd908963834162c4f509e20b1220bd3e919ea0edc6dc43f38c7e39aa130c4f509e2105c1308d011a1e153c31b83f31cd616bc67686b50136342442388750909098620b82611b81105e22584431bc109861db80971bd218dc2a784f709e653641f986170e1216ec2e385af07421ad413088471b562294159867e8697092433c425b86e638c2124c25b04910cc695494dc858b0dcc34291ec849333d4048808b02824fa41238d4f1b7218fc0128dc71b4e10fc1588a8106ea0dcc1b383b7198237346de87b71b81076e1e08cf48387070c65e821d1acd070e10c821719b5024668b80911ada0d2c70e82c51ca2096c1628e510ab62352048c0911b2a0b14728812d8c7e24c2048c34b1c3a024467081c3058a3944124812d0a9e1564a998e4f1f0a381453194dc825b09241a58e1d012233841628e51082e37c40968e0505fe20dc3ed863f11aa076c01282171b6904b60488ce103860b14728812d22220f4c6c1801d06621a1c727441783860b149f48e5086d758ec07b87888697070c1628e51076e4fa46f84091858a39440488e1d2bfe105a048c36b1ada02441628e512bfe37c40e1812d0f6e53846c18e4f1b2a345c10785430fb238ec414837306961bf21b5c2c520763942048c2c51ca2024481d8d6c81230b1472881c306d6393c0778637044a0264048949086d738141628e512bfe37c41b494dd0f06208c37e849106d6) (ReplayFast.packedGroup 6 0xd9401b805b1bda155c39481992b8e198c48e8de1034e37a41bc836d198a3754a6d83230e4225ca0d3c7290491066602d863f1bd9016e03383650006016c14282610332331494e81a707aa56920d3c28506ca4a7420483831baa00dc0d38de906da37820d3c5510c8208ec23985b48333069c3228de880b7019c001819900b633141b292a080b7016c6f481a786f2378202dc365077a376478180ad06fa3784286836f08e6016c6ea41998116019c1b283fb0332019c00181a704c2136c6f0850d006e0f4c1ea849d1baa23fc1b68de8834f000c0d3899f04c1069e27984f5154202cc510419986ca00841fd41618e5227ca07ac4f709ea0fbc1f08a8f0166284a033c0671b7102161dd8dd880cf019c04280372cc649d400a8067034d026e231887b2a09021604d838b070200dc2ae94b3262a39540428cb91a62350c1158d1a810b00dc93a801700264c541c583810aba52cc0cc80851b7a371c0b088370f46015c01b964301be228c1cc843d0386086c6bf8e3f1b6203d47134085806e49d400b8013262a0e2c1c084f11ace35546b080df1022058402b843d1aba20dc6b28ee12a261e8c62c8499221a021410a8d531a95066601b855d2966330204dd663006d02461e28dec80cf36e49cc8036800700dc0cc8ce500064e6467c40039a1213dc27a84f10006343421c806719fa0d9c04889710a2259b443840679a12000c686843909ea13c4033897110ea209c37e8ce9033233949cd803680cf34241b983751a1e0e1c65b4003811634240cc8ce506ba33f4001836506ea1c6c65b400386ba33f400c8d0909e613d41f98d0f0a7e019c43888751082216c413809b1a0a109c1978003081d026e0cc8ce5006e50e432e94ab08be07c424c8d01076a026c6898ced0aae1ca457e863b292d019e01b819919ca342427a84f10906122421386b51a0a19740f8950700ce34021f9c35d19fa15d41c29271006d0d76684819919ca13dc27a836707e632dc021840110e21e0ca6e83451a1e01441ae4401833233941f98cb7029a33c40218d0906ce0cf401b801909ea13c42418489084e1ad43608d051a1e50e432e81030b8a1544a23886103e2541c192809d0bad0fce68483670332339401b84f509e200d417f883710661e8c43a92af0906109c9cd8d0519d2085c10d8cf111d6343a1d9c65501f210521c4c0370aae18fca6742c58b92137cb4641ad86e614fc197419f86e614fcb24963a8333066468684f509e2342421e82c519f200fc0cf8d0f0a7e0dcca8d832e833f06646868d09087a067c1c88385196e037c67e419f9a120b1467c81991a1a10f43a284f7033e06b439e84f1071203bc1c38cfd06ce31546268a0b07ce0efc4598c56871334241628cf90332343421e811109ea32dc1ba949318a10e1e3db8d01076a0e2468942c58332343421e8037296a157465b80df100233f20ccc037033233e4b3194b52d1e4c541b28381196e49046878ce919fa08ae10d852a833306642208d08833300dc1158cf9007e066465b82c519fa0e1c68987290752343c1b4c36906610ea62ab86370722571c1244331866210021c3c545076a34041c3836507220cbc1988d0e870f13dc27984f11a120d9c6268c5318aa125c24f83e72cbe316a162ccf91eae0e1c27b84f1058a344c1da8d010f0a0f4c2be8c77071f02b428681b8858b342467c803709ee13d427887290492343c1b98c4d18a23154b3b850d07ce00943908d84849318dc2d992150b8e08ea0ccc22b19f213d4278819919fa34241ba848310ea209c70586fd119a15146748d0f1a2618dc695422b806e598ca5a8381196e33f40ccc0df1a11058627b84f5045503161b2837506ce336c66483d30aea3c0c02d409189ee13d42788367090621c443a8783104e112a01bc03719e9019e1da8d12806f00dc1e182491b720664033803702c202441d48809018a0f1469f40c5812200dc03381991b72058417c824907520ecc1fe83f3092203143e987831c62089c6fe84f709ea0b1471f838f19b2015c1b7834487e70f1401b43b3878a38421d4c2f907fa13d427884b11012107c2488d3529a64df40628e15199a1f6443b83b30d720de424042499b720664033803702c202441248e092c8e21943ed880905f234d40628d58849336e40cc8067006e05840488227075213d4a69937d03fa389c1248cd087530be441b88330fb61e2cb2383c5092203144048d3683330ef401b406782c20244033819907e6594c4048de4833300dc0b0809103320f0c21d880902060ef46ec81f107521074330944688770f0c1d984431a5a107c1de8d348767378420f83bd1c1906660cc83c30765066640481fd0332110c71043b39bc210a46ee427989ee13d42b74261877a0f0c6ec4249a98a37e20ccc1fd1a6d019e048816108761114b2888091bc100de01b8e37006e06646f68161012209240338e0104f233741628e4b0aa60982162c4f509e20db435c8b7529b909e601b8161033237b412480671c02037e27b84f509e20dbc02b80df0689092601b8091088620246a24067806e06646f682271c3209240338cdc84c300dc0cc94b31bd9092601b81991bda0584124837929a6392a124c097006e024427b84f309ea13c419985390aa615847258d690d72086c240887110ea210444f83a10a2a166a0ccc161006e024401d8e37087e)))) (q (q (ReplayFast.packedGroup 6 0x24643588f2810b1c7c0dc40678e2e04f202dc125180d00de16c886318fe1304816402b860623c2004c5511931000e001805b010a00ac0628037001234ec21a963b06d2217471a882f05fe09e41e18cd51af638dc1c881c2801300dc01580c50006016c01d84f709e613d4213836700ce103c20680090a2651141a2406780b600ac0628367006e109c001803b09ee13d442e878b105e209c7438342806f00ac0628037012202ac065808500b634dc710844101be0da41b38cd11c4e0e442a8809a8057024405580670a1a021402d832b07a63c0c056803108b600ac38040c5806e024405580cb010a000c02d803b1a6237ec0628df90882067c6ff40cb892e03744a940c580b602146988441018a02440338003006e154404d83ed07de032c086409b89e6314c03380ab012200dc27a84db092e260c04d8c50818b0244055806700b6000c01b836506e603141c18dff01ea136c1d4810d8786380207ac05b01220d940558373018a0e0c6ff8003006e473c1e181a71c0102ae001805b010a02ac1e08d3e815702ac0488067006e0fb41f78261019705046a840ab8156024402d84f7019603d47188e3f06e60da46fe83d3189903d60ed805a8197024401b82610c7200640f840ab80b6032c22380ab1c61032e05580851a7502ae042805b088210e469f409181ea016c0018091076e3832048c05b00060edc02d8003021a019c05580cb09b6016c01b84f71116047c0488c4c823f019c06584db111600dc2ab808500b60cac1f3891d1e2220e40a940cb80ce016c001803709e613d406583b7078638642ab87291916074ca8686a51e21032e001805b076e02ae042805b028a34d2033c0cb015613cc278805b00ce047a065c4f309e202ac64a406789e613c40cc80ab154e13dc640800307ca019a055c0ab0332016c00184f10166032c142823b07c628341968a188197000c05580b300b60f0c1158085065600dc278808b07f605840658d45092e599450c40ab8332016c27b84f1152202ac4d483e5046502ae001805b09e206641e184f71522244427a8aa30456021401d832b063600dc06d80ab04920fec065836502c20d3424b8d451c523804b32836b0662015c725839119b9092602d819909e213dc54883e3046508ae0cc805b000613c4115828504760f8c162824904b62a22162c00303320a1411d83e300b613c4506825b8782098412d86371c7d09260598002847713dc2788a9101662852115c22b048e00dc07a8d5104c108ae045822a84672a241968a988457066400184f107f64acc0a08260833302140ca80370332021439495e083a71ca43d9419980b6000c1e18dce828b1104706408580b6000c042834a823f0cb4631410d8786386207ac05b00060edc1e08e108197016c0018037076e0f0c1e08e1902c23842048c37306ea38541d48ccc810b021413080370b9203d42ab80910cba4ceca5584a10032264457e9446812300dc2e480f5010a032c04883e30466354207ac5570e4618ec2fa409180b600dc04280cb07aa024407a85c90aae0e2438e80190d5903d627a84f1021a317a065c5c90aae2a14a8f4091806e016c19583e707d2354401287bc810b00dc07a814507ce021404887290b9259aa048c03701ea0f540a2850d0b7e0f84a9580cb0122047a0a2c0f5006e54ac02d800309e613d42788145194e323408683c30746317c1f18ebb0455051607a83d3006e54aca9b40f5819600dca9581452a6e03d20a2c0f5015a3c0c0cc850d028a03748e7839a833300dc02d800306fa0e141e1811f0e521724230966a828b3c0c056805b0006143426d80310e02222c51183c3023f000c02d803b1c52368471b8e4b0766109c9d581ac81eb016c00184f709e613d463e890518ea137419680f5189d043627a84f1065a3232065c05b000600dc27a84f103a61f8c32f952f023e032ca959563021a00540a2819907a60f84a3b8c8d078608ae71484271c6d066678183ad24b24fd20a2c0372a5613dc27a8145252e313a0a2c0372a5613cc27a83d707a651dc62e849f12e9032e01b87e32a5e047c27984f504760514065822b033231720a2c145006d08ee01b87e32a5e092400a823b094e4444130c05b00060f0c1e08e42847713cc27a84f1019608ac1e983e10475047e042803700b60cac08f952f0cbe1f8c1248013002a010c13086a7058a1a4c37d876d09fa349c1ea83ac858b00dc2ab85511c960ddc66e426186ca197ca318bef05f6155c2098cfa8493197c398423ba8ee329a115c4f709e613d494b8c7c828b051400a809f14be49ba0a2c65f0fc64cec358814504560f4c234422b86fa0eb48048d2683330f4ca3b411f86ca197c3f181d32a56043402180912b624a5c1ad409192062fbc1d2811e810b000c1e1805a80cf02cc513405b80b6019c01b83652cc5016e033800300b637940cc8de9010a3794322803706ca006404881f18aa2172416294cf0daa474435041c38aee18dcaef419980b6379403380031bc20de41b68cc51baa06641e28ded010a17241e98c0514f632420ccc0671bc20de4662836d1baa3d5c2c18365006e07c40cc85ef0c76070a0f8c05b1bca0244001419980ce37841bc8cc506da37542c1805b0332000a0e1cd8520d21b820cccde506ca00dc0cc87232c0a0f4c0424199806e0d94331950d29b61c8452d405b80ce) (ReplayFast.packedGroup 6 0x3cca60425b83ca2b1c21d8a49050a26fc0de80b704fa2b64a0887a90f822c9c22584d5030d036e12d8b3b073a0a040f2825b1676036c56c827d04f626fc59f8ac7016a2d0c0de881908790a0612d8b3b12de096c59d80db15b209f459f827b137e3ac40f28ac70bce292459a843d0c0a030c36c8737224d036e12d8b3b01b60fbc4df40db84b62cec06d83ed167d036e06d825f254607961408b4304b62cec3bf808b00420a0c4df8a49167e06f43b1819d164e1a3ca348115051a401c0f28b05166a09dcb3481770f962d7493781bb1a0e0f74ad142818896096c59d8eb114920a044df81bd050640f413b8ad9018203943d487c10f962c9c42684d505ea1a8c0ae8b348897067412d8b3b1d62292408a8b26887b0f8458d443b84b6008459d439d8042292212dc43b158e0e74280825b1a222d0c524843d167e0a144df8447925a51540d18913110510f612d8b43073a292421d8435158d10ee13b843b050226fa21dcad904b62d0c1ce8dd71491096e04589bf08762b1c12d8b3f073a292413b891715b110ee1ce8a490876096c59f839d1492022c9fb89be84b70a0c21e8b35050a26fc563839d1492133c47e87fd103609f456c80c104b62c149588934887b0a144df8ac7073a292426780b102ba18ac060843c873b022c2308b4308b62b1c2238b3f0bce24cc4df9675038202d42258b351e8e4bf4247967d0e82180c30088811106221c43c884f24be0f2c1e48e3306ee47fc29f8035073a068c05f889b0816124a230c4cd088e2cfc22d8ac701164f744df445b88b62d0c1418b3f050209dc4df8ad908bf070430388d088b709dc0458ad9137e0704123893712660a0c59f9675166a24fc34e87951609112e2638b26888f0a144df81c1050609f45638ad9016a0304a0887a724be4b844438445168659d459a84b50a121cec1328221044650bc58244458eca572a21ec27d15b110ee2658b26886b06fc26885e512da1d04837442d8ece3fb220ed68f083a0e3436f939902ad1076a6996630dbd02b672f8e8b049e3b6a018c3d306fa3c0c056850d00621c0220bcff122c611047fa41f78a7e07da20ac90b1f51104e34e939e846f411c5558236881f3fa43f19338881b568c6b5422f845e0972200c2f1071100263198008828b05147128e8d005e3cd21f9c0ef01250fa62aa84730b610f96308860f2ad10bfe31f83f505fe0fda1efc3df00a6456a1efceb3048e2cbc81d821087b730340f3907524fe17ca007cc1d001e0de47d3415b82b651321ddcf55267d0ece0458e64875349642ea879c874b58241e1830e873751c481d8b9d01de18fc3978025050e146c46a83f51d8e0f6c39a4399a37242341278f78822f1aec36f8116871f020cae282af054a4172076c75701da0f7a1c4c08b0f963e5c1fd4387870e022c0ab85330b790e1e022804902ad0e0e04191cb208a0dcc691408186f2020209ec65d02790dbe316936285bb0b7470940c5818a1fec132423b811608ec271827721ce4d04175836e84771dcc1c185210f220e1c67394f504750e1e271827704210e0e27182770bf2156411d836f8f960fda11dc72f07e906e638e81b8842f085c0ea8f7305be3cac27f857706de18e497d86e72bbe296411d870e86df3b346ba8eda86db07547b990d71d89044e1b3811327561bf20fbc37303ee50740d6436b827245ca1b4c0511b8636021aec14915cd0d6e05980b5067d0d4631287b1163d0d3e216833e869b1a3cabe900686971f440aa4345812625fa198c63f03564fa2191c3e1071d0c6e26c825511fa1fca162c0411ce507ae01f803d2749017602e836f03d6228a085c10b2b2900ae01582b8844b419c59e84d3164506ae52c838103560bf4045834e82c3022c17e814107ee0584162851b0bf2105c2e482250e5e32d406b8286844b1b7c112821085fb0bf417fc3ef199e1f2a17ec3ef028208441f7863f19fe0bc4162c161056d0a7e6b1816d0d1906e639181b88537022c1348e6484f307b445f8743058d051601d80350082395a044d431028a0222130c71f0e4a06e212dc15b04460bf20d2c13b05e24bd47f78d8680a74cdc12c967680a304e46694001855a0ad415983650102110c0008f2f1e623cb416489491e76193407b80030f2e3cda001c56b0951000698a8365010201d415682b30d7214f42c1844307260cf412d8e03104620ac413882510821e8c43a87870916121c22982611272337c2ce88a3000247fc3848765037e1344a2a861d27a6001c028805301b614542b285690ace0f4444081a502ba4a9c1d0800313e63e7a130c0750b063d9c7ae839325ca2ada12dcf691ebe4b947a64081842a0202098c6b9007a0ad45fd94210fae145c4528130827b157c09e962084932d0c57d82e315e108f66a3937084771d343ab87911b5108ce5a78c010bca2ff2115c769112d00ce01995d683e7161c5af41f187ae26220edc9c316b22d140e0847f20b234920e9c609050d070e5768acb1476245c0d3c08b1361067e7ed835083330eec1e28efa832309ac11e41678cbe066414d829f02ce54bc0c887252aa106669c492b10fc5054e38e8723028a06e431e81530aae185a0a9c71d028a18f40f941458cb2155c09ed0f30d21047e1368804821b052431040038006187a07ac0032621037e0019290818b000c3cc40ab80061d1a04dc003111d)) (q (ReplayFast.packedGroup 6 0x8419f8b5b022a022c4e78ba70cee1f2c1758ac504e6401c47380c918420d6c321427384762e845ad8ba70f962b141758677011600844e792bf029a4e74139828116f21b3423e9672850300841a9897b06b60332139c2eb00420324b13835b0b99096e33b86c684772e4c11d8245a1e64cdc5ad8ba705be0bac40f881684772ea411d833f011607bc4e7423b8116273c0e0823b05be0bc41758ba716ce21f45c9423b803a25a2085c50109da177c08542378cda2974a1e421d843a08541634235846a1b4a0a0c141050d08d612d82b10501089654f823683ff388c3a741f383e607fc75884b1044a2c8c25a8c19164108960f981ff1d6212c426384bb18322cc20ffc1f3004208920f9c1f3084a290c26c8b2883e738e40ff84d503e62c8a0ffce39148a07ce258934a83df1d943df945e83cf030413e8ab0832f007447b418b9a9246ea0a9c01d08d5050e2938c72826f31ec6a686b90eea3b72092cf07107d048e85a821b1df9043623a947526ce366202cc01900b1042e00e818c819f12c405dc01d032902467bf8089855a020a012c01d08d60092042cfcf076a3f12039c60d010901c61a0907880d70074345405b81063c3489640258506096200ec08b024a01c4141801d028257ec0128388803b022c00c8123024a00744778071050600841fb401d80e209dc038801d04ba022c00c812500d6200c0b681690316024402d8ee3289601c41419667003a0084ad6901d283614bc4608c250f5a01cc0a68317073a39741ac808880e7491425b89091a922b748bf9131057a4422035c09100b63b8ca2580712cce0074123802109f206ec430933707121a3c1b292450d7e21fc067405b80e200740488123024a097413b806b2202016c122406b8a52080c1758bf928e5016e05d886b0272358a00ec12527364c3c04580710246008400c801d0e66062c02d81bb11de253202dd337003b00740a3814d00320c641c4874b0e9202340f7805b1e52027c2d5812524fa148c010933b0bb900760388257024a49f428f936d003a055496d8137071100760388277258a079c14181250116048c010801902920074186805a803b4db498a8123024a00840458019003a23bc0359170803b00740a4812524fa148498793150376487c039816d0949033e6a4810c8123048c092816b019e024403893d700420bac1418307046a042c18083550b1904368608f0b247638bc882410b85d600640dd88ef029a0c2c86485230de20c5c35540cf80e205ac09181250632492419240a381160fda048c07102d6048c09280cf2a4a4e2c4ba86ff21b101c60918125032e028c0388341019e0eca038c1970246049403881b5019e028c1d940718146049400c880307660c643a5807103fe4cba038c10b2cce1a3c051818b00e24e74a2592450122236c0f9409182da062c08580a300e2065c9ce8123024a0084ae880910a5e5a4447a84b70731042e99b80a380e20bac051810b02d6103a085c31701460bc403881970216487c37b828e82170baca258317014659d4178814d00e2048c0928021003206cc0678d63107e027447780cf03664e740c995d109622d344ab810b184a0bec9cc830900121132085cdc91a5e578c2d18b7681470c5c17582f1029a01c40cb939d0246049434780a30366033c6b180fb2ba20c1c1dd96a7131d03ee0d9827313360b52051c2f10d1e0c5c1758071032e4e74091802103760d0490f816d2896028c7a4829f2ba209c458783bb01f6255491a92690d7d028e0cb921f06820bc434782eb029a01c49ce80210146574458783bb162e263a051c14d032e04940458019180e01cc1758341037605b40b4831705e2048c01080910eb23dd429785d304fa03ec72e8eb70113050c1fc407180e2065c09181250b960242038c1970246049400c90a5062e042c0a9863f107e033c08681bb243e0224270879112ca01c4051823a8217429414d966705d60c1c18b814d273a196c1dd898f152e042c13e829f2d4d042e32d81970246049441f85f7019e06ec90f810b2aaa0bda14dc45b0536022cb3393371f2e196c15b445b8536112e04587b885370494afd838910ce0534b338197273a048c092802104fa033c2db81bb243e56bc0b68e6d2c0626e435784b318d504de00c81370f3e4c5495342598042296a089c427022507c612c829a81d703ac0f843c78be221320a1c14311290b3e10c83c6832306c4167409d813a0642019c041006503be0779618887b15549b143e583662f92142c28507c910ee8f2853687df4c5472941cd839a19ea1eec7731e490e7692b90fe868f0d1c6ce431d863a17aa1cbc1cd14a50d3e1238cb085ab1b8c0da40a38366028a159c4c3072d09fe36d827e854f04e416a428d8a5a43ea140c2a705663eea105cff5041608641098fb884173f341058fd884f706f4a1b425ba00e44c415286d284ab0864a7e817083cb07941a740b786b6274405b89aa83cb0d6c05b89c281e72c4472089b514822824a098acc81b7079456380f3167e179c06d8b130876292405b825516862c9c22584d52ae621440c342558876292404589bf03ca2b1c0798b3f0bce02dc26c876325a22c9c46c9579033903ce0f28ac70876292405b80db16260a1413e89bf15b206f4a0880c10f521f043f8884f116a096c5a185e909b20954aba8719030e18ac1e58549056a) (q (ReplayFast.packedGroup 6 0x60c07086392c625484ae8830108b1038613e877d05060784478902b2bc60a0c0f0802101163a8c1b0407d80420a0c02381e1001209f43be82eb05e20b7c045833f00fa062c4788289030640ac49a81e92bc626b455a81e7158206f40ae80e129262afa0f4c0091201062e0ce8ab3169e285c4c085951d3e4cb476c407d80420a0c02381e1001209f43be82eb05e2022c37685bd0366026431a802b033a2acc5a78a1703ca16547a74047801209f4141877d05d60bc40458013002a005c100818b25d605340a5804701f601f431f81a500420f9c04c86352b4600ac18341a5833e2ddc4fd419f833a0b5c559407d8efa0bc403e819b8c663db203ec01705d656cc04582f10506002400a827d002608040c5814d029603ec97582fb00fa568c1af8c910336411439c8a0316ed066e0ce8b5315662d3c50b847d0b2a440a03ec08b07ce2ddc822807c81f74bac13e877d069e03ec31f8c292ba10296ae880a51bd503ee975863f015f57440578f75048203ecb18802b033a1ae47f3418b84fa0bac00b800905061df4178861d0116062c0f18c2120ea4e746068523053a067c0cd81a503b759ec7bf41a5802e078c291939d20ea308498483db1a92234c21081a48337078c2908c0d273a41d46109309033602241ed80db28d219dcad0802715fe088c887419f802e078c291829d24fe4c24009820101de066c1dd808911a610840cf80db0e062e520cfc67716e62af482a859521a9066e8988b0d012103be077819c831709f4175800905061df4178818b009618fc0cd95d106ba14a4b188c250ac639646a480ae83370bc4004827d05d6004c100818b00960524141877d0116026431a819b0e722ddc1f383f12b46119c0dd8dbb0b89066e7cd8f808317002417882eb0efa005c027808b0506062c31a899b0ede23c20c5c04f04fa004c1008015033a18fca6980ef1ba25742077cab3169e285c4c085951d4d032e57589b104562b2a03ec19d1302076c5a7400980fa112c03e801d04fa022c004804b07c635aa004c27d05d601f400e92bf04020a0c9ce800907da1df4178808b0c8a18d41f18d071ad600547828529184a158c6ef822516d63a544aa898a80fb032c141864507c60a141f186350c8a032c3af800907da09f4141877d05d60bc416f807c81ab1d640f48ae680fb4fbca4984ad19520bec03e802b0d7e3f6a065c00907da09f414182eb05e20b7c98a86450c7e0164a498201033601f65c68f9b15c100260a6814b01aa1bb4047814b029a0a0c97583ed04fa0bc404580090d1e13b4112818b060a067c03e82d907b23de203ec68f24f249dc9dc852107762b9cae8400985061bb4047814b029a4bac17582f1060a022c3be828304fa0fb4046808f003240c417d8c2524ea002457383e32ba201f40c18307208a03bc5c688992a6e50c40658dea860f07945a28a1716962d4455995f31ea20ed43404305a5161d7a159c27d0efa0bac3768191058e265a142d2eb1ec506960868ae51dca35020c1c2850f490436592810d148e008459c8183166612cc04589bd0382599c06d87df08f6221446281a516824cdc16f82eb15da12ac57c41a5964a043452380211672060c59984b3011626f40e0966701b61f7c44188b5004a347438486710c9212f20c1c10d148e00740b6818c821b2c9404589bd037a599c06d810d1606060c59c84cb0fbe220c3e0831115d904360c1966701b62c945768677022a06945968471011626f40de817b1672347426587df021a2214171886915f2113c95883fd07fe3cf459941a58306022c4de81bd164a2ce426582b316822bb40d28ae901b634743ef8677110a23143b992b106322be416f9352834b2ce4592847908f62c440d280da85672bb459c8765164a132c09d808b137a06f415980db1d7220741fe833d060a11e458892f51632030c1e894550e82220c45a8530860b3bb4b4290ce85672c9408a84cb011626f40de87df11061f040598186853313442234183964a599c06d818301920a645a08aed022a251214cc1f3011605ec0c18b252cce036c4de875b0efe25bc599815d0c56526c06080c30f8a2b5c58c925f12860f840718b110b6e01d423e8cc303fa3e8a0c1d66715da2d7414c8b0301b61f2c04589bd037a2c9433b811505662d04347818309ae401c59991bb02923abcb3481770e0a0ea4a0742b3964a1f2c04589bd078e0bd40f98b330566057458c86a307c21f0c5888869065a11f4228429981b6022c4de81bd16ba2be474d8b24850b0a6414290788457030411542d58d924d9c3ef42c7803a054215ec5d306090ade4638aa908da2a9214fd00f25350a6e00e808b06890a3e491824f1a2905d68e093151ba5041e0da810702e90a0636f80da84b7151c74142458202073e00e8126832b1b7c0ce410b90aa004c87a40c981920cfc0108ba1003a2e4c122810b032903265c9808b139e03245cd817b06b6073c5d0825b1752042c28385a7173e23ec5b841cf8116273c0bd81cf06b606f45c9828107c22e1c06180e50f521f040c3811516b50a0604589cf02f60d6c5c980c917362de42378f7684b7022c4e781bd172603245cd8ba1099611b42828885118a2d6c95893372cce2bcc16f825b174d09ce26c88fc819309cc00e80c915be20241c0953684e7032409d947102a108ee9d38b1e81932e4c574823b1742) (ReplayFast.packedGroup 6 0x18fc7bd8147076e46842e48ebb1282045a0a3d1b7039e0406a38803105be055a018c10105be00c40a38f2b0601051e7bd8031237a0cec76f403182020b7c9878f2b0062296410840319b7e00c48c641018086051c94f8065032a40ec1cd8101211d051e0a38195a37a51c48c6816187863dea0a3c63f02c20c148db40319ef600c41e091b68063423c7bd80af22ce00c489682a3028e1aec0ca41478c7e1ca42ab94cf226d0406a38918d0086075418091b102020b043ec8829060e1bf421c8147236d0c1ea388a8c820302bc0804305a8e2073e8c683c11ef504060299602806304040188049039d00c68478f7b060a0c048df80af2aaa459c8c683071b960edc1b291a10062340a183c305237e55548c6843323521eec89b4305aac60c020a3d471231a3dec18083b72342022c17f85c9028e1e72140c6bb05010c067bd908f237a3f9c005854707864634a3882271db2465c8d880570e162d5217ec01d18610bde18b82eb13350bce612839685df02cc57742d985e21f2a062c31501890b5e23d802682fb0b5c344817c85af1b4436b855d04c216fcb48967f0a6d0b2e178841c84b7152c12d42c7858e0b2480b844323f50b262158429200d0b1e80c9203086e47da15bcfc71f91079e9b884a703cd0ace3228780853b0b2c6c04285845631aa13ec365006256c2131c4e51f4a13b2122c807085909067a1821b1f6508ae2c7859301b5080695f826f04010896025824484470b2418b902a843f0b24a51420385e608b20f5c3710cc907a6b33868e83cf1f3446f89948357175430a41a58bc61334b3e419f81ae3f420cdd66705dd062e15b895e830b1da436293670a1105ce32288c082df181496c93e282d307ac7e0415f90760bdc081803682774afcb134137a8162b9207dd667182e043407d8a9b0116286c09d80c9026e075c18d8ca2827732840b48ca304c61a3c13b8c17021a0b9c09d82eb22d504ee0138c170276043461f815f03da312c0bb8d6321d505a6650813b01f62a6c0458a1b0df24cdc13b80af0166009c17a87ad0182326c25883ce8277022c50d80fb1536325c0ae813b026e02cc2618277004e0304315413b992e03ec09d84e72cce03ec54d8ca3098a098c34791ba827703ec3bf84eb0a1d04de07d8a9b027604da0b1c4cf176904ee25880c90116286c05881bd0276326c0b181a301ca497cb3388872ce232820b1c08b1436032405881bd030a22f43e2876924be328407182f11b6504ee258808b143602cc26d8c9702ba022c50d81bd030a1f1492f862b01c6030c63c83e118ae01fc0864137826e4d2c64d41378116286c05984cf1ef103ee07d8025172503ee123808b050e097c07d9337015e3ac464d87731692325c25a808b14363ac464d81c1266e0b7c05a90f3003a0bac6508c3f0ed214249318885110e01d4a49886f1016497c647948b08ea4be4a43842327e503ee0868c170116286c05a8ca3145210643f988890042326c0e0844481df00749c440e18e6e1d0431440d584ba0a1a065c01d15bd02beb3382eb0116035405783c70c7e41dc06583f521ce0a1c217816f123e243a06ad6770c7e2982065c2fd015f18fc04583fb03561d7a052c7090699011e00e9492801318fc03e8283029a011c0f080090efa0bc405280af0196066c19b95d12b5e578c2e140cb84fa0bac17882030566384a057c07d0506011c0f080a52ba20534004827d0efa0bac17881e901963a3c057879720560354ac5819c81ab37cc697813716f502be141804703c201f40458149014a57440f480cb05e20bac3be827d00120534057801901de035434a944b0202341c95d86ff0b72199c30795ab02e5035669795e301b62ae435c83791db9032e141804703c201f404580a52ba20534004827d05d60bc406a80ef01963fa4a2588091a5e3a5caf191c906ea2ae206ac2eb04fa01f400e92bf0401032e07795e301b6559c56440af8a5214842978203134a1a54077882d1a31029603e801d05060524023827d05d60d743ac852f0ba61a5418581b309f501f631f800900e201f4141804703c209f4b3180a480fb01c4336800904fa0a0c17582f105be022c03e819d15662d3c4e18b45142e2d2c4c08595043e1a6c3f287e725c2232445f873b0d8901f6038807d015e0a0c02381e100121df4178808b208a18d42df96a30e7225bc09d949302c6272c23240af84fa0bac04595b31b020f9cab4407d80e20bc4347808b05e20bac1418009033e01c402381e100fa264c05781b706fd02be1788283001201f44c9808b05d6067c038804703c209f43be80d51a7a411203ec08b05e20bac1418009033e01c402381e12926024cad98b77208901c603e8283008e078400482eb05e2022c0d2807d0506011c0f0800904fa1df417582f1011601c47ed80cb02964a7404980ae81973f6c9f7949307722cac01586331cb101c6038807d0506011c0f0800904fa1df4178808b0c6218e4070815127de524c0c8802b077206740f28f9b01950386004828305d60bc4045818a80e301f4141804703c2002417582f101160634b3c8ea524360b1c0b4807111e203ec0cf407d8506002417582f1011601f4070818b82964a7404980fa81c301f40f480210506011c0f0800904fa0bac178808b01c218fcae88e5907ce08844d88acb1476243457140e18506078413e877d11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1104029805d0d6e448a02fc63f0116050407c405d83e240ba029c39b10ae0e3c01ec05301e100ee8c782cf22d1007e0189471011602bc0b0918f212201041b98441065e208c41588250fba1f6c3c3801f21d258242b685990582215c30e824705520a1c897825f03f24aea00fc0af212251c48c789490d6e44ba003c0830062005ca38963d007603dc01e80af02c2463c848804106e60cbc41187e90f061ffc42d801f00ba46642b5811308aa44bc1a484110cbe087c72280070a32176c12f82032239007e0189471015e463c1b9909121d258244a5875523320aa47ab801f05ee44ba02ec0af25ca1e5c02e912e807b020c00b9471006200ec07b963d007a1b0402f90830a7e00fc0fb904306e60cbc41388751f5e121c84284530d85017e2a08219199500f600b94710062020c01d916920e2020c00b94712c7a45740188cf70dfa20ac3ed88230f0600f48b780f701160f7c0298f67248e48f4889839b0552017c93486c322be11541a183cd05fd00ee8d59189211202bc1679160802f00ec766801706623b6a00bce5f002e0f1476b401780763b3498a803b1d9a031c30e8ed50202022c00b88092cc60fd40418edd0262081438540179cbe3a2c01c85d9015a00ec766810100620d9408293990aba49d4041801701420abc1548ec51d6a197caa094632bc63a7c35a8588814300ec766810524ea00541c08ecf025a0f841b28e5f1d1600e42ec810100620284a9e86b504820eb41d582f52a0904b6745803b1d9a031c30e8ed51cbe0404018808b07f60fdc1b28381079a3b3c2b58105025a4a941de87d31da21e0c20f834308aa3b4a096c03b1d9a4e64041855d00320abc1548ec51d6a05f4a31410580763b341c08ecf06ca3a2c76a8e5f020200c40458edd03be04c41558228818f176406380ad1d1600ec7668101006214ec72f8ed5077a3b44113841f1d9e1c2c769856b001a3b749cc92752cc6020c009801504aa368c2158ec52bc603ec673864707c64552063c0c70077397c1618e5f042e065c76a803b025a3a2c213843f1da604f476e403b9d8a04040188ed50d820cacad78e5f007606b40fb88271d3e21d424584870a02114c14981051da21b7c4ac85a0820b13b472f872902090a4e1db8e5e840b397c1e98240825b075410280ad025a1d72102c1d51cbe040410282c31e55081672f8205042f0f0476b42058202397c1958ed52b5e0edc19083c31da23b4c3258eda82633a2c0808031056a0284098410185460e2c1c281011d160b44762821705260812168ce5f05460e2c1618ecc85470a8cb478ecc8547397c0cd8edd065619140808e8b01160b44762821705260edc15142d19cbe0b0e057810485470fd41e98ed085273b3476a85a51c0d09061de8ed082031914b338e5f262a3b3493f85b714b20412073c2a90105031e98a8ecc8143028479580af1db600c4745820f2bc6090416892b705262ecc0c880e7184e031c080870b1da9031e04589f907c2031c60540e79766022c4fc80c10382039c3d3925f25c2221c45f873b0a1611a41788c1e8527002479542419db6097c1348ead115e397a050cf2b0062578c30e8591011602bc76d8e8b0142090472f40a184d20b440ce877905da358c2bd80a083bf093c01c854703be1f543c3856b1daa160c0ea8edd0d725a5c2d485971d3e3cac30e824104d20b440ce87790db909060ea85d91d5a035412f88ae8453020c1128eb4840b066c76e41cfa57e4a7a0cac0091f2d05862a0853b2121051eb338bfd18de051c173810c828f04040a3933718e1051e08087cb18de03ec0a38a8b18d211ecac48bfc828f31bc08080fb011600845078c690382058499b814718e221f461a416198de051c61a82e50219051e17e810182022a2c5fe82df01f6022c0108a0f18d20704b3382eb18de30d433b847b10fa1a6c63886c7119659d444493c518c9046632f808b05d656cc04990c88203022c50780b317fa03ec08a8083029a040408c90a91ef504667bb8e5f02320be49cd91811edd04660578f7d0a76091c799825d14aa35f47a596571ee104065bc939d1e66075c08640f9815e0e2204bc0af214902061208e6e80bb0aec149400380060cc48484003a11651c4745800306f25a3c018400380ba598c02e810121122024b4780310b06424c326908b085251c47458083010203dc001908480bb176484594711d160e2c018853b1e6600bc1c090850eee022c83881610fc21fb445081190c3a065402e810121110176a388e8b1e6600bc018908b08aa017406a822320ba43bc0e580f9210e025c18e405d8062422ca388e8b2086578c87c805d21264e6404141019e66051c080419584be08a40fd905304d2410a0b0c10128e20e2c1c090851e6600c48458e8b106a0b0c8448147883e0ef48434119a8e20e2c0188f3307024214080856b0a760d943f688a12a2a165caf186b5195e49d400982dd040a097c134822920a5040679983c5211902068498031211651c47458083022e0204a79904325ca4172018c03122ce02bc8de8f7b1dbe51c47bd803122ce02bc8de810100160f148db93a1262a147c2908ceb0062459c05783012bc601a40dd41018062459c05791bd0016040404194711db23dec1139197083e46a408c91b082033dec0189167015e46f41e291b6806304048c681610202463401882df237a) (ReplayFast.packedGroup 6 0x65488a433b832a4bc219bc19514fd0bce0ca8bec85bb06545f942db832a2eca169c19518710b360ca8c84818f065406342cb832a309a161c19517bd014e0ca8052807f065401f403d832a00f2155c195185d0a4e0ca8caa851f06545ec4283832a29ba13ac195177906c60ca8c4483570654556413f832a1252092c195190d028e0ca8be08117065439482630506028c26d879301ba09d40d8808a814704940d88729051e065499b81ab01460f4c13182612cce04fc99c428f84ee540412e413f859a04fc3064125832a028c1eb828304c61c9499b83031c1e04920d8c2630e4a0a3a0d5c19503620ea439482630e4a028c675828307ae06ac025825d051f599c1794283acce309413182610e4a1c7c16d833705a6516a131c19507aa473c26d80a2847f2eac4be805e84773fa43b982eb0f4905e60ca836e82cb05940bc8f9a83ff065452d41eb832a028a0ccc3d705b905e67eb82b7041e40e20b4c2c3192105963a78d8b03fd04d60049492824703ac6484103899e08ea06cc017043600c204fc09f01b1032e11f80ec810316dc4dc803080af0094131404b832a20fa01cd15d28e2005a017c7610b2200bc3a1874111861b12017c7610c5222ac45488c5116a05a2006c14d002d002e09a8039010200bc010800902f24e64165804b078a0ef4006921d07020e2c8f8800b29ce086c98a90ae801b0ef49cc8179295e4e8498a800b0a3e14e400680570d72040c1c090a280af0e048fa400d80160ef4017800d29ce42d41278d78801b0cf4005814d0246086c70d800d00d242ac2e281ba8097012c0408039004200240bc814d059e0d94a5793a1262a147c29c80cb0332431c1c0920500ae05941498b5483330b2c025814d059e008435c80db02cb059482540cba62a4e6491f90cb04360e0490482931af10206010800902f2032c09a94af00120b3c9cc8fb7059605347bd86b9262a020406d413580120b3c6f540cb80120b3c6f594af00120e040058009007200840bc800905964e6416793a1262a14840658f951e6e1ae4081c21b01b5032e98a853b0042032c7a28d79048e0a3c9c190d081974c5435c800d019608940ce8f6105563cea01cc021001205e40a682cf183a4e6401c8e711cde0e041c58e632a3a00340658e6680730024167814d183a0b2c0259399004205e41b28103238252bc9d093152a3a147c74c86b9007202dc12381351d52059603484fa820705341678199183a012c9cc8365077a3bdc77e94af27420e0498a951d0a3e148c7748e910d72003412781651de63a84081933b0b8a1c544304179829a0b3c7d3838b070205e477a8e69077a3c220bcc0d51f4e4e640bc8f911f564c5481b81eb044a24f20bcc0d51f4e4e647c1853d005e05e49009315217e086c0f58d7d11ca19dc1414179877a47bc98a9037049e35f20a4c0872cd1002640487cb015e00241758cff0efe12546f5814900420ea419b83d707aa17441d383a301fa06ec73a8178866f33ac3ce966f036909e63d587a710164b8413c43318b2200c2196c591064b52e4aa5874318cd0c8606186d8863b030c939431b88621e040ab431181660bf2186c94f04050bbe0de82ee833f18640cf40eb813e03aa185c0f90f5900b6057802c855b222c17f4095855a025215fc2ff2061060e0c191c284b30afc01b41eb843607aa03ec259003a01f2184cc9300620ddc00b4305a632042207cc2cf01f10c0605787ca85ff18fc52d82cf8c7e0b3c057933685fb238c0d18bb485f3000c84142c58ce6232c46c81698c9e4c82083c47b01e100ce162803302d1035600592368117022c06a40198032041a17ac019087503ce04580f285d3022c20640b7811602da16ec08b2ad1079604581e483a7022c0e942d18116293a00dc01900350b3e04589f28587022c4c4410f8032043a160c08b1aed0aee0458cb48547022c4d340a78032029a149c08b1d450a1e04591168507022c941425581164a72120c0190bfd08fe0458d0a81d300640744229811608fa06cc08b01b1089e04589f0843f022c4fe4217811627ba103c08b13d5081604589f68407022c4d741f9811626ca0fbc08b133907c604589c683bf022c4e941cf8116270a0dcc08b139906b604589d082fb022c4d041718116275a0b0c08b13a9050604589e8827b022c4f141318116276a096c08b1369044e04589c4820b022c4ec41018116289207bc08b136d03c60458a1e81db022c50e40c7811627e2050c08b1375024e0458a1080e3022c4ef40658116279a031c08b1345018604589c080bf022c51a405d81162812029c08b146100fe0458a32807b022c4f2403b811628ba00fc03d0042011494f8061007632449759315294a4f1c0458093253a1c4481d801f05060bc40ba8cff07ba32ccac19371082a26e48d8918d06ce0f0c902403d808a4a7c030803b192249f429192eb04ae4c54a5293c700c6022c049929d0e22007c00c803d05d60bc401283f9007e45641cf89b9236100fe2348b81094603b201ec03b294a007c038403b870e007e00e8045039d001e018801728e2020c003801f007641c48489243210600fc0fb904300a2017c2fe80650c7e081c2bf81b904ee27d201dc083003e00c4a3885410076014c8ae86c104320abc0b887d70faa204c3c382e90b520aec8c2879721c236bc01e912480a7020c0188373059e)) (q (ReplayFast.packedGroup 6 0x85c336819d00e6585c23d8dc480f343cc0ce858f08fe189445588c500ee1b22008c0d100e6087c1cd9667033a163c23f8e5a800b01cc0688005043e43cc0ce807900e60344002821f21e60674aa48591034d00163b581c1273e4da4b3e80b524c6220444194250e8218143018601176a205443c87f1109e068c05e80bf000a0f241e5831f06ee14fc06f80dd09260e84008884b10920354148879a81bb0c7c06e83a10022210442488230f36101c19740df838a072412840dd8816208c197840508064d1206ac7ef0fb608b465f825081a301cc06893dd0e1217b2068c07301a210d40319667033a11fc0a9821681a31794ac78887115a069c827832680f311ec113407380e62ec4b3380d480e70344615807916b201cc16f82cb040a181c06088d72786510c4538bf114fa4b8418c816b260a1d245fa40d5833a01e45ac82cb01a230ac2f2807305be081457587cf209e229c09c881506321d2c997937304de09a414481b502b252345f883411d5e29f44488c2280f301e40688c2a80f3009453e82cb040a117403c40d180e601de16f933680e70b2c575807301a2091c93f80770662067203bc2f100ed01ce165820515d601dc17f80d1048e012c18b82f105d606745f587670b220c4c34d80d518121814061900d02de037c45588a9072a1b9446288b50d8a19b43968c2b0bca510c386945314fa01cc61140d5859601dc178819d0b220c5c12381ff05fe035c30c83031fce5744707819e81a32bac5ac80770596081413b82f105d62ec40d78bea80ef2bac03b9667033a0b2c10292c504222fac3fb807984ee2ec203bc06903fd01ce043966917e21ba460c84b10bc61d8c981400f84be012a005d34b0f96003c26d800907c2002c06e8f03037501560fd805511b9007eb3380988033006400f406d81f234e47d38fa121664654775400fa69603e426d84b10ee23ac4879800f00da51c498a815727de524c0a8931b027201cc1f080770e3e309493a80ed20b6005499c89870486574419f807901a2045404140d181922d8c5bf8b9516da182c5c74079833a07940688f7680ef4d2c26d86cf262a03e43b88eb10e5a567401586e500ee01e407d40738ee204fcb31861902461cb2036c00f21e64d2c26d877100da04fc30c80d7128603d40ab949302a204e403990f301321dc49a5830326e203541aa805a81ab03ec07c819d18222fdc2c7847704fa035207ac00f2696136c3b8806d027e250c06b861921e603e400f82b3022e29740159371263a067460880fb17ee163c23b94de80db03e46f5934b0116098c52e8322801f4d2c07c806d262a03d452e959d001e0c8c6f5407994f2089c60983211805003e9a580f90ee203d439686f509d201b498a81d521e6136c00f93ef29260544367823d027201e404c827d001d01e607d80270c0e43cc03c8c5117ee31246298c330ece1a64a4140f5a69601b498a811680db43cc3b8810f00da598c61282fb0aba0f8417a406da696043ca3881510272524c26d93ef0d9e4c6c0ab90f301f21dc47588a5d0e5a5674274802b0dca03d4091836506460e04163819101f25a3c15b825b28e2059415b8e5503ba1f643d092af00da0b2478584371cf9048e9a5813f06660cd428f80151ade44aa087d0f3269603e426d87711d62043c18d82b30e5a13a4a4981510dca096409c80f4822f022c07c8dea821f4d2c07c8771021e158c0458dea821f43cc07c82fb14ba043c1a9944706ae04fa087d34b01f21dc487982fb0e5a1b9427484db1d6209645ae80f581f6009c3038315030623c40ce8be717d229e41138c1118261d9c0de80c10266057407a40ff8b2a0e5a076c1b7053903ae30383ea81d3006408b409f872200c2034c075007300e419582cf1bb5015e2c889848033529400c4045835602c40294019a5d603a400c852502a601d41c886bb153a03b407d8f990f96327200cc2f102a601149af80e900d20b3c03a801904ee05d402880271a9200c407d859101da310454e8023837a548a00cc019059e2974ace8733011a4f54291851f008a01a46af8277062e08ec30980231922027c1f08056813f0b3c1d88dea80470b3c087809f1bd500660118d5f059e03ac13b8045011a052c9ea8523003206cc6af82cf0246233a075c4971bd5008e022808d02964f5429180190836108401181b302a6357c167827702d20f84a1e8a5d09ce03ac46740e980d2357c7f5406984ae0074022845727aa13ec28f852100d203a407f8f07075903fe27d8199024d03a60a6801d008a049c07f808d08ae03a4167933706321d241cf84af09d50e7e6af88ce86df0e6c2f2814682870e6c1b7859502850e7604c80308737051c58a839b05e231cc2c8890100610e6e1cd87cb18d90e6e28081fe873304b42c88092872f08ac086438f848e012a0cad60101f502060ca80808717065430d431b832a0c6a0a3c195028d0a160ca828481f7065407d410d832a04321c3c1951229050e0ca814285eb065417a40c9832a0322079c19501e50dfe0ca8e4086f306541f441d3832a074a119c1950465070e0ca81c2831306540c44371832a10f21b7c1951ae50d9e0ca875281a70654069435d832a34721adc1950c910d660ca896686ab06544dc434f832a307a1a6c1950d990b060ca82c08577065415d42a3832a0a8a1a4c19514550d160ca86508687) (q (ReplayFast.packedGroup 6 0x6c4087827705c204cc13c82c2808b01141b2839c824308a4185411b804a012a08bc36503fd043e03f80e280c71d8c2f1806282171644a5f87430309040e0e0810281ff11ec70b85ac81eb178c1a840df8d1e470206ec6730cee327a068c3170605031e17491ac8177179405d80a0812f091c6ab4013848e012c0098097008a1ad41ce4097812e031c1b74097812e034407c824701ba0a1c7be40dd80261ad4010905681a3004c35a80990662051a04bc0130d6a02640a380f9012e16448de4097812e031e00581fe812f025c0028013028e1d9c1cd8673018e2c24a3d88ab03ea22a2063c12d01123c1c11080b503e6094a04bc0130d6a026407c8089012e3b8c5b440978db6006478940458d6a03fa009d667018e03e400f80130032036c7ed80051fce0dcc0eb82f88027011418b801f018e091c04b9309273a30840f181e1009656c4002851f00260c241af8d9301ae0c0a04bc01f0112578c06d40458112091c1c78045266e1f2c00e9389032e006412a83f306fa3c1c3048243213e14bc150950501a1011606d80990112091c99b80dd012e01146f140dd81b6026407c8089048e006413f8329008b01142f2823e818f07fc005836f05b2036c06e8019018d037600f80f901125822069c2af0105031e07c8089048e49fc6f3409781f202247898eca8113022406980968113031c18080c7048e4e743da87cb1842042c0ed800501120354897824d221d03560448f5c81a7091c134804a818f0bfc06995d1018e1e5c00c92c481a7595c063c0c7048e07ac39a804a81a308d400240cf817a0c5c0158004812f091c04b40c7818e091c0f080c70092091c00c814f19dd031e1238963012f025cae840c3821a0cfc4d68abb037a347a05fc26b009502f615c800481771d8c031c4d904e622c446c93da808f0f841cd402f99fe12c417581bd05b2002c16f8005008e0f84017810d01b601e458e80b305de018c3d388531bde4f4459b8395029101e6086800511fa178c46c8d2880c7002c57d8b0702fe2ca2017c00519fe12c4031800b00e600bc03b88fd1162413c2f3807880e733fc258806319fe12c400580b311fa203c039812505a60b1434d821d03520684315407399fe12c4039407998762e2c3fb8277179501de17787b12019018e0de82d90016018c64480b315de1ea43e08187022a3292031c2d900c60b34039c0b305de1ea43e08187022a03ea031c763037a0b6405985e308ba23f418e8bc90fe6236413b84192af22e52023ccff09620bac16c800b05be01d4002800902a2524c0948047028e0e6c031802f186e31842f188fd0d3e203c458821d0c4900be339802e80c70dfc06d8d2911fa2362023c0750012524c4808cff0efe0b64005800500fe0e5c06d868f2b1a32ec14681fd093648ba002c04701f6001403b83e105b206740398761008e018c00580d31806030c3029127004229e203bc00505b206740238bf70b1e018c0058ae500fe008453c80d306a101ce0398047800a0b640ce8063001601e4023807707c202ec5418c0f05de1ebc458900d15e102ee002800b00ee0ab416c957d0d1e01e42f191c080ef00143e580bb000a0b6403b957d001603e403c868f033a018c1758099069221b491f8bad04ee08ca05dc077000a0b640ce847d00f2163c04c812080ef011c00282d9033a01e43b3806300160e6c54181bd00ee4cac5db827703ca0624a1b4079800a0084002877f0a1e00143e58005066e002c15584d700c606f416c957d033a1d843bf82eb00f2046c16e84eb1d5e59a404383a92bba365a03cc3370166018a03bc00500162bc2039c0050016306a031c00505b2018c5ae800480c7069c0ce80c7040e018c122816080c709dc00280210016087c06381cf0bca03e40f28f7c808f0084002c063044e018c02380732cce0674002933705d62f9c3fb8ae4800b00140318c1a80e701dc0318026800b01dc0318027000a009405d80c1008e181c03981c10ed628ec995807914ee1ff445888bf1c5619a43148215042629d40ce82ed007102ee03981c1008e018c3b5813728a901e6039888928aa018c53c407784ee0016031800516a5018e0028063156601cc0e781c1008e599c0ce847b0b22585c05d80770775018e0318079004a09dc532406380e6131c03c8005017a073c0128062817b011c039876b03824e7ca0580bd004a28ea05ec005156501e6193807900ee01e43b9807308f6132c0df817b008e02ec13b82bf038619b42c882d48177011c0028073039e0cb45594079800a05ec03984cb0d6a13b403c81bf008e4bf444388ad04ee02ec578842d176d02ee35a868f12f201ca03cc68f03ca0eec7d8404780e6599c0ce8769000a03240638025066e09dc16d80c1002302cc0b14005864e001406380b5021a01cc0e082ff0ed2004419b8299099e0aac2848bb524c64cdc442888303520b7c175880b0f820bccaab869b043a0b744a3818480231da435a80c7038200740088885110e202c462925f01c6039403a81a9029e0bcc023869b05ca08741a786ca80231da40e080cf0a1100162f380050962004432b819302da12da008c01100f20bfc00284b10e66066c91b4011800a12c400880bb00e643cc0ce847b05fe50c411386bf14f250f4058857880f343cc0ce859103e60012008c005096201cc17f801121e61ccc33680790692) (ReplayFast.packedGroup 6 0x59a40da8695009e0902023c0130112091c023838503a5011e01e80b10112091c17f80cd125257440568fe7013a047c99282bb028a0e3c009836504be015201ec0130162022400c804700ea02c407187af116200f400080190112091c17f833b0c4a3d447a1820f00c1011e1c8804680c302ec59e4047861e043201ec075000202c40de80e324be221cb33836702f6132400c808901720c3a000c03d048e0bfc3b98fe900020064ace872d008e574404e82bd09f1011e00c8247019e02fcae84001807a0bfc123800104220116ae887730e5a56747f48247013a0af40dd80ce800300f417f801301623fa400b824724fe00c49ce8005012e020c0ed80011d2500f61238c21033602c417f80891efa0c3c2f3810c804f012c008c025002200240868027007a01140fb845f149501160088027007a00240df810d0c0e01144688060808b245c086403d801202840868b3d004a11745224027804a004417f80090ee643cc99b80db05be0bac002802715ee028452281bd007a2cc437c88d30f5a2c8c04580872cd202cc0bf8b00807b43cc06d835d1646057424680a1037a030457b869b125e24ac002810d0c0e0bfc18a8677097e04549618b011fd20c141109305018a1fe43fe87fb025604bc46287c701561b140c086eb0dde162c2c280a8804f4cdc17582df002243cc1ae80db0ee600240868607004a0bfc18a802703ee07e40df869b008a00f44428881118a026c372872d01ee19b423d926c808b12c425c8120807b4bf40864027a66e0bac16f90f301b604340128009018200f40138917120d00f608681c70396248413395c92b99009e99b82eb00221dcc0048025048e0014086860703e6245c15f8d3326d2104c51f8a3d299a3b02008c77f05b2002c00480210a1e0f84258810d01b601bc0028011149624942f18673115222d438c4011821a0b6406d8767000a002c0088061058219cc5284011800a043400580c1037a11740598b1d01ca1e9c3d492e110a61f041328def04422cdc59488931d5e2c1a004c07900120044013966700ca012c01281ef14e1009eb33801100120b0c0328bdb0042018c53840118012009c008966717c6002c5ed4027801201948798140802300240089337000a0bc4013811b14e1009e00482c30ed6133c05982fd022a009a008c0092cce2f8a004c03d008a164402381a50382002403d876700ea012c012807114e602cc26780111fba59f49cf82fd03521d0c2f088850222202c0a78bbf05ca36b408580ff012901c6022803d0b22011c0e080a2808f1ad4280800d05fe0414025802500e1011635a8045008e00340824047807a011409e800b02821644004807507c24b1409881710c0a1a6c172862300090116022804701d6012a023c03d0b22002403a800b004229cc2f18625258a22ac53388c50d360b9414b8004808b00f4004807f00ee0114031800b008d011601e817b0b2201143b982ff0062066c818404580c62f7201ec00900ea00f403f8147009600941418045051e0f84962800505ce01ca022c03d0096009414180b3001201d43b481c1099e004428482fd03522214088880b029e09d434d82e5043a03fc01340098012011401e828f0ed2040c08d8282808b00242c8804b0ece011417f8025014a04f453680f5163e2f743d587a70f5e4cdc46288151162001416f82eb0c5203845dd874302b61b144a38bc0814b0094052807182fa06fc7ee84cf0e86181497e8131110e22b431285e302824cdc16f92f9030a08dc03840a5804a07047cc81a514e6028e99b82df05ae0c92022c6b5009601140128147020a2f147cc8a6880130014051867305ce002c35a802101ba00f414180b3004e1a3c08a80a5001200e40a68e7081bb002c07c8005014619cc35a85e301bd028e00580a30282008406e8a73073601dc1f08bca808f011c5e54123a0c60012063d315018e39348d64085800a411421c8fcb0116021208bc00511e24aec9b840fba66e03ec0a780191cfe4facb338e13017903ee96282a70096009422440eb804a29b206ec2d9001901e606e8ad500f228e40058adb021a0b6406d800d185a2b3456980270ce214d41f08ace80f3037456a800b15b601e426b802680f3037456a82d901b6080c005807915b503760138203021a1dac08d8a390996001408a830d05f9032eb3383190e96037499780ca81bb066c07d87630e1202241b880bd022200741048277172207c45878311067d032e1a2819b000a032c93f84ee81970014b338709033603ec2c18277004a009c99682a301ba134407580cb237503765918c9d187a037449340f181f6327ca7d80f0821f09dc6b14101828e00c400b8359005e0e6205bd6670019010e00481fe801b0d9408b800d026a0d941f98019022e003404c800503b20c1ca3880430f960bdc1c1400d822e00840058365016e050c006835507160292006c117016e011406d822b00a601fc00687ca816f045c5ae8005008a036c08b80210016043c05b82770202048c02980b30355048e09381230249040648d8100821f011406d81170042002c1b28013021e049c0948123024a09dc0d6833f070e09ea092c06514e204945f14129820232b455281bd0bc650da093c05d150e311c092c07f01e9048e30382e1026626340f6869f101a08c4456927b00bd043e02280db06ca004c02980c90526)))) (q (q (ReplayFast.packedGroup 6 0x11c00d8011009e0b9c170827f188e178c0d840078006013400393a901fa4c5c02380111cf64c54024825707de029c1c9404d80064c5c962810e800f011c001805501d201a400280110032006c1b4804f04160a940268213000d01560ab800394b2000a008c25f0021006e12f80fa8013006c004404f84be528a003c00720d50136003903e8097001c83e4043800e432a01ec00720b900e60039092806f001c7994035800e422a018c007212100a600382f8804f01bc001807d000e00a4001814d003200141788027005604648e5833921060e2c0428354804f001c001839b0052051c00c8026805301bc0018005006200a401a90f300260074175802527121fd4610834d00b500d60148003002600d2018c003000a00a4018801321e60074012802b069a059c8e540318052000c018803585d60bc401280ef031d00c6003836f212100aeace823b11e100a6014800303fd00a600182d90201009e2f190908007000c00c80308007054c00180370055000e178802b006a000c002931507260c5c9f782eb29264c6c0a880591f1a0c0c0148027007235c42df878f04c100e602d8017042a2d5c8754029862e4c547c68303072609dc01481e303c2147c290801506c60a541214035805600d401bd39d04ee031a01ac02b000a0c5c001931519fe0bac178949300b23e341a381cd1ae200dc02d905f031604744a89361032a08544cc402b80060d9401595e3004d00ae12f80072bc60be400b80350055000e001803905d60804868400380064c5401cc393258a1e5a019c00725124242001c00705d6016400188e88063001c17c909107863cca015c0070062005c02a904280531e5c918400781f20014015802903aa001c0cd9244800f00ac0038073042209dc01c402b805600a400381d5006601cc2188079000900ce039800500fe0074175813a805700140198431008600aa019c033000e00ac0268e25009e04340ea804b007a097cb3382eb0726036c19e87970ece01ec00e82d1022226b419f80c303e60bf41f08ac2809b001401593990087007401481d500660b449254033805601c4021402b805610c404080048057020c00281d5000e00cc014804d0096097cb33814f00da4254006806100aa43c4015404d83aa3a7400380330052091c92387d91052019403680e7208a382c026807481070014003931b0052020c073818d05a23d72041c08104ee009cb31408180524ec203fc029276201b4218821b212901ee0568fe700aa0dea03cc017041a28da03bc25f21dd01d6014912e805700a4015406d800e005a027c365008500a6036802903aa013c014822500525a3c057825b000a001c0ea8017006244ec0418361056a093cb33800d14aa35f487592e5233501b632f80292cce50ca027c225017900e601383888053001c01c8029048e0844b33804185d60d1486440298072001cb33802902f215dc1a5402980720104b338345000a066c0278029000e075404182b52d4d013e003836c808300e40039667068a0dac020817902a9010601c9667068a066c0068005008200a485b8feb1fe100e6027800703aa00e412380f904220c5c175834704da574201cc07300720c5c0ea80af1d3a013c00382eb2cce4aec006807700ea341c138829f00d901de175865f219101d600281d5022e3fc485b4073800e036201cc0070422013c0ea803901f201cc117952e80e7001c0ea8f2b0501013e02780730cbe00a4027807301da001c0a8407380e6001c14f92c5257501ce003807500e6599c1a292c50d2901d602782230096091c002800703aa01cc0cd9667216e00340418ff10fd65a9a039c04f0446012c12380af03aa3a7405b806d800e075400b95e31fe201ca027c04f00da599c1a280fb0d2901b60ea800707123ed40134041800a01b402081d501f2367c0918007248e1f6441487a1002e380c1ba90eb0b0245aa039ca5521c101b62819190809f001c0ab4039800e0014069801722ba00c41bb81d51e56105a011d6670689001e036838d000a00e4011814d03aa01b403b804f00ca41140cd80750106001c154807280cb0754032404f829a197c178802700a2013ca6681090d1d01de01c8023029a01b41678365000a075485b88f122763fac0418ff100a2009c15a824b009e447a01cc06d000a01d401c82b1266e07a4a3882cf161a3dfa039c3c31eb901c613b802680db008c036966700c101be178800c80db51c414d8247000a008c03a8389021a0acc200800d025a01b401282770232290407990951f32002c142406d804600340ea82b3000a01b40378ff103ce0f4c09f406fa16e0012030c00d0079013e13583e5192100ae0308082804701d40ea800503ae00ac027814d05d60bc4480800d028e01bc08c8023239501be02782f1029a00aca388feb0101013e1c4802b805601d401c8219056600c2015c09f000a51c42c181d505d60bc418b802b009e03e41d2402b829a17f4a51934104de0bec01540659a46020a030c2a921a5013e0ea95f4804716441a68093186e009413b835900460022023c277001100f60098ab8800307ac01e80b1048e0004025824701ae18641088c21273a001406880911eb9000600980b1007a000404482ff008e013c066824706b63df2027c089048e5a3cb338385071e035c30c8735047208440b98345075e0c5c0bb8cc7257a) (ReplayFast.packedGroup 4 0x1a2007c2ff03fe599c00e802700aa066c01a800f14ba0e14038400f85fe003cb33801d004e015400a8035004611ec020401585fe0074013819b000a015400780252b3a3fa400a82eb0476006c145803c805327ec3298d2e803b599c0ff800f000a016c034933700460b9c026400f85fe01cc0029667001e00a4013805503360d141758033219223c400e806300dd00ce17f8919004d00a602d801900d20194046808f00a20c643a58067152a00cc014400facce0bfc0398005001a018404c806d008e009c173805700b2012a001c003001d0186001806080e7000c064407180062262037c003067d01b6001834c80cb000c46d405b8006084202cc00318410156001927e809f000c4d6404d80062b22024c00303bd011e0018b7a8083000c5cb402d800606e2012c0031749008e0018baa803f000c0d6401b80062d9200ac00316dd00460018112800f1794018400380060e240578027003e000e00183910006066c0238003000e1f2c012933725b6008cb33968f0b0613b40af80cb12a203c2003c0030722599c0018007000a4d7c00a831706f20d0c016936d08625a3c52c82eb068e324c1e18deb077e03542048fb0800f001c001968f14b2011c12e81d100ee37aa003c005000610c402088f08007599c0038003266e01a4002801914b2)) (q (ReplayFast.packedGroup 3 0x16c03482e7011a4cdc12480091495005e00680010026003c002800300b601a4046966701b60b8499b8aaf0012311a009c7cb00250056034805a8027003c0028013002e016c00a810c802f004c006800100d6599c0d54013801a03e402d8019000d003e009800d800a01cc006800b05b2003c057802700aa066c15980170092007c33985e30085005e010806f005e005a007c7cb001b001417f800f005a003418b802700060154b33819b068a007c00d80492b3a29744698fe9005211d44e495530055006e007800d05fe009cb33801f0023066c00280550ce600e2006c00f000a013c02d9667001a007c008801585ce) (q (ReplayFast.packedGroup 2 0x66c02a804501f200040139667068a066c002805505d63054004805f020e00ea004c00d01f200040138055016a00da001c0f9000200440134001801e000c00a800d0002022400282e305ce3b8c0fc4003801e0054006800101120014b3380db05c23b8c02e40018f9600340008013001e001400b86b50006) (ReplayFast.packedGroup 1 0x3407c8001004e01540048003000a002c01f85e70061000e0048001001a03e4013966700aa001c0018052800b003407c8001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32639 : (runProg 6 (evenMask 217) (s32639,get4 s32639 0) p32639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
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
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h70 h76 h84 h88 h90 h94 h96 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R (R Z7124 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),Z4832,(R Z7789 u108 108),(R Z964 u84 84)⟩,⟨Z2086,(R Z5550 u90 90),Z2086,Z2086⟩,⟨(R u63 Z2808 63),Z6595,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z163 u12 12),Z3758,Z7237,(R Z163 u12 12)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5113 u90 90),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2263,Z5828,Z2263,Z2263⟩,⟨Z2989,Z6747,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4038,Z7387,(R u65 Z440 65)⟩,⟨Z1491,(R Z5254 u84 84),Z1491,Z1491⟩,⟨Z2454,(R Z6071 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3164 127),Z6872,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4561 u106 106),Z7685,Z693⟩,⟨(R u104 Z1845 104),Z5391,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2636 113),Z6288,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R Z6992 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z7149,(R u65 Z26 65)⟩,⟨Z1023,Z4889,Z7816,Z1023⟩,⟨(R Z2134 u106 106),(R Z5575 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,(R Z6655 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7256,(R u65 Z237 65)⟩,⟨Z1287,Z5178,Z1287,Z1287⟩,⟨Z2338,(R Z5850 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3045 127),Z6771,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4201 u84 84),Z7465,(R Z485 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5293 u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6111,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,(R Z6893 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z4753,(R (R Z7709 u30 30) u94 94),(R u15 Z731 15)⟩,⟨Z1897,Z5412,Z1897,Z1897⟩,⟨Z2678,Z6443,Z2678,Z2678⟩,⟨Z3357,(R Z7015 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z7176,(R u1 Z45 1)⟩,⟨Z1072,(R Z5063 u84 84),Z1072,Z1072⟩,⟨Z2151,(R Z5636 u106 106),Z2151,Z2151⟩,⟨(R u104 Z2902 104),Z6692,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z7286 u108 108),(R u15 Z308 15)⟩,⟨Z1357,(R Z5203 u84 84),Z1357,Z1357⟩,⟨(R u38 Z2356 38),(R (R Z5987 u30 30) u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3091,Z6815,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4266,Z7606,(R u79 Z555 79)⟩,⟨Z1785,(R Z5311 u84 84),Z1785,Z1785⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3238 63),(R Z6914 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4783 u84 84),(R (R Z7732 u30 30) u94 94),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),Z5450,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2717 49),(R (R Z6503 u30 30) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3452,Z7043,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7218,(R u65 Z115 65)⟩,⟨Z1141,Z5086,Z1141,Z1141⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u113 Z2952 113),(R Z6721 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3882,(R (R Z7343 u30 30) u94 94),(R Z375 u40 40)⟩,⟨Z1396,(R (R Z5225 u84 84) u90 90),Z1396,Z1396⟩,⟨Z2390,Z6027,Z2390,Z2390⟩,⟨(R Z3122 u108 108),Z6842,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4362,(R (R Z7637 u30 30) u94 94),(R u15 Z632 15)⟩,⟨Z1815,Z5342,Z1815,Z1815⟩,⟨(R u113 Z2577 113),(R Z6215 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3265 63),(R Z6965 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4808,(R Z7762 u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2061 104),Z5507,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u38 Z2765 38),(R Z6551 u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3505,Z7095,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7129,(R u1 Z9 1)⟩,⟨Z969,Z4844,Z7796,Z969⟩,⟨Z2095,(R Z5562 u90 90),Z2095,Z2095⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z167 u12 12),Z3762,(R (R Z7242 u30 30) u94 94),(R Z167 u12 12)⟩,⟨Z1235,Z5153,Z1235,Z1235⟩,⟨(R Z2267 u12 12),Z5837,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3002,Z6752,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4126,Z7394,(R u65 Z449 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5269 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2478 u40 40),(R (R Z6083 u70 70) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3177,(R Z6876 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z697 u30 30),(R Z4662 u106 106),(R (R Z7691 u30 30) u94 94),(R Z697 u30 30)⟩,⟨Z1854,Z5395,Z1854,Z1854⟩,⟨Z2656,Z6311,Z2656,Z2656⟩,⟨Z3323,(R Z6997 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7159,(R u65 Z32 65)⟩,⟨Z1046,Z4895,(R Z7836 u108 108),Z1046⟩,⟨Z2139,(R Z5582 u90 90),Z2139,Z2139⟩,⟨(R (R Z2884 u24 24) u40 40),Z6667,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3827,Z7264,Z249⟩,⟨Z1296,Z5188,Z1296,Z1296⟩,⟨Z2343,Z5858,Z2343,Z2343⟩,⟨(R u127 Z3056 127),Z6777,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R Z4234 u84 84),(R (R (R Z7583 u30 30) u94 94) u108 108),Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5297 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,(R Z6899 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),Z4764,(R (R Z7720 u30 30) u94 94),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),Z5416,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2685,(R (R Z6452 u30 30) u94 94),Z2685,Z2685⟩,⟨Z3393,(R (R Z7028 u70 70) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,Z7184,(R u65 Z69 65)⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨Z2155,(R Z5665 u106 106),Z2155,Z2155⟩,⟨Z2912,Z6700,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3862,Z7291,(R u79 Z328 79)⟩,⟨Z1369,(R Z5207 u84 84),Z1369,Z1369⟩,⟨Z2360,Z5995,Z2360,Z2360⟩,⟨Z3095,Z6826,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z594 76),Z4290,(R Z7618 u108 108),(R u76 Z594 76)⟩,⟨Z1789,Z5321,Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3248 127),(R Z6920 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4793,(R Z7743 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5486,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2732 113),(R (R (R Z6516 u30 30) u94 94) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,(R Z7048 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7223,(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z5092,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2240 u108 108),Z5783,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2958 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3886,(R (R Z7351 u30 30) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1418 u12 12),(R (R Z5230 u84 84) u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2398 u102 102),(R Z6035 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3128 63),Z6848,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4402 u90 90),(R (R Z7641 u30 30) u94 94),(R u79 Z646 79)⟩,⟨Z1821,Z5350,Z1821,Z1821⟩,⟨(R u49 Z2596 49),Z6227,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R Z6972 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z915 u90 90),Z4812,Z7766,(R Z915 u90 90)⟩,⟨(R u104 Z2065 104),(R Z5515 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u38 Z2773 38),Z6559,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3517,Z7099,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7134,(R u1 Z18 1)⟩,⟨Z978,Z4866,(R Z7808 u108 108),Z978⟩,⟨Z2107,(R (R Z5566 u90 90) u106 106),Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6615,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3767,(R (R Z7246 u30 30) u94 94),(R u76 Z185 76)⟩,⟨Z1254,Z5168,Z1254,Z1254⟩,⟨Z2303,(R Z5841 u106 106),Z2303,Z2303⟩,⟨(R (R Z3015 u90 90) u106 106),Z6756,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4173,(R Z7418 u108 108),Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6092 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4698,(R (R Z7696 u30 30) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u104 Z1863 104),(R Z5399 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2665,Z6339,Z2665,Z2665⟩,⟨Z3327,(R (R Z7004 u70 70) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7165 u108 108),(R u1 Z37 1)⟩,⟨Z1052,Z4901,(R Z7843 u108 108),Z1052⟩,⟨Z2143,(R Z5586 u90 90),Z2143,Z2143⟩,⟨(R u88 Z2889 88),(R Z6675 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z261,Z3831,Z7269,Z261⟩,⟨Z1303,(R Z5193 u84 84),Z1303,Z1303⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨(R u127 Z3063 127),Z6789,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4242 u84 84),(R (R Z7587 u30 30) u94 94),(R u15 Z530 15)⟩,⟨Z1754,(R Z5303 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2536 113),Z6135,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),(R Z6905 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4770 u84 84) u90 90),(R (R (R Z7724 u30 30) u94 94) u108 108),(R u79 Z747 79)⟩,⟨Z1923,(R Z5427 u90 90),Z1923,Z1923⟩,⟨(R Z2695 u84 84),Z6483,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3399,(R Z7033 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7190,Z88⟩,⟨(R Z1099 u24 24),Z5075,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2162,(R Z5768 u106 106),Z2162,Z2162⟩,⟨(R u49 Z2926 49),Z6711,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3871,Z7304,(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5215 u84 84) u106 106),Z1376,Z1376⟩,⟨Z2364,Z6007,Z2364,Z2364⟩,⟨Z3101,(R (R Z6831 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4306,(R Z7623 u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1798,(R Z5332 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2569 113),(R (R Z6192 u30 30) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),(R Z6930 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4797,Z7747,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5490 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6528 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,Z7052,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R (R Z7227 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5100,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2245,Z5787,Z2245,Z2245⟩,⟨Z2977,(R Z6730 u70 70),Z2977,Z2977⟩⟩,⟨⟨Z406,Z3986,(R Z7357 u108 108),Z406⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5234 u84 84) u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6055 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z6855,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4450,Z7651,(R u79 Z657 79)⟩,⟨Z1828,Z5360,Z1828,Z1828⟩,⟨(R u113 Z2621 113),Z6244,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z6983 u30 30) u70 70) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z926,(R (R Z4819 u90 90) u106 106),Z7772,Z926⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5528 u90 90),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2794,Z6567,Z2794,Z2794⟩,⟨Z3528,Z7104,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7140 u108 108),(R u65 Z22 65)⟩,⟨Z985,(R Z4885 u106 106),Z7812,Z985⟩,⟨Z2128,(R (R Z5570 u90 90) u106 106),Z2128,Z2128⟩,⟨(R u127 Z2852 127),Z6623,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3774,(R Z7252 u108 108),(R u1 Z211 1)⟩,⟨(R Z1282 u90 90),(R Z5174 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,(R Z5845 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3024 63),Z6762,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4194 u84 84),(R (R Z7440 u30 30) u94 94),(R Z481 u12 12)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z5289 u84 84),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u49 Z2518 49),(R Z6100 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3202 u30 30),(R Z6885 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4726,(R (R Z7703 u30 30) u94 94),(R u15 Z727 15)⟩,⟨(R u38 Z1874 38),Z5404,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2670,Z6412,Z2670,Z2670⟩,⟨Z3342,(R (R Z7011 u70 70) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7171,(R u1 Z41 1)⟩,⟨Z1063,(R Z5058 u84 84),(R Z7847 u108 108),Z1063⟩,⟨Z2147,Z5629,Z2147,Z2147⟩,⟨(R u88 Z2898 88),(R Z6684 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z268,Z3843,Z7282,Z268⟩,⟨(R Z1311 u30 30),(R Z5198 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨Z3085,Z6810,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4250 u84 84),(R Z7600 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1762 u106 106),(R Z5307 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨(R u63 Z3233 63),(R Z6909 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4779 u84 84),(R (R Z7728 u30 30) u94 94),(R u79 Z753 79)⟩,⟨(R u38 Z1932 38),(R Z5436 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2699 u84 84),(R (R Z6495 u30 30) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3417,Z7037,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7201,(R u1 Z101 1)⟩,⟨(R u88 Z1106 88),Z5082,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2209,(R Z5772 u106 106),Z2209,Z2209⟩,⟨(R u113 Z2940 113),(R Z6715 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z3878,(R Z7338 u108 108),Z349⟩,⟨(R Z1390 u95 95),(R Z5220 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2368 38),Z6015,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3112,(R (R Z6836 u30 30) u94 94),Z3112,Z3112⟩⟩,⟨⟨Z618,Z4322,Z7629,Z618⟩,⟨Z1809,(R Z5336 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6203,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),(R Z6936 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z882,Z4803,Z7758,Z882⟩,⟨(R u104 Z2009 104),Z5503,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2753,Z6539,Z2753,Z2753⟩,⟨Z3495,Z7065,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z148,Z3733,(R Z7233 u108 108),Z148⟩,⟨(R u88 Z1211 88),(R (R Z5108 u90 90) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2253,(R Z5820 u106 106),Z2253,Z2253⟩,⟨Z2982,Z6738,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z426 1),Z4018,Z7369,(R u1 Z426 1)⟩,⟨(R Z1469 u30 30),(R Z5244 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6063 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3153 127),Z6860,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4474,Z7677,Z669⟩,⟨Z1838,Z5379,Z1838,Z1838⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z6988 u30 30) u70 70) u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z939,(R Z4823 u90 90),Z7784,Z939⟩,⟨(R u104 Z2081 104),(R Z5545 u90 90),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2802 u102 102),Z6579,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3539,(R (R Z7119 u30 30) u94 94),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R (R Z7125 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),Z4833,(R Z7790 u108 108),(R Z965 u84 84)⟩,⟨Z2089,(R (R Z5559 u90 90) u106 106),Z2089,Z2089⟩,⟨(R u63 Z2811 63),Z6596,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z164,Z3759,(R (R Z7238 u30 30) u94 94),Z164⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5114 u90 90),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R Z2264 u12 12),Z5833,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2990,Z6748,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R Z7389 u108 108),(R u65 Z441 65)⟩,⟨Z1492,(R Z5255 u84 84),Z1492,Z1492⟩,⟨(R Z2475 u40 40),(R Z6072 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3165 127),Z6873,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4562 u106 106),Z7686,(R Z694 u30 30)⟩,⟨Z1848,Z5392,Z1848,Z1848⟩,⟨Z2647,Z6291,Z2647,Z2647⟩,⟨Z3318,(R Z6993 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7150,(R u65 Z28 65)⟩,⟨Z1025,Z4890,Z7817,Z1025⟩,⟨Z2135,(R Z5577 u90 90),Z2135,Z2135⟩,⟨(R Z2880 u40 40),(R Z6656 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,Z7257,(R u65 Z238 65)⟩,⟨Z1290,Z5179,Z1290,Z1290⟩,⟨Z2339,(R Z5851 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3049 127),(R Z6774 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4202 u84 84),(R (R Z7567 u30 30) u94 94),(R u76 Z486 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5294 u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z6112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R Z6895 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),(R Z4754 u90 90),(R (R Z7710 u30 30) u94 94),(R u15 Z732 15)⟩,⟨Z1911,Z5413,Z1911,Z1911⟩,⟨Z2679,Z6444,Z2679,Z2679⟩,⟨Z3359,(R (R Z7022 u70 70) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R (R Z7177 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z1074,(R (R Z5066 u84 84) u106 106),Z1074,Z1074⟩,⟨Z2152,Z5640,Z2152,Z2152⟩,⟨(R u88 Z2903 88),Z6695,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3859,Z7287,(R u15 Z309 15)⟩,⟨Z1363,(R Z5204 u84 84),Z1363,Z1363⟩,⟨(R u38 Z2357 38),(R (R Z5988 u30 30) u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3092,Z6817,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4274,(R Z7607 u108 108),(R u79 Z556 79)⟩,⟨Z1786,(R Z5312 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),(R Z6915 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z811,(R Z4785 u90 90),(R Z7736 u108 108),Z811⟩,⟨(R u38 Z1943 38),(R Z5466 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2719 49),(R (R Z6504 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3454,Z7044,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7219,(R u65 Z116 65)⟩,⟨Z1142,Z5087,Z1142,Z1142⟩,⟨(R Z2236 u108 108),Z5779,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2953 113),(R Z6722 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3883,(R (R (R Z7348 u30 30) u94 94) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5227 u84 84) u90 90),Z1398,Z1398⟩,⟨(R (R Z2395 u102 102) u106 106),Z6028,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3123 u108 108),(R Z6843 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4366,(R (R (R Z7638 u30 30) u94 94) u108 108),(R u15 Z633 15)⟩,⟨Z1817,(R Z5345 u106 106),Z1817,Z1817⟩,⟨Z2593,(R Z6216 u108 108),Z2593,Z2593⟩,⟨(R u63 Z3266 63),(R (R Z6966 u70 70) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4809,Z7763,(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2062 104),Z5508,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u38 Z2767 38),(R Z6552 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3506,(R (R Z7096 u30 30) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7131,(R u1 Z12 1)⟩,⟨Z972,(R Z4861 u106 106),(R Z7803 u108 108),Z972⟩,⟨Z2102,(R Z5563 u90 90),Z2102,Z2102⟩,⟨(R u127 Z2834 127),Z6608,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z172 76),Z3763,(R (R (R Z7243 u30 30) u94 94) u108 108),(R u76 Z172 76)⟩,⟨Z1236,Z5154,Z1236,Z1236⟩,⟨(R Z2268 u12 12),(R Z5838 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3012 u106 106),(R (R Z6753 u30 30) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4138,Z7395,(R u65 Z450 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5270 u84 84) u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2479 u40 40),(R (R Z6084 u70 70) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3182,(R Z6877 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z704,Z4680,(R (R (R Z7692 u30 30) u94 94) u108 108),Z704⟩,⟨(R u104 Z1856 104),Z5396,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2658,Z6312,Z2658,Z2658⟩,⟨Z3324,(R Z6998 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7160,(R u65 Z34 65)⟩,⟨Z1048,Z4896,Z7837,Z1048⟩,⟨Z2140,(R Z5583 u90 90),Z2140,Z2140⟩,⟨(R (R Z2885 u24 24) u40 40),Z6668,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z3828,Z7266,(R u38 Z251 38)⟩,⟨Z1297,Z5189,Z1297,Z1297⟩,⟨Z2344,Z5860,Z2344,Z2344⟩,⟨(R u127 Z3057 127),Z6778,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4237 u84 84),(R (R Z7584 u30 30) u94 94),(R u15 Z524 15)⟩,⟨Z1712,(R Z5299 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R Z6128 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R Z6900 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z737 15),Z4766,(R (R Z7721 u30 30) u94 94),(R u15 Z737 15)⟩,⟨(R Z1919 u102 102),Z5417,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2687,Z6455,Z2687,Z2687⟩,⟨Z3394,(R (R Z7029 u70 70) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z7185,(R u65 Z70 65)⟩,⟨Z1083,(R Z5072 u84 84),Z1083,Z1083⟩,⟨Z2156,(R Z5690 u106 106),Z2156,Z2156⟩,⟨(R u49 Z2917 49),Z6703,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z7292,(R u79 Z331 79)⟩,⟨Z1370,(R (R Z5208 u84 84) u90 90),Z1370,Z1370⟩,⟨Z2361,Z5996,Z2361,Z2361⟩,⟨Z3096,Z6827,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4294,Z7619,(R u76 Z599 76)⟩,⟨Z1791,(R Z5327 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6171,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z6921 u30 30) u70 70) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4794,Z7744,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5487,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2733 113),(R (R Z6520 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z7049,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7224,(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z5095 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨Z2961,(R Z6727 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u104 Z386 104),(R Z3907 u84 84),(R (R Z7352 u30 30) u94 94),(R u104 Z386 104)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5231 u84 84) u90 90),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6040 u70 70),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3136 63),Z6850,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4406 u90 90),(R (R Z7642 u30 30) u94 94),(R u79 Z647 79)⟩,⟨Z1822,Z5353,Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z6228,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6979 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R Z4813 u90 90),Z7767,Z917⟩,⟨(R u104 Z2066 104),(R Z5517 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2781,Z6560,Z2781,Z2781⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,Z7135,(R u65 Z19 65)⟩,⟨Z979,Z4877,(R Z7809 u108 108),Z979⟩,⟨Z2108,(R (R Z5567 u90 90) u106 106),Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3769,(R (R Z7247 u30 30) u94 94),(R Z190 u84 84)⟩,⟨Z1259,Z5170,Z1259,Z1259⟩,⟨Z2318,(R Z5842 u106 106),Z2318,Z2318⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6759 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z469,Z4174,(R (R Z7423 u30 30) u94 94),Z469⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5275 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6095 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3199 u30 30),Z6881,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),Z4710,(R (R Z7697 u30 30) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R Z1868 u108 108),(R Z5400 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2666,Z6344,Z2666,Z2666⟩,⟨Z3328,(R Z7006 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7166 u108 108),(R u1 Z38 1)⟩,⟨Z1053,Z4902,(R Z7844 u108 108),Z1053⟩,⟨Z2144,(R Z5610 u106 106),Z2144,Z2144⟩,⟨(R u88 Z2892 88),(R Z6676 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u38 Z262 38),Z3832,Z7270,(R u38 Z262 38)⟩,⟨Z1304,(R (R Z5194 u84 84) u90 90),Z1304,Z1304⟩,⟨Z2349,Z5882,Z2349,Z2349⟩,⟨Z3068,Z6791,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R Z4245 u84 84),Z7596,(R u15 Z531 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5304 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2537 113),Z6136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),(R (R (R Z6906 u30 30) u70 70) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4771 u84 84),(R (R (R Z7725 u30 30) u94 94) u108 108),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),(R Z5428 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2696 u84 84),Z6488,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3403,(R Z7034 u70 70),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R (R Z7191 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5078,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨(R u49 Z2929 49),Z6712,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R (R Z7321 u30 30) u94 94),(R u79 Z343 79)⟩,⟨Z1387,(R Z5217 u84 84),Z1387,Z1387⟩,⟨(R u38 Z2365 38),Z6008,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3106,(R (R Z6833 u30 30) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4310,(R Z7624 u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1799,(R (R Z5333 u90 90) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2570 113),Z6196,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),(R Z6931 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4798,(R Z7754 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5491 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2744 113),(R (R Z6532 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,(R (R Z7057 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3726,Z7229,Z139⟩,⟨Z1171,Z5101,Z1171,Z1171⟩,⟨Z2247,Z5788,Z2247,Z2247⟩,⟨Z2978,Z6731,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),(R Z3994 u90 90),Z7359,(R u1 Z411 1)⟩,⟨Z1447,(R Z5237 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6056 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3149,Z6857,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z658 79),Z4454,Z7659,(R u79 Z658 79)⟩,⟨Z1832,(R Z5375 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2622 113),(R (R Z6252 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R (R Z6984 u30 30) u70 70) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z934,(R Z4820 u90 90),Z7773,Z934⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5529 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2797,Z6568,Z2797,Z2797⟩,⟨Z3533,Z7106,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7142,(R u65 Z23 65)⟩,⟨Z986,(R Z4886 u106 106),Z7813,Z986⟩,⟨(R Z2130 u106 106),(R (R Z5571 u90 90) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,Z6624,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),Z3793,Z7253,(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),(R Z5175 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2328,(R Z5847 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3025 63),Z6763,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4197 u84 84) u90 90),(R (R Z7441 u30 30) u94 94),(R Z482 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2522 49),Z6103,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3203 u30 30),(R Z6888 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z728 15),Z4730,(R (R Z7704 u30 30) u94 94),(R u15 Z728 15)⟩,⟨(R u38 Z1879 38),Z5405,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2671,Z6420,Z2671,Z2671⟩,⟨Z3345,(R Z7012 u70 70),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7172,(R u1 Z42 1)⟩,⟨Z1064,(R (R Z5059 u84 84) u90 90),(R Z7848 u108 108),Z1064⟩,⟨Z2148,Z5631,Z2148,Z2148⟩,⟨(R u104 Z2899 104),(R Z6687 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z300,Z3847,(R Z7283 u108 108),Z300⟩,⟨Z1341,(R Z5200 u84 84),Z1341,Z1341⟩,⟨(R u38 Z2353 38),Z5960,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3086,Z6812,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4254,Z7601,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5308 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2542 49),(R Z6151 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),(R Z6911 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4780 u84 84),(R (R Z7729 u30 30) u94 94),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u38 Z1933 38),Z5439,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2700,(R (R Z6496 u30 30) u94 94),Z2700,Z2700⟩,⟨Z3418,Z7040,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,Z7215,(R u1 Z103 1)⟩,⟨(R u88 Z1115 88),Z5083,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2212,(R Z5773 u106 106),Z2212,Z2212⟩,⟨(R u113 Z2943 113),(R Z6716 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z3879,Z7339,Z353⟩,⟨(R Z1392 u95 95),(R Z5221 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2377,Z6019,Z2377,Z2377⟩,⟨Z3115,(R (R Z6837 u30 30) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R Z4341 u106 106),Z7631,(R u15 Z621 15)⟩,⟨Z1812,(R Z5337 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2574 113),Z6204,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3260 127),(R Z6945 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z887,Z4805,(R Z7759 u108 108),Z887⟩,⟨(R u104 Z2010 104),Z5504,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2755,Z6540,Z2755,Z2755⟩,⟨Z3496,Z7067,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z153,Z3735,Z7234,Z153⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5109 u90 90),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2254,(R Z5821 u106 106),Z2254,Z2254⟩,⟨Z2984,Z6742,Z2984,Z2984⟩⟩,⟨⟨Z429,(R Z4022 u106 106),Z7371,Z429⟩,⟨(R Z1470 u30 30),(R Z5246 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6064 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3154 127),Z6861,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4498,(R Z7679 u108 108),Z671⟩,⟨(R Z1839 u40 40),Z5380,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2633 113),(R Z6275 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z6989 u30 30) u70 70) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z940,(R Z4824 u90 90),Z7786,Z940⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5547 u90 90),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2803 u102 102),(R Z6583 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3540,(R (R Z7120 u30 30) u94 94),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z7126 u30 30) u94 94),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z4836,Z7794,(R Z966 u84 84)⟩,⟨Z2090,(R Z5560 u90 90),Z2090,Z2090⟩,⟨(R u63 Z2814 63),Z6599,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z165 u12 12),Z3760,(R (R Z7239 u30 30) u94 94),(R Z165 u12 12)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5120 u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2265 u12 12),Z5835,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2991,Z6749,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u84 84),(R Z7391 u108 108),(R u65 Z446 65)⟩,⟨Z1493,(R Z5256 u84 84),Z1493,Z1493⟩,⟨(R Z2476 u40 40),(R Z6079 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3166 127),(R Z6874 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4638,(R (R Z7688 u30 30) u94 94),(R Z695 u30 30)⟩,⟨(R u104 Z1850 104),Z5393,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2652,Z6292,Z2652,Z2652⟩,⟨Z3319,(R Z6995 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7151,(R u65 Z29 65)⟩,⟨Z1026,Z4892,(R Z7833 u108 108),Z1026⟩,⟨Z2137,(R Z5579 u90 90),Z2137,Z2137⟩,⟨(R (R Z2882 u24 24) u40 40),Z6660,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7260 u108 108),(R u65 Z239 65)⟩,⟨Z1291,Z5181,Z1291,Z1291⟩,⟨Z2340,(R Z5852 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3050 127),Z6775,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4206 u84 84),(R (R Z7578 u30 30) u94 94),(R u76 Z496 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5295 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6117,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,(R (R Z6896 u70 70) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z733 15),Z4758,(R (R Z7711 u30 30) u94 94),(R u15 Z733 15)⟩,⟨Z1912,Z5414,Z1912,Z1912⟩,⟨Z2681,Z6448,Z2681,Z2681⟩,⟨Z3378,(R Z7026 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,Z7180,(R u65 Z64 65)⟩,⟨Z1075,(R Z5069 u84 84),Z1075,Z1075⟩,⟨Z2153,Z5650,Z2153,Z2153⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6696,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7289,(R u15 Z317 15)⟩,⟨Z1364,(R Z5205 u84 84),Z1364,Z1364⟩,⟨Z2358,Z5991,Z2358,Z2358⟩,⟨Z3093,(R (R Z6818 u30 30) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),Z4276,Z7609,(R u79 Z557 79)⟩,⟨Z1787,(R Z5313 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),(R Z6916 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4789,Z7739,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1944 38),Z5469,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2727 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,Z7045,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7221,(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z5088 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),Z5780,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6723 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3884,(R (R Z7349 u30 30) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1403,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1403,Z1403⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6031 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3124,Z6846,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R Z4370 u90 90),(R (R Z7639 u30 30) u94 94),(R u15 Z634 15)⟩,⟨Z1818,Z5348,Z1818,Z1818⟩,⟨Z2594,Z6219,Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R Z6967 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z913 u84 84),Z4810,Z7764,(R Z913 u84 84)⟩,⟨(R u104 Z2063 104),(R Z5511 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2768,Z6555,Z2768,Z2768⟩,⟨Z3508,Z7097,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R Z7132 u108 108),(R u1 Z15 1)⟩,⟨Z973,Z4864,Z7805,Z973⟩,⟨Z2104,(R Z5564 u90 90),Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R Z6611 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z176 76),Z3764,(R (R Z7244 u30 30) u94 94),(R u76 Z176 76)⟩,⟨Z1238,Z5155,Z1238,Z1238⟩,⟨Z2295,(R Z5839 u106 106),Z2295,Z2295⟩,⟨(R Z3013 u90 90),Z6754,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,Z7396,(R u65 Z452 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5272 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u104 Z2494 104),(R Z6087 u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3183,Z6878,Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),Z4688,(R (R Z7694 u30 30) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R u104 Z1857 104),(R Z5397 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2661,Z6315,Z2661,Z2661⟩,⟨Z3325,(R Z6999 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7163 u108 108),Z35⟩,⟨Z1049,Z4899,Z7839,Z1049⟩,⟨Z2141,(R Z5584 u90 90),Z2141,Z2141⟩,⟨Z2886,Z6671,Z2886,Z2886⟩⟩,⟨⟨(R u38 Z256 38),Z3829,(R Z7267 u108 108),(R u38 Z256 38)⟩,⟨Z1298,Z5190,Z1298,Z1298⟩,⟨Z2345,Z5862,Z2345,Z2345⟩,⟨(R u127 Z3061 127),(R (R Z6782 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4238 u84 84),(R (R Z7585 u30 30) u94 94),(R u15 Z525 15)⟩,⟨(R u38 Z1723 38),(R Z5300 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3225 u94 94),(R Z6901 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4768 u84 84),(R (R Z7722 u30 30) u94 94),(R u15 Z739 15)⟩,⟨(R Z1920 u102 102),(R Z5421 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2690,Z6456,Z2690,Z2690⟩,⟨Z3395,(R (R Z7030 u70 70) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7186,(R u65 Z71 65)⟩,⟨Z1086,Z5073,Z1086,Z1086⟩,⟨Z2157,(R Z5761 u106 106),Z2157,Z2157⟩,⟨(R u49 Z2920 49),Z6704,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,Z7294,(R u79 Z334 79)⟩,⟨Z1371,(R Z5212 u84 84),Z1371,Z1371⟩,⟨(R u38 Z2362 38),Z5999,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3097,(R (R Z6829 u30 30) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z605 76),Z4298,Z7620,(R u76 Z605 76)⟩,⟨Z1796,(R Z5328 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2551 49),Z6184,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3250 127),(R Z6922 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4795,Z7745,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z5488 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R (R Z6523 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,Z7050,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7225,(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),Z5098,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2243,Z5785,Z2243,Z2243⟩,⟨Z2965,(R Z6728 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3978,Z7353,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u96 Z1427 96),(R (R Z5232 u84 84) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6043 u70 70),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R Z6851 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4410 u90 90),Z7646,(R u79 Z648 79)⟩,⟨Z1826,(R Z5356 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2598 49),Z6231,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z6980 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,(R Z4814 u90 90),Z7768,Z922⟩,⟨(R u104 Z2073 104),(R Z5518 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2788,Z6563,Z2788,Z2788⟩,⟨Z3524,(R Z7102 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7136,(R u65 Z20 65)⟩,⟨Z980,Z4879,(R Z7810 u108 108),Z980⟩,⟨Z2109,(R (R Z5568 u90 90) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,Z7249,(R u1 Z200 1)⟩,⟨Z1260,(R Z5172 u106 106),Z1260,Z1260⟩,⟨Z2319,(R Z5843 u106 106),Z2319,Z2319⟩,⟨(R (R Z3017 u90 90) u106 106),Z6760,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z478,Z4175,Z7432,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5276 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6096 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3200 u30 30),Z6882,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z4714,(R (R (R Z7700 u30 30) u94 94) u108 108),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨Z1871,(R Z5401 u106 106),Z1871,Z1871⟩,⟨Z2667,Z6347,Z2667,Z2667⟩,⟨Z3335,(R Z7008 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7167,(R u1 Z39 1)⟩,⟨Z1057,Z4903,(R Z7845 u108 108),Z1057⟩,⟨Z2145,Z5614,Z2145,Z2145⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6679 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u38 Z263 38),Z3841,Z7271,(R u38 Z263 38)⟩,⟨Z1308,(R Z5195 u84 84),Z1308,Z1308⟩,⟨(R u38 Z2350 38),Z5930,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3071,(R (R Z6807 u30 30) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4246 u84 84),Z7597,(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5305 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2538 113),Z6139,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3229 u94 94),(R Z6907 u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4774 u84 84),(R (R (R Z7726 u30 30) u94 94) u108 108),(R u79 Z750 79)⟩,⟨(R u38 Z1930 38),(R Z5429 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2697 u84 84),Z6491,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3412,(R Z7035 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z7192,(R u1 Z91 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5080,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2191,(R Z5770 u106 106),Z2191,Z2191⟩,⟨(R u49 Z2932 49),(R Z6713 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,Z7329,(R u79 Z344 79)⟩,⟨(R Z1388 u95 95),(R Z5218 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2366 38),(R Z6011 u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3108,(R (R (R Z6834 u30 30) u94 94) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z4314 u90 90),(R Z7626 u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1800,(R Z5334 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2571 113),Z6199,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3255 127),(R Z6934 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4799 u90 90),Z7755,Z864⟩,⟨(R u104 Z2006 104),(R Z5492 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2745 113),Z6535,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,Z7058,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z7230,Z141⟩,⟨(R Z1181 u95 95),(R Z5102 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2248,(R Z5817 u106 106),Z2248,Z2248⟩,⟨Z2980,Z6735,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z414 1),Z3998,Z7361,(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5240 u84 84) u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6059 u30 30) u70 70) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6858 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4458,Z7664,(R u79 Z659 79)⟩,⟨Z1833,Z5376,Z1833,Z1833⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6986 u30 30) u70 70) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z935,(R Z4821 u90 90),Z7775,Z935⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5530 u90 90),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2800 u102 102),Z6571,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3534,(R (R Z7107 u30 30) u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7144,(R u65 Z24 65)⟩,⟨Z990,(R Z4887 u106 106),Z7814,Z990⟩,⟨(R Z2131 u106 106),(R Z5573 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6627,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7254,(R u65 Z232 65)⟩,⟨(R Z1285 u90 90),(R Z5176 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2329,(R Z5848 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3031 63),Z6767,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4198 u84 84) u90 90),(R (R Z7442 u30 30) u94 94),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R (R (R Z6890 u30 30) u70 70) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z729 15),(R Z4751 u84 84),(R (R Z7706 u30 30) u94 94),(R u15 Z729 15)⟩,⟨(R u38 Z1880 38),Z5406,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2672,Z6428,Z2672,Z2672⟩,⟨Z3351,(R Z7013 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7173,(R u1 Z43 1)⟩,⟨Z1070,(R Z5060 u84 84),Z7850,Z1070⟩,⟨Z2149,(R Z5634 u106 106),Z2149,Z2149⟩,⟨(R u88 Z2900 88),(R Z6688 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7284 u108 108),(R u15 Z302 15)⟩,⟨Z1343,(R (R Z5201 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2354,Z5963,Z2354,Z2354⟩,⟨Z3087,(R Z6813 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u90 90),Z7602,(R u79 Z550 79)⟩,⟨Z1765,(R Z5309 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6152 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),(R (R Z6912 u70 70) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4781 u84 84),(R (R Z7730 u30 30) u94 94),(R u15 Z760 15)⟩,⟨(R u38 Z1934 38),Z5440,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2706 49),(R (R Z6499 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,Z7041,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R (R Z7216 u30 30) u94 94),(R u1 Z104 1)⟩,⟨(R (R Z1127 u70 70) u94 94),Z5084,(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2214,Z5774,Z2214,Z2214⟩,⟨(R u113 Z2946 113),(R Z6719 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,Z3880,Z7340,Z354⟩,⟨(R Z1393 u95 95),(R (R Z5222 u84 84) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,Z6023,Z2378,Z2378⟩,⟨(R Z3118 u108 108),(R (R Z6838 u30 30) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4343 u106 106),(R (R Z7633 u30 30) u94 94),(R u15 Z622 15)⟩,⟨Z1813,(R Z5338 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z6211,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z6960 u30 30) u70 70) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z888,(R Z4806 u106 106),(R Z7760 u108 108),Z888⟩,⟨(R u104 Z2013 104),Z5505,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u38 Z2756 38),Z6547,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3498,Z7069,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z154,Z3739,Z7235,Z154⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5111 u90 90),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2256,Z5823,Z2256,Z2256⟩,⟨Z2986,(R Z6743 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),Z4030,Z7374,(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),(R Z5248 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6067 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3162 127),Z6862,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4502,Z7682,Z689⟩,⟨(R Z1840 u40 40),Z5381,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2634 113),(R Z6276 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z6990 u30 30) u70 70) u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z941,(R Z4825 u90 90),(R Z7787 u108 108),Z941⟩,⟨Z2083,(R Z5548 u90 90),Z2083,Z2083⟩,⟨(R Z2804 u102 102),Z6587,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3542,(R (R Z7122 u30 30) u94 94),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z7127 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z4842 u106 106),Z7795,(R Z967 u84 84)⟩,⟨Z2093,(R Z5561 u90 90),Z2093,Z2093⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z166 u12 12),Z3761,(R (R Z7240 u30 30) u94 94),(R Z166 u12 12)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5125,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2266 u12 12),Z5836,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2992,Z6751,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),(R Z4123 u84 84),Z7392,(R u65 Z447 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5257 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2477,(R Z6080 u70 70),Z2477,Z2477⟩,⟨Z3175,(R Z6875 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z696 u30 30),(R Z4652 u106 106),(R (R Z7689 u30 30) u94 94),(R Z696 u30 30)⟩,⟨(R u104 Z1851 104),Z5394,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2655,(R (R Z6308 u30 30) u94 94),Z2655,Z2655⟩,⟨Z3320,(R (R Z6996 u70 70) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7158 u108 108),(R u65 Z31 65)⟩,⟨Z1027,Z4894,(R Z7834 u108 108),Z1027⟩,⟨Z2138,(R Z5581 u90 90),Z2138,Z2138⟩,⟨(R (R Z2883 u24 24) u40 40),Z6663,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z244 u70 70),Z3826,Z7262,(R Z244 u70 70)⟩,⟨Z1292,Z5183,Z1292,Z1292⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨(R u127 Z3051 127),Z6776,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4214 u84 84),(R (R Z7580 u30 30) u94 94),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5296 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),Z6119,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R Z6898 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),(R Z4761 u106 106),(R (R (R Z7718 u30 30) u94 94) u108 108),(R u15 Z734 15)⟩,⟨Z1913,Z5415,Z1913,Z1913⟩,⟨Z2684,(R (R Z6451 u30 30) u94 94),Z2684,Z2684⟩,⟨Z3392,(R (R Z7027 u70 70) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R Z7183 u108 108),(R u65 Z65 65)⟩,⟨Z1076,(R Z5070 u84 84),Z1076,Z1076⟩,⟨Z2154,Z5652,Z2154,Z2154⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6699,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7290,(R u15 Z320 15)⟩,⟨Z1366,(R Z5206 u84 84),Z1366,Z1366⟩,⟨(R u38 Z2359 38),Z5992,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3094,(R Z6824 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z593 76),Z4282,Z7611,(R u76 Z593 76)⟩,⟨Z1788,(R Z5320 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2548 49),Z6164,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),(R Z6917 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4792 u106 106),Z7740,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5481 u106 106),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2731 113),(R (R (R Z6515 u30 30) u94 94) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7222 u108 108),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z5089,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),Z5781,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6725 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3885,(R (R Z7350 u30 30) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1409,(R (R Z5229 u84 84) u90 90),Z1409,Z1409⟩,⟨(R Z2397 u106 106),(R Z6032 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3127 63),Z6847,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4374 u90 90),(R (R Z7640 u30 30) u94 94),(R u79 Z645 79)⟩,⟨Z1820,Z5349,Z1820,Z1820⟩,⟨(R u49 Z2595 49),Z6223,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z6971 u30 30) u70 70) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4811,Z7765,(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2064 104),(R (R Z5514 u90 90) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u38 Z2769 38),Z6556,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3512,Z7098,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,Z7133,(R u1 Z16 1)⟩,⟨Z974,Z4865,Z7807,Z974⟩,⟨Z2105,(R Z5565 u90 90),Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z6612 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z182 76),Z3765,(R (R Z7245 u30 30) u94 94),(R u76 Z182 76)⟩,⟨Z1239,Z5166,Z1239,Z1239⟩,⟨Z2300,(R Z5840 u106 106),Z2300,Z2300⟩,⟨(R (R Z3014 u90 90) u106 106),Z6755,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4168,(R (R Z7412 u30 30) u94 94),Z455⟩,⟨(R Z1499 u95 95),(R Z5273 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6091 u70 70),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3194,Z6879,Z3194,Z3194⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4692,(R (R Z7695 u30 30) u94 94),(R (R Z719 u70 70) u80 80)⟩,⟨Z1860,(R Z5398 u106 106),Z1860,Z1860⟩,⟨Z2664,(R Z6331 u108 108),Z2664,Z2664⟩,⟨Z3326,(R Z7000 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7164 u108 108),(R u1 Z36 1)⟩,⟨Z1051,Z4900,Z7841,Z1051⟩,⟨Z2142,(R Z5585 u90 90),Z2142,Z2142⟩,⟨(R u104 Z2888 104),Z6672,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z258,Z3830,Z7268,Z258⟩,⟨Z1302,Z5192,Z1302,Z1302⟩,⟨Z2347,Z5870,Z2347,Z2347⟩,⟨(R u127 Z3062 127),Z6785,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4239 u84 84),(R (R Z7586 u30 30) u94 94),(R u15 Z529 15)⟩,⟨Z1736,(R Z5301 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3226 u94 94),(R Z6904 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4769 u84 84),(R (R (R Z7723 u30 30) u94 94) u108 108),(R u15 Z741 15)⟩,⟨(R Z1922 u102 102),(R (R Z5424 u90 90) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2694,Z6464,Z2694,Z2694⟩,⟨Z3397,(R Z7032 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3672,Z7187,(R Z87 u70 70)⟩,⟨Z1095,(R Z5074 u90 90),Z1095,Z1095⟩,⟨Z2159,Z5762,Z2159,Z2159⟩,⟨(R u49 Z2921 49),Z6707,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7296 u30 30) u94 94),(R u79 Z340 79)⟩,⟨Z1375,(R Z5214 u84 84),Z1375,Z1375⟩,⟨(R u38 Z2363 38),Z6000,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3099,(R (R Z6830 u30 30) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4302,Z7622,(R (R u76 Z612 76) u80 80)⟩,⟨Z1797,(R Z5330 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2568 113),(R (R Z6191 u30 30) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3251 127),(R Z6929 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4796,Z7746,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5489 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z6527 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3464,Z7051,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7226,(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z5099,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2244,Z5786,Z2244,Z2244⟩,⟨Z2969,(R Z6729 u70 70),Z2969,Z2969⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3982 u84 84),Z7356,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u76 Z1430 76),(R (R Z5233 u84 84) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z6052 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3138 63),Z6854,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4422,Z7649,(R u79 Z656 79)⟩,⟨Z1827,Z5359,Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z6232,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z6982 u30 30) u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z925,(R Z4816 u90 90),(R Z7771 u108 108),Z925⟩,⟨(R u104 Z2074 104),(R Z5519 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2790,Z6564,Z2790,Z2790⟩,⟨Z3525,Z7103,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7139,(R u65 Z21 65)⟩,⟨Z984,(R Z4883 u106 106),(R Z7811 u108 108),Z984⟩,⟨Z2122,(R (R Z5569 u90 90) u106 106),Z2122,Z2122⟩,⟨(R u127 Z2849 127),Z6620,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,Z7251,(R u1 Z201 1)⟩,⟨Z1280,(R Z5173 u106 106),Z1280,Z1280⟩,⟨Z2326,(R Z5844 u106 106),Z2326,Z2326⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),(R Z4190 u84 84),(R (R (R Z7439 u30 30) u94 94) u108 108),(R Z480 u12 12)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5285 u84 84) u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2515 49),(R Z6099 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3201 u30 30),(R Z6884 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4722,(R (R Z7702 u30 30) u94 94),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),(R Z5402 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2668,(R (R Z6408 u30 30) u94 94),Z2668,Z2668⟩,⟨Z3341,(R Z7010 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7169,(R u1 Z40 1)⟩,⟨Z1058,(R Z5057 u84 84),(R Z7846 u108 108),Z1058⟩,⟨Z2146,Z5615,Z2146,Z2146⟩,⟨(R u104 Z2897 104),(R Z6683 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3842,(R Z7278 u108 108),(R u38 Z267 38)⟩,⟨(R Z1310 u30 30),(R Z5196 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2351,(R Z5955 u70 70),Z2351,Z2351⟩,⟨Z3079,Z6809,Z3079,Z3079⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4247 u84 84),Z7599,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1761 u102 102),(R Z5306 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3232 63),(R Z6908 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4777 u84 84) u106 106),(R (R Z7727 u30 30) u94 94),(R u79 Z751 79)⟩,⟨(R u38 Z1931 38),(R Z5430 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2698 u84 84),Z6492,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3413,(R Z7036 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7199,(R u1 Z92 1)⟩,⟨(R u88 Z1103 88),(R Z5081 u106 106),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2197,(R Z5771 u106 106),Z2197,Z2197⟩,⟨Z2935,(R Z6714 u70 70),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R (R Z7332 u30 30) u94 94),(R u79 Z346 79)⟩,⟨(R Z1389 u95 95),(R Z5219 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2367,(R Z6012 u108 108),Z2367,Z2367⟩,⟨Z3110,(R (R Z6835 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4318,Z7627,(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1808,(R Z5335 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6200,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z6935 u30 30) u70 70) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z875,Z4800,Z7756,Z875⟩,⟨(R u104 Z2007 104),(R Z5493 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2750,Z6536,Z2750,Z2750⟩,⟨Z3493,Z7062,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3730,Z7232,Z147⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z5105 u90 90),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2250,(R Z5819 u106 106),Z2250,Z2250⟩,⟨Z2981,(R (R Z6737 u30 30) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7367,(R u1 Z415 1)⟩,⟨Z1465,(R Z5243 u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6060 u30 30) u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3152 127),Z6859,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4462,Z7666,(R u79 Z660 79)⟩,⟨Z1834,Z5378,Z1834,Z1834⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R (R (R (R Z6987 u30 30) u70 70) u94 94) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z936,(R Z4822 u90 90),(R Z7782 u108 108),Z936⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5544 u90 90) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2801,Z6572,Z2801,Z2801⟩,⟨Z3536,(R (R Z7118 u30 30) u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7147 u108 108),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R Z4888 u106 106),Z7815,(R Z995 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5574 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2860,Z6628,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z7255,(R u65 Z233 65)⟩,⟨(R Z1286 u90 90),(R Z5177 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2330,(R Z5849 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3037 63),(R (R Z6768 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R (R Z4199 u84 84) u90 90),(R (R Z7443 u30 30) u94 94),Z484⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5292 u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,(R Z6891 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),Z4752,(R (R (R Z7707 u30 30) u94 94) u108 108),(R u15 Z730 15)⟩,⟨Z1887,Z5409,Z1887,Z1887⟩,⟨Z2673,(R Z6432 u108 108),Z2673,Z2673⟩,⟨Z3352,(R Z7014 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z7175,(R u1 Z44 1)⟩,⟨Z1071,(R Z5061 u84 84),Z7852,Z1071⟩,⟨Z2150,(R Z5635 u106 106),Z2150,Z2150⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6691,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R Z7285 u108 108),(R u15 Z305 15)⟩,⟨Z1355,(R Z5202 u84 84),Z1355,Z1355⟩,⟨Z2355,Z5968,Z2355,Z2355⟩,⟨Z3088,Z6814,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z551 79),Z4262,Z7604,(R u79 Z551 79)⟩,⟨Z1770,(R Z5310 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),(R Z6913 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4782 u84 84),(R (R Z7731 u30 30) u94 94),(R u15 Z762 15)⟩,⟨(R u38 Z1941 38),Z5442,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2707 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R (R Z7042 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z113,Z3701,Z7217,Z113⟩,⟨Z1129,Z5085,Z1129,Z1129⟩,⟨Z2229,Z5775,Z2229,Z2229⟩,⟨(R u113 Z2947 113),(R (R (R Z6720 u30 30) u70 70) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3881,Z7341,Z364⟩,⟨Z1394,(R (R Z5223 u84 84) u90 90),Z1394,Z1394⟩,⟨Z2384,Z6024,Z2384,Z2384⟩,⟨(R Z3121 u108 108),Z6840,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4358,(R (R Z7634 u30 30) u94 94),(R u15 Z630 15)⟩,⟨Z1814,(R Z5339 u90 90),Z1814,Z1814⟩,⟨(R u113 Z2576 113),Z6212,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3264,(R Z6961 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z889,Z4807,(R Z7761 u108 108),Z889⟩,⟨Z2029,Z5506,Z2029,Z2029⟩,⟨Z2762,Z6548,Z2762,Z2762⟩,⟨Z3501,(R (R Z7071 u30 30) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3756,Z7236,Z160⟩,⟨(R u88 Z1218 88),(R Z5112 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2259,Z5824,Z2259,Z2259⟩,⟨Z2988,Z6745,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z437 65),Z4034,Z7376,(R u65 Z437 65)⟩,⟨Z1490,(R (R Z5251 u84 84) u106 106),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3163 127),Z6871,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4506,Z7684,(R Z692 u30 30)⟩,⟨(R Z1844 u40 40),(R Z5390 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2635 113),Z6283,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R (R Z6991 u30 30) u70 70) u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z960,(R Z4831 u106 106),(R Z7788 u108 108),Z960⟩,⟨Z2084,(R Z5549 u90 90),Z2084,Z2084⟩,⟨(R Z2805 u102 102),Z6591,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3553,(R (R (R Z7123 u30 30) u94 94) u108 108),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32639 ok32639)
