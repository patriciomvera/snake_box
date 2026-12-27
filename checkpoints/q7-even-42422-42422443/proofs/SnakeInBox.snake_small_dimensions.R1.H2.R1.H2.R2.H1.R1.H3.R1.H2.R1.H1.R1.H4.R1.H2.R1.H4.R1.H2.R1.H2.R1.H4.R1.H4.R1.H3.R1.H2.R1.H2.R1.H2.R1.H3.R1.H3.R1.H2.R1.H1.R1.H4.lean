import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 118753161838628) (lf 90117)) (node (lf 1319063) (lf 954876381639639118) (lf 1319063) (lf 1319063)) (node (lf 1477229060987322376) (lf 963870387358842934) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 6912794663) (lf 129750157590623) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 3473751) (lf 1062940779310055462) (lf 756683911430455428)) (node (lf 3825541157) (lf 963864887921655824) (lf 3825541157) (lf 3825541157)) (node (lf 120410953392339) (lf 8855365002464456196160) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194343) (lf 7231970428395444469768) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 878287698908119056) (lf 1044956066809086008) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 954863182198259736) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 122604942032908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8707628891700623392780) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 1080971124227833896) (lf 7969939306820854759498) (lf 84628054252196339615170568)) (node (lf 12953559197) (lf 8855301932278463594524) (lf 12953559197) (lf 12953559197)) (node (lf 139103322218653) (lf 1004410480452206634) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105597) (lf 747678909788897300) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3522871) (lf 972885277557686308) (lf 1204363)) (node (lf 4362346521) (lf 981902377450422358) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 1135012670757371968) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 6567707497755597504520) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3473761) (lf 945853783786061874) (lf 11476787339)) (node (lf 15570641032) (lf 7822284257551779889168) (lf 15570641032) (lf 15570641032)) (node (lf 64327403610195) (lf 7896161339924160348238) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 7453376393276635529224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82814444134824463330082835) (lf 1135014318145765392) (lf 8117540273311982485564) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 963883575726948376) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 76973599350796) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727732084829) (lf 8560136003903971360780) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 117659288232022) (lf 1044950570056351826) (lf 14698111115)) (node (lf 8657575993) (lf 864785697729937448) (lf 8657575993) (lf 8657575993)) (node (lf 106390194929471084095537184) (lf 891820484734795844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 111058459639844) (lf 4630814725)) (node (lf 1368227) (lf 837748699420622864) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 1135039059036438640) (lf 15906414733) (lf 15906414733)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246859) (lf 3342701) (lf 891816085010481208) (lf 10537246859)) (node (lf 103365704237196) (lf 9298239956233342550032) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045589) (lf 9298239993616737894484) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 972852294088065032) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 123158389325848) (lf 909834884653596740) (lf 10182981046451145187346)) (node (lf 94905178124558541550665770) (lf 6715371533333206204444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 1062930883168428052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 7748542315054057996300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736230924) (lf 954863187500105782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6778691653) (lf 7084387486198430908456) (lf 6778691653) (lf 6778691653)) (node (lf 1990885) (lf 1004421477447696454) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8117513229723985657876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 801732000922091558) (lf 11208351879)) (node (lf 100616656707719) (lf 9297861653864642740240) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695889) (lf 9298239977124063477814) (lf 1695889) (lf 1695889)) (node (lf 139104127639725) (lf 8707628889501600137224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723143) (lf 3219847) (lf 1062958370958917688) (lf 5301723143)) (node (lf 7583637521) (lf 963862685005709336) (lf 7583637521) (lf 7583637521)) (node (lf 990909030104334484) (lf 882780300131205128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 666609718449569804) (lf 2023655) (lf 2023655))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 7969903275824812474438) (lf 5838921751)) (node (lf 1126002723126591642) (lf 981879287236476956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12839366271999406669852) (lf 118753631862820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 1044912087149379596) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 981891933633462330) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 8265096200508301541416) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 1004423677276291154) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 909818389160312868) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 7785087012) (lf 155659)) (node (lf 1269903) (lf 981897979403911246) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1135007173199233078) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 6124949611188743929864) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368641532038) (lf 3391835) (lf 972870983906426922) (lf 92368641532038)) (node (lf 57728185999397) (lf 6863008529720864587792) (lf 57728185999397) (lf 57728185999397)) (node (lf 133604958691475) (lf 8265096213702441074752) (lf 133604958691475) (lf 133604958691475)) (node (lf 1958123) (lf 8117414143935113560072) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 819744752043212816) (lf 127551134302264) (lf 88520417976457)) (node (lf 1540274) (lf 864793387331960856) (lf 1540274) (lf 1540274)) (node (lf 9076798001593970114710) (lf 882782497342480396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 891789696731381772) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 107214598930486) (lf 8117540281008563880010) (lf 1946378259)) (node (lf 12684992669) (lf 8265096193911231774748) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976811344028) (lf 122608700391480) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105585) (lf 882786895388934164) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3391803) (lf 107759924707364) (lf 1597587)) (node (lf 6510092321) (lf 1135024764781297750) (lf 6510092321) (lf 6510092321)) (node (lf 1810635) (lf 981901278542774356) (lf 1810635) (lf 1810635)) (node (lf 15638241449) (lf 7305577260705321746440) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7969876243231931924530) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 9298023783451228373008) (lf 12550774955) (lf 12550774955)) (node (lf 51132995624981) (lf 8265123242996786741326) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 8560181037701221892104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 11544059928) (lf 8560280145480326545468) (lf 14161191059)) (node (lf 135252212596886) (lf 1008922871206674456) (lf 135252212596886) (lf 135252212596886)) (node (lf 123159866687700) (lf 1004400583371014164) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329366077) (lf 7453367388276404027404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 123156846370912) (lf 1062968267100749912) (lf 15944730714125)) (node (lf 140750441906336) (lf 981879288041783336) (lf 140750441906336) (lf 140750441906336)) (node (lf 17248821469) (lf 945863680263340100) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 882786898610257940) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 1062964968028782628) (lf 10000375941)) (node (lf 1315106069458231330) (lf 963849490866044944) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 61028197556295) (lf 7822284278442500816950) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 990866690986508296) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3457393) (lf 909834881834975288) (lf 9731940485)) (node (lf 1062952877763674252) (lf 864776894657298456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 9298167937122211463254) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955417700) (lf 8707908112678497615880) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537312403) (lf 878294296783290396) (lf 8707809066472044118084) (lf 10537312403)) (node (lf 103916399648939) (lf 7822176177757792567324) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 91265840758820) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 7969939272735994298380) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295801989) (lf 8855274917277769089064) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 108859436556358) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 8117540251321749930004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 972868784883171366) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974497) (lf 8043645209526441345082) (lf 1974497) (lf 1974497)) (node (lf 16980517101) (lf 7969795155348894924808) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 3473789) (lf 990902974870536248) (lf 13892722831)) (node (lf 167133283942416) (lf 100067101294616) (lf 167133283942416) (lf 167133283942416)) (node (lf 65426781003847) (lf 1004413776705437704) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 882782497342259212) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 8117513257211776352326) (lf 14429642887)) (node (lf 68723570860061) (lf 7084369465202851627036) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 127550328922148) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 81367618846740) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 1135009371618508858) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 122609640308818) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1062940778772611108) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 972880879511109668) (lf 1138821)) (node (lf 1826959) (lf 1135020368882270286) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 1080966176693944378) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812045835) (lf 3244381) (lf 8117450191423830261802) (lf 1812045835)) (node (lf 7046766601) (lf 8043600150440423374864) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056162730178) (lf 8855401031261475225664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 927831143100301328) (lf 8117450201319434911804) (lf 720655664502898824)) (node (lf 1540244) (lf 1080966172666970136) (lf 1540244) (lf 1540244)) (node (lf 48934106603545) (lf 909804096918732812) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 990868890009927692) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 105564659540032) (lf 8560280153176907939914) (lf 6107389979)) (node (lf 9298023808194401632412) (lf 8265123215508996046876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 778319) (lf 122609640030264) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 972858889278521364) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 990900775847247908) (lf 1409359877)) (node (lf 12953329809) (lf 1080987068958376032) (lf 12953329809) (lf 12953329809)) (node (lf 15906463941) (lf 1008923975818674262) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 8117233999950018412552) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206973497100812292) (lf 3309923) (lf 909824989048946738) (lf 1206973497100812292)) (node (lf 129204227498123) (lf 8043735258429244735504) (lf 129204227498123) (lf 129204227498123)) (node (lf 51133264076869) (lf 8043744303011894837332) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 107214866432024) (lf 8560181070686570725444) (lf 14161240211)) (node (lf 35737953558553) (lf 1080981565829988376) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 8560172032700990390284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 131952938975299) (lf 1062977063193772136) (lf 51129237020685)) (node (lf 581699) (lf 6863008542915004121128) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 990899676537126980) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3375433) (lf 1062968266563715108) (lf 1105927)) (node (lf 1368103) (lf 1134986279256260624) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9298023804341949300790) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1639371844329750628) (lf 747672308692598792) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 95118293049477) (lf 3228021) (lf 1044942872669356088) (lf 95118293049477)) (node (lf 16040386703) (lf 1008892084880637976) (lf 16040386703) (lf 16040386703)) (node (lf 117112149942421) (lf 9298240000213807661152) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407238955302996) (lf 666609714423037964) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 117108525670533) (lf 878301993364799516) (lf 8707836088069808390212) (lf 117108525670533)) (node (lf 138001394393243) (lf 8855193845887406506012) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 14965735460) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 8117540246923703418892) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839118407) (lf 7896071247040891846696) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 8707854076080038838292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677795333) (lf 3162451) (lf 91267250192422) (lf 1677795333)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429406352) (lf 8265096210403906191418) (lf 131956429406352) (lf 131956429406352)) (node (lf 15906676909) (lf 891787497708126216) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 3383707) (lf 990907372917112888) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 116559775957016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 1004423672310235144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798361) (lf 990868890009763852) (lf 16577798361) (lf 16577798361))) (node (node (lf 48929945346069) (lf 878304193193394216) (lf 8560262136579375169606) (lf 48929945346069)) (node (lf 139101174472891) (lf 7822257242551085383708) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353243) (lf 14966226980) (lf 16980353243) (lf 16980353243)) (node (lf 1153058960071049438) (lf 945837291111481364) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 221207) (lf 963875884313002048) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 9298140890235679752232) (lf 4765294601) (lf 4765294601)) (node (lf 15906709733) (lf 118755041206360) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 990885382684229668) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 103361878130724) (lf 1138823)) (node (lf 2214830097) (lf 1008922877850550356) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 963875884916981824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161895) (lf 8707493781512778776584) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3318163) (lf 8707755008982864412714) (lf 9597722763)) (node (lf 11342758024) (lf 7084387473004291375120) (lf 11342758024) (lf 11342758024)) (node (lf 8929206034056095482002) (lf 9298140903429819285568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969261) (lf 8117450172732132589576) (lf 8657969261) (lf 8657969261))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 8560181066288524214332) (lf 3422724115)) (node (lf 31339772698647) (lf 1008911876090232856) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 1004423672578670604) (lf 6510288981) (lf 6510288981)) (node (lf 16846119099) (lf 7231970430594467725324) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 116559775957027) (lf 8117540285406610391122) (lf 14698127515)) (node (lf 1581121) (lf 9298167905236374257692) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 14966227000) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 81371645542420) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 945866977925742628) (lf 2483134469)) (node (lf 303139) (lf 702640708586242064) (lf 303139) (lf 303139)) (node (lf 1613965) (lf 1080983768879988826) (lf 1613965) (lf 1613965)) (node (lf 16846266603) (lf 747672307484622856) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720907) (lf 3195245) (lf 990889782341763122) (lf 86321394720907)) (node (lf 8633913990596238000266) (lf 8265105194513416765456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972254741) (lf 8855419056655101018196) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 945830696323792904) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 116561319460888) (lf 7969903274725300846660) (lf 46731190509587)) (node (lf 1405154423445192728) (lf 1080987063388209176) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138003407855819) (lf 1004421474092253204) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 8117459182130410602508) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 7896026211044618059816) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 107759924928580) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 8117477200926966628372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 120954064437284) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 6862891436130552741904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 8855392018564662329398) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6346382602072256233604) (lf 3211639) (lf 945864778902454328) (lf 6346382602072256233604)) (node (lf 15973269646) (lf 837761893560287256) (lf 15973269646) (lf 15973269646)) (node (lf 121510330671253) (lf 122604673597448) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 7748299120674179547148) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 954852741669879836) (lf 990899677946413124) (lf 1237015)) (node (lf 846779546229620890) (lf 864785696924631068) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767837) (lf 122608834625572) (lf 53332555767837) (lf 53332555767837)) (node (lf 909407) (lf 8560280119092047478796) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 954865386523361338) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839052807) (lf 9298023796645367906344) (lf 5839052807) (lf 5839052807)) (node (lf 8929278100447367282850) (lf 1062972121162809418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 1062930883705405460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751668233) (lf 3424597) (lf 7969885243834116915238) (lf 2751668233)) (node (lf 7046766631) (lf 837764098355052560) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 9298167921729048674362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211047) (lf 990866690986672136) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973577) (lf 3539327) (lf 990910671452045368) (lf 1140973577)) (node (lf 12550824083) (lf 131952938975256) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415315) (lf 122604674252808) (lf 135804250415315) (lf 135804250415315)) (node (lf 17181884632) (lf 747674507715854348) (lf 17181884632) (lf 17181884632))) (node (node (lf 48932092846101) (lf 981891932425502760) (lf 8707854103567829532742) (lf 48932092846101)) (node (lf 103916399599773) (lf 7822284264148849655836) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 1004423674323501094) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067521) (lf 81371645378580) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 1008913531800387648) (lf 778263) (lf 778263)) (node (lf 7047159877) (lf 837769597792239670) (lf 7047159877) (lf 7047159877)) (node (lf 1892455) (lf 120954064461916) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 107756703383588) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 120952453529636) (lf 155653)) (node (lf 1319055) (lf 954876383787122766) (lf 1319055) (lf 1319055)) (node (lf 1477237857080344584) (lf 981884785868357686) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040927463) (lf 129757338304620) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174032212100) (lf 3490135) (lf 801734199945347114) (lf 79174032212100)) (node (lf 2751766537) (lf 1008900884195442704) (lf 2751766537) (lf 2751766537)) (node (lf 133605092925651) (lf 9298086860234290741312) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194319) (lf 7305757404690416893960) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 878294295977984016) (lf 1062970465587003448) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 1008906378532012056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 765688908842614796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 1134999476013858856) (lf 8117513259410799607882) (lf 84628054252200188107210760)) (node (lf 16980123837) (lf 9298023790048298139676) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1004410480989077554) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 7231889370199221420052) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3211577) (lf 990899676335603748) (lf 1335435)) (node (lf 6509830169) (lf 1008923977362178134) (lf 6509830169) (lf 6509830169)) (node (lf 15772246155) (lf 1008919577772163150) (lf 15772246155) (lf 15772246155)) (node (lf 15638257833) (lf 666607515399782408) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476885643) (lf 3490145) (lf 972875381952938034) (lf 11476885643)) (node (lf 1400875) (lf 7896071233846752313360) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 8265096221399022469198) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177961) (lf 7748524298456525225992) (lf 16175177961) (lf 16175177961))) (node (node (lf 10134659219) (lf 107212852920344) (lf 8560262131081817030716) (lf 10134659219)) (node (lf 135801968418983) (lf 981897974504865816) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384981) (lf 122604942688268) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 8707709956493916209164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 117660831809622) (lf 1062964968565866578) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 927836092513239080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 972892974139195428) (lf 9463472261)) (node (lf 1400995) (lf 864770297587499024) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 7084387493895012302902) (lf 15906611341) (lf 15906611341)) (node (lf 16846250155) (lf 909801896485879816) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988683) (lf 3285391) (lf 972880879511109688) (lf 11610988683)) (node (lf 129754989961386) (lf 756690501989793816) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135043605) (lf 8265123247394833252438) (lf 64327135043605) (lf 64327135043605)) (node (lf 1126035163082014898) (lf 8560280116893024223240) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10182981044251920580612) (lf 131954482479128) (lf 7969939303522319876164) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 6862945485923151052828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 1062972117538930708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910140) (lf 8117477196528920117260) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86322065875085) (lf 954870335600754742) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704818693) (lf 7822257249148155150376) (lf 5704818693) (lf 5704818693)) (node (lf 1876163) (lf 990900776048754758) (lf 1876163) (lf 1876163)) (node (lf 3391763) (lf 8560235087493820203028) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 882796790993584166) (lf 13355835527)) (node (lf 127005875314855) (lf 774711504548462608) (lf 127005875314855) (lf 127005875314855)) (node (lf 16175079631) (lf 7600923351756606799930) (lf 16175079631) (lf 16175079631)) (node (lf 15906726061) (lf 801715504221143048) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 3375485) (lf 108859436351544) (lf 9731956875)) (node (lf 7583834129) (lf 1008898681950502936) (lf 7583834129) (lf 7583834129)) (node (lf 990910679573102740) (lf 1004410478170505224) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023639) (lf 747674506507878412) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 8117477228414757322822) (lf 12282159251)) (node (lf 1548349) (lf 1008900885000749084) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 122610042732580) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 1062926485658894348) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 1008913531397734458) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865442498) (lf 8855392010868080934952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 1062964968028889170) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 972868784883023908) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 882808885621522468) (lf 286739)) (node (lf 1826971) (lf 1008919577168183374) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 864793394579767354) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 630578718380752904) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532036) (lf 3490139) (lf 8707709972986590625834) (lf 92368641532036)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 8560136001704948105224) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 129750157590584) (lf 9731940489)) (node (lf 12617924756) (lf 927843783054671896) (lf 12617924756) (lf 12617924756)) (node (lf 1777753) (lf 882782499154460684) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 909804095509299212) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 107214867365946) (lf 8560262138778398425162) (lf 1946378251)) (node (lf 16980091053) (lf 8855392004271011168284) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 122608834625592) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 891794094777892884) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 909835981346619428) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1135024766928781398) (lf 10805813393) (lf 10805813393)) (node (lf 1941707) (lf 1008922876307046484) (lf 1941707) (lf 1941707)) (node (lf 16175145129) (lf 7453151213295266594824) (lf 16175145129) (lf 16175145129))) (node (node (lf 1155085) (lf 3195235) (lf 882803391284674610) (lf 1155085)) (node (lf 11611234443) (lf 8265069165716397735952) (lf 11611234443) (lf 11611234443)) (node (lf 64327135158341) (lf 9298140911126400680014) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 8707754990291166740488) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 11543273496) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 135252212498582) (lf 1080980466318344216) (lf 135252212498582) (lf 135252212498582)) (node (lf 1794139) (lf 122605479067668) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 7748515293456293724172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025421) (lf 123158389948512) (lf 8707908158857985982556) (lf 33537051025421)) (node (lf 17181450400) (lf 1008900885806055464) (lf 17181450400) (lf 17181450400)) (node (lf 15101304993) (lf 1004418178778546244) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 7453376399873705295892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 115456506216484) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 981863889643962384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 43435743043599) (lf 7896071254737473241142) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 1044909887320260616) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293082253) (lf 3482023) (lf 945863679390810168) (lf 95118293082253)) (node (lf 129754989961356) (lf 954848888546885656) (lf 129754989961356) (lf 129754989961356)) (node (lf 119311307530389) (lf 8855446081551400173658) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407238955417684) (lf 1044909888126124040) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 117108525670547) (lf 94568940011548) (lf 945863681672626244) (lf 117108525670547)) (node (lf 138001394393267) (lf 7895963154052764991516) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 122606686879780) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060608667254972) (lf 8117513225325939146764) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 121508719730843) (lf 1008913531129298998) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369543813) (lf 9297996775047603634216) (lf 15369543813) (lf 15369543813)) (node (lf 1892547) (lf 122608835002438) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 8707836061681529323540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 990883183661088806) (lf 7305658333200028598407)) (node (lf 1384489) (lf 7822176171160722800656) (lf 1384489) (lf 1384489)) (node (lf 1843345) (lf 8265006138411358617658) (lf 1843345) (lf 1843345)) (node (lf 16175177901) (lf 801715508247674888) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171595) (lf 3506557) (lf 1062960569982206008) (lf 1171595)) (node (lf 1466419) (lf 102266124582936) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1004418174752014344) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 891789696731217932) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 94569274826792) (lf 8707809067571555745862) (lf 14429905047)) (node (lf 68723839311901) (lf 7822239228152575868956) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 129749620613156) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 882786895388770324) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 9298122875837170237480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 990910671653404760) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 91267250044964) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 990895278289027108) (lf 1204357)) (node (lf 999887088542466190) (lf 963886879429279828) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175256455500754599946) (lf 1135009372222488634) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 7969624018563054534664) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3277149) (lf 8707746001783609655338) (lf 2885787659)) (node (lf 57728185999369) (lf 8264961079325340647440) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 9298122889031309770816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211053) (lf 7453367386077380771848) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 927848735286345744) (lf 8560172059089269456956) (lf 1204243)) (node (lf 1499191) (lf 1135009369000722456) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 945832893937762316) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 1044912086343680012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 107215270019136) (lf 8707854105766852788298) (lf 10537361555)) (node (lf 532543) (lf 8855419025868775440412) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 122610042732600) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 990873288056438804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1044943972181000228) (lf 2483101701)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 15906611403) (lf 1080981569856733270) (lf 15906611403) (lf 15906611403)) (node (lf 7315742763) (lf 8559955857719852957704) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930122) (lf 3342691) (lf 8560235103986494619698) (lf 1206980094371930122)) (node (lf 12550758539) (lf 8265096187314162008080) (lf 12550758539) (lf 12550758539)) (node (lf 64327672078421) (lf 8265105231896812109908) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679219) (lf 909801899304763400) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 107215269134360) (lf 8707755023276515573828) (lf 14161436819)) (node (lf 31339772715033) (lf 1135024762163740696) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 131954482970736) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 7084369471799921393704) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1004423676336767044) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8707754996888236507156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 118755041148964) (lf 2617319431)) (node (lf 10846928731713944436742) (lf 6198808649475800924176) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893198023) (lf 8265069186607118663734) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441600868458) (lf 6936723444023752441864) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537246853) (lf 3277173) (lf 1062957271447273528) (lf 10537246853)) (node (lf 11409866894) (lf 1080949679992307736) (lf 11409866894) (lf 11409866894)) (node (lf 121510599237829) (lf 630578720997998600) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 837759151358033948) (lf 972885279436898372) (lf 14295474325)) (node (lf 102816351084699) (lf 9297915703657241051164) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 107758515421220) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 8560262104693537964044) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638221) (lf 878307492936286266) (lf 103914654638221) (lf 103914654638221)) (node (lf 6912860231) (lf 8043645199630836695080) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 1004423676739420234) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 990873289667346452) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 8707709970787567370278) (lf 22541666230281)) (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8855392020763685584954) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 909801896486043656) (lf 16980484269) (lf 16980484269))) (node (node (lf 1695887) (lf 3408255) (lf 1044950569250865208) (lf 1695887)) (node (lf 12550856883) (lf 117659287601176) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215052822) (lf 1062924286098661384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248887001) (lf 1044912086343516172) (lf 17248887001) (lf 17248887001))) (node (node (lf 31338296188949) (lf 927848736896958504) (lf 8707836089169320017990) (lf 31338296188949)) (node (lf 12685107373) (lf 8264979100320919928860) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1004410480183771174) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 990873288056274964) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 963877535526600768) (lf 221199) (lf 221199)) (node (lf 7047159879) (lf 8855446054063609479208) (lf 7047159879) (lf 7047159879)) (node (lf 15638241477) (lf 1044956066809110620) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 93466273333284) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 891820483057057828) (lf 1204359)) (node (lf 4362346525) (lf 1080980469741125716) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 981890283426496576) (lf 14698537163) (lf 14698537163)) (node (lf 7584161833) (lf 630578722407284744) (lf 7584161833) (lf 7584161833))) (node (node (lf 10403029131) (lf 3375457) (lf 8707908131370195288106) (lf 10403029131)) (node (lf 15570641062) (lf 8264979093723850162192) (lf 15570641062) (lf 15570641062)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242088) (lf 8560172030501967134728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 1008913528579162128) (lf 8707755018878469062716) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 1080969471201902616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 1044912086343999500) (lf 53332287332377) (lf 53332287332377)) (node (lf 9298289549712696230074) (lf 7748479264659274694668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 116559776604244) (lf 972892976018292818) (lf 12550627475)) (node (lf 4362575929) (lf 9298239962830412316700) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 1004410481660166204) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 972888576092618788) (lf 4630618117)) (node (lf 319523) (lf 756683904919994384) (lf 319523) (lf 319523)) (node (lf 1941725) (lf 1135026964408533082) (lf 1941725) (lf 1941725)) (node (lf 15906726091) (lf 74770549080072) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 3244397) (lf 1044932977870307378) (lf 95117487743115)) (node (lf 103915460059277) (lf 8265123208911926280208) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327403610133) (lf 9298140914424935563348) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 8117540244724680163336) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 117658683621400) (lf 8117477227315245695044) (lf 15944596496389)) (node (lf 1405158271937216536) (lf 1135030259721961496) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 8560181039900245147660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 878304194132918326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 8264961092519480180776) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 122608700784708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 8707773011286746021908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 1062977062656868388) (lf 10134560903)) (node (lf 12282306727) (lf 7084252365015470014480) (lf 12282306727) (lf 12282306727)) (node (lf 8781650092016033906830) (lf 9298113876334496874550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 765686707202113544) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3252619) (lf 972886377069330488) (lf 1171471)) (node (lf 130853293572238) (lf 864783491727163416) (lf 130853293572238) (lf 130853293572238)) (node (lf 990910679573217476) (lf 1004396184519131144) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 954870333855924252) (lf 8707908145663846449220) (lf 1677910035)) (node (lf 1126003273486450858) (lf 927836091707932700) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057693) (lf 111057050353700) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 8707854071681992327180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 963872585778118714) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 8265069178910537269288) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 111058459811914) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 801731996492808228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 909818391979180070) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 864785696119324688) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 9298239979323086733370) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211023) (lf 1044909887320424456) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957193) (lf 107215269134371) (lf 1044953867785797688) (lf 1140957193)) (node (lf 16308986035) (lf 138550008840216) (lf 16308986035) (lf 16308986035)) (node (lf 119311441748119) (lf 666609717040283660) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510681304) (lf 7969741114352389636108) (lf 16510681304) (lf 16510681304))) (node (node (lf 48932092846089) (lf 1008898686447255592) (lf 990900777458040902) (lf 48932092846089)) (node (lf 139100906021037) (lf 7896071240443822080028) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890928797) (lf 1062940778773078054) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969249) (lf 747678905762365460) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 1080971125838446656) (lf 778255) (lf 778255)) (node (lf 5973254153) (lf 864791195556511798) (lf 5973254153) (lf 5973254153)) (node (lf 7047274567) (lf 122610311397468) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 108856349229092) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 127550328602660) (lf 90119)) (node (lf 1826977) (lf 963883580894396494) (lf 1826977) (lf 1826977)) (node (lf 1477237858288320520) (lf 1008906383632629814) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 3539287) (lf 882798990016839722) (lf 756683911430455428)) (node (lf 7046766629) (lf 1080958478233501712) (lf 7046766629) (lf 7046766629)) (node (lf 118211795902611) (lf 7896161332227578953792) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974511) (lf 7453331357280361742344) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 94568939913232) (lf 120954064437304) (lf 9731956877)) (node (lf 12685041813) (lf 1080963973643681816) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571222) (lf 76972189745164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 801717707270930444) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 1135014319756378152) (lf 8707809069770579001418) (lf 84628054252200188107194376)) (node (lf 106115557073053) (lf 8265069172313467502620) (lf 106115557073053) (lf 106115557073053)) (node (lf 14832803997) (lf 122607492825138) (lf 14832803997) (lf 14832803997)) (node (lf 17249050849) (lf 7748434233061047418900) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3277113) (lf 1044942872669356068) (lf 1597579)) (node (lf 4362346513) (lf 1080981569252753494) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1080977171810222158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145189) (lf 6936642379230459625480) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624369291) (lf 3514795) (lf 846774594265645106) (lf 13624369291)) (node (lf 1342130965958639626) (lf 8265006115321614434320) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 51132995625029) (lf 8855392031758801862734) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 7969885227341442498568) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403094675) (lf 107213658325016) (lf 8707836083671761879100) (lf 10403094675)) (node (lf 100617260679318) (lf 1008919572671741976) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101272279) (lf 81370236092436) (lf 15101272279) (lf 15101272279)) (node (lf 70926889558109) (lf 846753703544717324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8043618171440365453450) (lf 119858311487578) (lf 8707854113463434182744) (lf 8043618171440365453450)) (node (lf 12953551008) (lf 954857690277511208) (lf 12953551008) (lf 12953551008)) (node (lf 12987084341976450662432) (lf 909834883244310596) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 990907372917112868) (lf 10000343173)) (node (lf 1466531) (lf 927820693310210064) (lf 1466531) (lf 1466531)) (node (lf 1062970471896088716) (lf 7822257256844736544822) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 945830694041714696) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3375473) (lf 1044938474622779448) (lf 86321394720901)) (node (lf 129753983303820) (lf 94568469200920) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762089264516544363790356) (lf 9298140915524447191126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 8707854069482969071624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046450943836164) (lf 138551552344088) (lf 8117513256112264724548) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 7084306414808068325404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 122605479559188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 8707773006888699510796) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186389) (lf 963877534855512118) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 8043618178033072422952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 1004423676470984774) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 8707809040083765051412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 891803990382542886) (lf 11208417415)) (node (lf 12282290311) (lf 6715371526736136437776) (lf 12282290311) (lf 12282290311)) (node (lf 15101190289) (lf 7822284280641524072506) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091621) (lf 7231925392399170682888) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956871) (lf 3391869) (lf 945866977925742648) (lf 9731956871)) (node (lf 167130062716944) (lf 1080956277062172696) (lf 167130062716944) (lf 167130062716944)) (node (lf 1761367) (lf 1004411577682149384) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 76969572335628) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 909835984165224518) (lf 14429642899)) (node (lf 35738222026781) (lf 1080958479038808092) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 120952655151140) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 747678904554389524) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 1080966176089964602) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963883583311200390) (lf 9298113868637915480104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 1062972121699680338) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 990883183660941348) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 909830483788398628) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1008919579315667022) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 954865387127341114) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 6936606350433440595976) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3539291) (lf 7453367404769078444074) (lf 1138699)) (node (lf 3825541129) (lf 7822239221555506102288) (lf 3825541129) (lf 3825541129)) (node (lf 120410953375891) (lf 9298113881832055013440) (lf 120410953375891) (lf 120410953375891)) (node (lf 1958119) (lf 8707709954294892953608) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 7305793462074738245692) (lf 10805715085)) (node (lf 1458324) (lf 954865381221548056) (lf 1458324) (lf 1458324)) (node (lf 53332287348821) (lf 1004410478438940684) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599003) (lf 945832893065134092) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 105564659515427) (lf 8707836091368343273546) (lf 3959660571)) (node (lf 16980091037) (lf 9298113862040845713436) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 111057050353720) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 909808493555810324) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1089541) (lf 3522875) (lf 945864778902454308) (lf 1089541)) (node (lf 12953329821) (lf 1080983768276009050) (lf 12953329821) (lf 12953329821)) (node (lf 1663117) (lf 1080980470345105492) (lf 1663117) (lf 1663117)) (node (lf 1080992019110461608) (lf 7748299118475156291592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 3228003) (lf 7969885250431186681906) (lf 15944059559947)) (node (lf 15772000427) (lf 9298086833846011674640) (lf 15772000427) (lf 15772000427)) (node (lf 46734814781461) (lf 9298167932724164952142) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 891787500795248648) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 13087637528) (lf 1044938475428446268) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1135023662652096536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 7969876222341210996748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 131952938975267) (lf 1044956067614490716) (lf 51129237069837)) (node (lf 1597507) (lf 1080958479844114472) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 972885278027612228) (lf 17248821465) (lf 17248821465)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 990910671452045348) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1008885487810838544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339946054) (lf 8265006136212335362102) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930661) (lf 1062924286098178056) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537279629) (lf 3506545) (lf 972885277557686328) (lf 10537279629)) (node (lf 11476983951) (lf 963856087935844376) (lf 11476983951) (lf 11476983951)) (node (lf 121510330785989) (lf 9298167939321234718810) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675403390463279188) (lf 1062924286635638792) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14295408787) (lf 107213927710748) (lf 8117540277710028996676) (lf 14295408787)) (node (lf 103916399583387) (lf 8043537106642709839900) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 122606955348004) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 8707809035685718540300) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 1080963977066709046) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 7600923341861002149928) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 945866978798223434) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 972858891157831700) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1044926379994841126) (lf 1122313)) (node (lf 2751782949) (lf 7895963147455695224848) (lf 2751782949) (lf 2751782949)) (node (lf 1974417) (lf 8855301948771138011194) (lf 1974417) (lf 1974417)) (node (lf 16980484325) (lf 846751500763332616) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3539325) (lf 111058459639864) (lf 13892706443)) (node (lf 63225878470707) (lf 105564659515416) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426780905495) (lf 1004421473286946824) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 945832893064970252) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 107213927809064) (lf 945864781184254022) (lf 963870385950048390)) (node (lf 12953559227) (lf 8855256896282189807644) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 129757338239012) (lf 14832853205) (lf 14832853205)) (node (lf 2023647) (lf 891794094777729044) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 927848738507571264) (lf 270351) (lf 270351)) (node (lf 5973270597) (lf 8265123222106065813544) (lf 5973270597) (lf 5973270597)) (node (lf 7852564517) (lf 1004423677678944344) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 882798990016725028) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1044938474622779428) (lf 1335429)) (node (lf 1318945) (lf 963886881576763476) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 927847087897952320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 8117197971152999383048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3293533) (lf 882798993238163498) (lf 5033271307)) (node (lf 89464347826474012186542088) (lf 8855256889685120040976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8929188018558074372242) (lf 8265123235300205346880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 7748515291257270468616) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 963859940119330832) (lf 7748524327043827548220) (lf 1543675923)) (node (lf 31339772796967) (lf 954868679756480536) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 972854491702034444) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 1062926485121597452) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 113261241720910) (lf 1044946172009840714) (lf 10537361547)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 129749620613176) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1044916484390191124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1062958370958917668) (lf 4630585349)) (node (lf 15101075617) (lf 1135039058432458864) (lf 15101075617) (lf 15101075617)) (node (lf 1810629) (lf 1135024765385277526) (lf 1810629) (lf 1810629)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094170578948) (lf 3211625) (lf 945853786067976242) (lf 1206980094170578948)) (node (lf 15772115115) (lf 8855391997673941401616) (lf 15772115115) (lf 15772115115)) (node (lf 51133264076821) (lf 8855401042256591503444) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896979) (lf 7969939270536971042824) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 113262784528408) (lf 891820486144081988) (lf 1220629)) (node (lf 35737953443865) (lf 1008926169741606936) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 1004413777510744084) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 882782500563746828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569869) (lf 138550009159804) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 7600878305864728363048) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1062957271447494724) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 891794097865015316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 1044956066809085988) (lf 4764803079)) (node (lf 10847144904496058220550) (lf 774704907478597648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16040714443) (lf 7896161326730020814902) (lf 16040714443) (lf 16040714443)) (node (lf 1639378441399517284) (lf 7969741112153366380552) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11610988677) (lf 3309941) (lf 107759924707384) (lf 11610988677)) (node (lf 15973302438) (lf 1134992876326060056) (lf 15973302438) (lf 15973302438)) (node (lf 121510599237781) (lf 1004384089891045384) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896951) (lf 7305577262904345001996) (lf 7986896951) (lf 7986896951))) (node (node (lf 14295408773) (lf 878307490923020316) (lf 8560280149878373056580) (lf 14295408773)) (node (lf 138001260109995) (lf 819749700650844188) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 122608700391460) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 8707836057283482812428) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 927843788759089210) (lf 103914386137229) (lf 103914386137229)) (node (lf 5302181895) (lf 8265006128515753967656) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 8707908119275567382548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677860873) (lf 3277139) (lf 7305793449980110340134) (lf 1677860873)) (node (lf 3825541159) (lf 9297915697060171284496) (lf 3825541159) (lf 3825541159)) (node (lf 50033618231379) (lf 9298113878533520130106) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298240007368016167084) (lf 945830694041878536) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 3441023) (lf 1062964968028782648) (lf 1187857)) (node (lf 12282388627) (lf 119858310889496) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1062972116733624328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999036632) (lf 1062926485121433612) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 31337759285257) (lf 954870334661230632) (lf 972886378948526150) (lf 31337759285257)) (node (lf 12685107357) (lf 8855274910680699322396) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 1044916484390027284) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 981891934036115520) (lf 778267) (lf 778267)) (node (lf 5973270537) (lf 9298167911833444024360) (lf 5973270537) (lf 5973270537)) (node (lf 15906676933) (lf 1062970465587028060) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 97864319909924) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 909834881834975268) (lf 1335431)) (node (lf 6509830173) (lf 1080980471888609364) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 1008911881190768704) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040680) (lf 666607514057605128) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3408225) (lf 1062942978333311018) (lf 11476770955)) (node (lf 127554691580040) (lf 8855274904083629555728) (lf 127554691580040) (lf 127554691580040)) (node (lf 51133264076883) (lf 9298167925027583557696) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 8707745983091911983112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 1080953530431176720) (lf 7969903270327254335548) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1135012667535654936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1062926485121916940) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 7969840193544191967244) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 116559775957059) (lf 8707854110164899299410) (lf 14698111123)) (node (lf 8657575997) (lf 819749701456150568) (lf 8657575997) (lf 8657575997)) (node (lf 12987084341976450695256) (lf 1004418178241675324) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 990902974870536228) (lf 2483200005)) (node (lf 352291) (lf 94567663861776) (lf 352291) (lf 352291)) (node (lf 1810573) (lf 1080987067414872160) (lf 1810573) (lf 1810573)) (node (lf 15906726059) (lf 846751500763168776) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3260781) (lf 1062947376379822130) (lf 9731940491)) (node (lf 130304812884139) (lf 9298140877041540218896) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045637) (lf 8855446078252865290324) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 8560262102494514708488) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 117660831105048) (lf 8560199085085080240196) (lf 46731190542357)) (node (lf 1531963) (lf 1135039055815114776) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 1004423673115541524) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653501) (lf 8707754992490189996044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 8855256902879259574312) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 909835982755938374) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 909808496374530068) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 127551134302244) (lf 11208302727)) (node (lf 11342766215) (lf 7822122127965194256400) (lf 11342766215) (lf 11342766215)) (node (lf 1843407) (lf 8855401025763917086774) (lf 1843407) (lf 1843407)) (node (lf 132507057873069) (lf 7231889363602151653384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 3449251) (lf 990900775847247928) (lf 5301739535)) (node (lf 4362412049) (lf 927833887449874456) (lf 4362412049) (lf 4362412049)) (node (lf 990910679573217428) (lf 1004400582565707784) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13798700558169410289718) (lf 8117234002149041668108) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3691192343) (lf 963859940924637212) (lf 1044942873474957380) (lf 3691192343)) (node (lf 1126003273486450842) (lf 954857689472204828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718556701) (lf 122609103093796) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 990868891620835340) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 963877535123947578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 8855364989270316662824) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 122609103437898) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 91263223513124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 3408215) (lf 8707809049979369701414) (lf 92918464454791)) (node (lf 57728185999399) (lf 927836090902626320) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 7822347334334842257472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927759) (lf 1062924286098341896) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 117658683621443) (lf 1062968266563715128) (lf 2214731789)) (node (lf 16308920467) (lf 837769590141796376) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 1004384090159480844) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999036632) (lf 8117315066942334484492) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 84628054144109948558278664) (lf 1008913530189774888) (lf 1044943972986585158) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 8043645193033766928412) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980386013) (lf 91267250511910) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 8117315071340380995604) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1135012670153392192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 927841590339813430) (lf 7046995977) (lf 7046995977)) (node (lf 7047274535) (lf 1062977062656868447) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 111055640920100) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 129749620293668) (lf 155655)) (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 1477237858288304136) (lf 1080963977670688822) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 15638257863) (lf 630578717038575624) (lf 15638257863) (lf 15638257863))) (node (node (lf 92368171745412) (lf 3359067) (lf 891806189405798442) (lf 92368171745412)) (node (lf 31338833158153) (lf 1135001673762045968) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361361107) (lf 8043735284817523802176) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 7969840191345168711688) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 107213927612432) (lf 1062977062656868408) (lf 9731956873)) (node (lf 12617924756) (lf 1135007169977434136) (lf 12617924756) (lf 12617924756)) (node (lf 9076798002144061472918) (lf 846753702135431180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 882782497342423052) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 100067102187574) (lf 945866980207509578) (lf 1269787)) (node (lf 139101174472877) (lf 8043735265026314502172) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353181) (lf 107758515421240) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 801722105317441556) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1062957271447273508) (lf 1335443)) (node (lf 6509830161) (lf 1080981571400237142) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 963886880033259604) (lf 1663173) (lf 1663173)) (node (lf 132506789388457) (lf 7231790284410349322248) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3539297) (lf 7305793456577180106802) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 8855301925681393827856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 8265105228598277226574) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952553) (lf 8117459179931387346952) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 11543011352) (lf 972880881390387260) (lf 12013707411)) (node (lf 135252212596902) (lf 1135020364117164056) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101272277) (lf 1004393986301149204) (lf 15101272277) (lf 15101272277)) (node (lf 68727329366109) (lf 7305793435686459179020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 119859855065178) (lf 990910673062690904) (lf 1286173)) (node (lf 17181450428) (lf 963864889532268584) (lf 17181450428) (lf 17181450428)) (node (lf 15101305049) (lf 1004413780731969604) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 8707745989688981749780) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 1044950569250865188) (lf 13221568645)) (node (lf 1315073083908046852) (lf 954842291477086224) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1695823) (lf 8855274924974350483510) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 972852292208590856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3441009) (lf 891820483057057848) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 837755296490422296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510599237843) (lf 8855446079352376918102) (lf 121510599237843) (lf 121510599237843)) (node (lf 13724936101522781798484) (lf 990866692597579784) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 756694358065217564) (lf 8560235113882099269700) (lf 10182981046451145187332)) (node (lf 94905178124557991190806554) (lf 7600815248872875294748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 91263693275172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 909804098328018956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230805) (lf 981884785264377910) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 8264979106917989695528) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 1062958370959122502) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 945837293393559572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 909818389160460326) (lf 13355901063)) (node (lf 15503646887) (lf 6862945479326081286160) (lf 15503646887) (lf 15503646887)) (node (lf 16174932113) (lf 7896071256936496496698) (lf 16174932113) (lf 16174932113)) (node (lf 16175177957) (lf 7305712368694143107080) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187983) (lf 3416479) (lf 972888576092618808) (lf 1187983)) (node (lf 167133284139048) (lf 1134999473395925016) (lf 167133284139048) (lf 167133284139048)) (node (lf 48934106587207) (lf 909801897895477256) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 846753699786424332) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 7969939304621831503942) (lf 12282159239)) (node (lf 68723839311931) (lf 1135001674567352348) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305051) (lf 122610311200804) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 765693303332306964) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 1080971125435793466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177349128326) (lf 8265105207707556298792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 115456506323026) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1044926379994693668) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 945859281344233508) (lf 1106053)) (node (lf 1826967) (lf 1080977173353726030) (lf 1826967) (lf 1826967)) (node (lf 58829979607051) (lf 1008908582655885370) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3178845) (lf 7969876238833885413418) (lf 1006739467)) (node (lf 7046897705) (lf 7896026197850478526480) (lf 7046897705) (lf 7046897705)) (node (lf 133605092909203) (lf 8265105220901695832128) (lf 133605092909203) (lf 133605092909203)) (node (lf 1958095) (lf 846751504521461768) (lf 1958095) (lf 1958095))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 7969876248729490063420) (lf 10805715081)) (node (lf 12617924756) (lf 1008908577555300376) (lf 12617924756) (lf 12617924756)) (node (lf 5973401685) (lf 891789698409218060) (lf 5973401685) (lf 5973401685)) (node (lf 16980598971) (lf 972854491232010252) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 105564660326464) (lf 972888577971781706) (lf 6107144219)) (node (lf 139100905906333) (lf 8265105201110486532124) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 122609103093816) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 945837291111645204) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3350935) (lf 972886377069330468) (lf 872488965)) (node (lf 15100813469) (lf 1080983770423492698) (lf 15100813469) (lf 15100813469)) (node (lf 14832722117) (lf 1135023665873649748) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 7969660047360073564168) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 891810590539431986) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 7896161305839299887120) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 9298239990318203011150) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255348851) (lf 7969903241739952013320) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 107214597963800) (lf 7969885260326791331908) (lf 12013756563)) (node (lf 35737953558569) (lf 1008923970718318616) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 1004410478975811604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8117450174931155845132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 131952939393136) (lf 1062970466124005468) (lf 33537050976269)) (node (lf 565315) (lf 1135001675372658728) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 1004421477313478724) (lf 15101272225) (lf 15101272225)) (node (lf 3178765) (lf 8117459186528457113620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 882786900221427845) (lf 3342663) (lf 1044953867785797668) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 1080943082922508304) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 8855301946572114755638) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408036) (lf 74774575611912) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611021453) (lf 3178869) (lf 990899676335603768) (lf 11611021453)) (node (lf 16040419495) (lf 981870486713761816) (lf 16040419495) (lf 16040419495)) (node (lf 121510330785941) (lf 9298239996915272777818) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 666609713080860684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 8560262135479863541828) (lf 10537312389)) (node (lf 138001394393259) (lf 8264898035527627112476) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 122607492284452) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 945832895347048460) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638229) (lf 1080971125167358006) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 972888576562495562) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 8560280123490093989908) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1140924421) (lf 3539279) (lf 1062940778772758566) (lf 1140924421)) (node (lf 31338833174565) (lf 8043537100045640073232) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079569) (lf 9298023806540972556346) (lf 16175079569) (lf 16175079569)) (node (lf 139104127590573) (lf 882780298319167496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171591) (lf 3359103) (lf 972892974139195448) (lf 1171591)) (node (lf 11289920813158002606098) (lf 113261241024536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103366625961301253300994070) (lf 990866691188293640) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 972854491231846412) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 878301994170105896) (lf 8117540278809540624454) (lf 31337759301653)) (node (lf 106115557187757) (lf 7084387479601361141788) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766869) (lf 7785406500) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 909808493555646484) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 954870336271843392) (lf 778273) (lf 778273)) (node (lf 7047012421) (lf 8855419032465845207080) (lf 7047012421) (lf 7047012421)) (node (lf 6778560549) (lf 1062968266563772504) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 909820588183601188) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1062952873400696868) (lf 1597573)) (node (lf 2214830105) (lf 981901280086278228) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 954868685662224448) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3342685) (lf 8117459198623085019178) (lf 5033517067)) (node (lf 128104447402121) (lf 9297978747454954586128) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206032956583854226) (lf 8855419045659984740416) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584194665) (lf 7969876220142187741192) (lf 7584194665) (lf 7584194665))) (node (node (lf 1812111379) (lf 963877532305375248) (lf 7969885255928744820796) (lf 1812111379)) (node (lf 65424767508531) (lf 963875879145439256) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973401625) (lf 990868890211549196) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 76973599031308) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 113262785298510) (lf 1062960570519355466) (lf 12550643867)) (node (lf 516151) (lf 8855446047466539712540) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 129757338239032) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1062930883168108564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 108859436351524) (lf 1409392645)) (node (lf 1008911880453062800) (lf 1135039060579942512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1941701) (lf 1008926174841929818) (lf 1941701) (lf 1941701)) (node (lf 16040960235) (lf 666607519426314248) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094371930116) (lf 3178861) (lf 972875383832248370) (lf 1206980094371930116)) (node (lf 15771984011) (lf 9298113855443775946768) (lf 15771984011) (lf 15771984011)) (node (lf 64327403610181) (lf 8265123246295321624660) (lf 64327403610181) (lf 64327403610181)) (node (lf 7718199347) (lf 8117513223126915891208) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 116553870237720) (lf 7748542345840383574084) (lf 46730922074131)) (node (lf 1405158271937331240) (lf 1135026961187029016) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 138003542139035) (lf 1004418175557320724) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180221) (lf 7969885229540465754124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 138551552737404) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 7822239234749645635624) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1062972120760156228) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 7748542319452104507412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 1062970465587003428) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 6715317483540607893520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197967) (lf 8265096208204882935862) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868452) (lf 8560036922513145774088) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11611119757) (lf 3342709) (lf 909835981346619448) (lf 11611119757)) (node (lf 15973302414) (lf 94569274605592) (lf 15973302414) (lf 15973302414)) (node (lf 119311307415701) (lf 74773166325768) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 927831143905607708) (lf 8707854102468317904964) (lf 954848892909928580)) (node (lf 138001260044443) (lf 837764099160358940) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 108858027065380) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 972854493111320588) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 8855301938875533361192) (lf 6912925767) (lf 6912925767)) (node (lf 1990819) (lf 1062960569982378058) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 1044916485195890708) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3293523) (lf 7969876236634862157862) (lf 2751602697)) (node (lf 2751782921) (lf 819749699845537808) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222141603906) (lf 8855446063959214129210) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1957999) (lf 972852292208754696) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3506559) (lf 115456506216504) (lf 1140973581)) (node (lf 16308953267) (lf 123156845821976) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 74774576095240) (lf 119311441748167) (lf 119311441748167)) (node (lf 17181884648) (lf 76973598867468) (lf 17181884648) (lf 17181884648))) (node (node (lf 48929945329673) (lf 963877533915988008) (lf 8560280150977884684358) (lf 48929945329673)) (node (lf 16980091067) (lf 7600923335263932383260) (lf 16980091067) (lf 16980091067)) (node (lf 15101305045) (lf 909818390569893926) (lf 15101305045) (lf 15101305045)) (node (lf 8658067553) (lf 1062930883167944724) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 1008911880586788928) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 9298239969427482083368) (lf 7047012361) (lf 7047012361)) (node (lf 129757943210180) (lf 1062972122370768988) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326245) (lf 103358120001572) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 945863679390810148) (lf 1597575)) (node (lf 2214797329) (lf 1135023667417153620) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 1080969475228827712) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 6272559592575707807752) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3440993) (lf 882803388063350834) (lf 13624254603)) (node (lf 127554691580040) (lf 9297996761853464100880) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369477) (lf 9298239982621621616704) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 882780301540491272) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 8560199080687033729084) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 954876376337989656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1062972117002059788) (lf 6510288921) (lf 6510288921)) (node (lf 68727732084845) (lf 8117414146134136815628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 116561320181844) (lf 990907374527807570) (lf 12550627467)) (node (lf 4362543137) (lf 837764099965665320) (lf 4362543137) (lf 4362543137)) (node (lf 12986944728738600517664) (lf 990895278490615868) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 1062960569982205988) (lf 4630683653)) (node (lf 417827) (lf 819734300642705424) (lf 417827) (lf 417827)) (node (lf 1941645) (lf 1135030262943416416) (lf 1941645) (lf 1941645)) (node (lf 16040943819) (lf 882780298319003656) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 3309933) (lf 882808885621522488) (lf 95118293049483)) (node (lf 130303739125901) (lf 8855446040869469945872) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 9298167936022699835476) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 8707836055084459556872) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509573) (lf 119859854393368) (lf 8707773037675025088580) (lf 46731190509573)) (node (lf 94902964506261946789871642) (lf 774711505353768988) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 1062930883168165908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 891789699818504204) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 927848737836482614) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 9297978760649094119464) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1004418178912763974) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7969939277134040809492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 129750157590564) (lf 13355786375)) (node (lf 15503532199) (lf 8043483056850111528976) (lf 15503532199) (lf 15503532199)) (node (lf 1974479) (lf 8855446061760190873654) (lf 1974479) (lf 1974479)) (node (lf 16980484331) (lf 8117333079141820743688) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723147) (lf 3187075) (lf 1044943972181000248) (lf 5301723147)) (node (lf 7583834153) (lf 954855485616750616) (lf 7583834153) (lf 7583834153)) (node (lf 972894631594852500) (lf 122604673761288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023667) (lf 8707529812508821061644) (lf 2023667) (lf 2023667))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 1062957271984472132) (lf 5838675991)) (node (lf 1126003273486385306) (lf 963864888726962204) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12839492374438441861204) (lf 122609640030244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 8707908114877520871436) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 981886984287633466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 7896161319033439420456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 990907373118521426) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 882796790993436708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454789) (lf 3424599) (lf 990883185271996454) (lf 92918464454789)) (node (lf 57727112241161) (lf 954857688666898448) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 8265069192104676802624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194347) (lf 74774575775752) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 107212047581200) (lf 118755041148984) (lf 2214731785)) (node (lf 102816619585683) (lf 864791188308672536) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 76972189581324) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181769944) (lf 8707610877302113878028) (lf 17181769944) (lf 17181769944))) (node (node (lf 84628054252200188107210772) (lf 1080956277062172707) (lf 1062958371496099910) (lf 84628054252200188107210772)) (node (lf 12953559213) (lf 8265006121918684200988) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 122606687518758) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 8707610881700160389140) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 1135014321366990912) (lf 1319067) (lf 1319067)) (node (lf 7047159817) (lf 954863188104085558) (lf 7047159817) (lf 7047159817)) (node (lf 7986798663) (lf 127551134302303) (lf 7986798663) (lf 7986798663)) (node (lf 3424553) (lf 115454224302116) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p35463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff41f89170a4cf1e441d5526590021eba931c7650eba1bf2930c03b24bd0a9e11e8097054d497e2f383c4908b2264422525d823600f425791ff23ee050a3e4c8990f911f2e41787caa4b73adc76384ab1d31496692c84c109523ae292cceb7095e3b1a92bc5c70b921c6a92ac5bf0b821c6a45dc6131175494e2f88609239149463c38746a49f1e4411a83a8a49b1e1c1d4524b8ef20e8a924c58b0ef6168a923c231075149162f280332441478e2f291e2a47b17a4319823d0126484415288010fd948de3d487c4a46747243c0877082f705ec0bb8f889027025c15247a991be204a3d3c7a70bda17a48af47a7a04e179481441ed8b1621ec43f87a90f4e226c43485a303da114241fc13309310c761cb831c849f093c41f521f8b2e473401581930425485e2c585a30372483644e87db91ce1f6a8e4c70b0e12176245dc2412391228e3c683aa890f1c44243854290b720dc3d5c8a511451e8e02491e900551e6e383819106851e6638b87958cfe1dc20f3c231022107960f281ff03cd1bfe2dd92170ca909362f1824c8c9f1fbc127c8e10f55092e2ed864f21f617cc80090cd04720104127864f21f643fc3fa87a3108a1e6486186ff21461acc3f6879510b6204c2f990cd0be243f490f8f0f075e400402082390bb617142e185c10b7e0f14919824b093612ac90690ef21ce125c318852b082e002404b82f121120cf415d82b88f331fd43d188450fe21e6c45d864f21f617cc86683af2002010487f85f121fa176c39483c50caa483431890e68dff193c87d85f3219a0ebc87f9201060a3e42327c7991cee40041459245247a439c2ed86ff0bea43f431891bb0fe21e6c45d92370d2e193a91bc6ff0bea43f491b90fe8dff1e649128e768df71bfc3af86faa48b00cc80052438f061d0291ed23d2483109c866523fa4561fc291ec79907fa39da91dc87b11e21f32906c4c3097a12ac7c890f921de04a4906522587fa433290dc7270ca948362e185c1093612ac90d4799a41a43f43cc85f5244948369069000a427170c2de83e6a41b19243cc86170bee483490952278b76485e45b88df1151484e3cc90e7013e3c3c05390890c6608e42ed9213242e1fc23fcc72709821b3a3ccc7f92002489c86685f521fa176c91c82490fde1e6440580470d2e0ba407a8082849308e41245239850a4002908c239242148de393843521f148d63188650a44f400402083af047243fc2ed9235008a3e449139200a46b400402082390ff243fc2ed85c50b8600ac9199227908a1e8c3fa9226a4670ebc90083c51f2212ac09490ee8ff30174834823b0bb6400413987f9049148c606c81c3039a084a917c3ef219948b6420922b91b622ea0e9c1d3021203623fcc05f21b617ec02e90690fda1e543fc8051047609cc12a5229834e055a913c2850499489612590cca44710f4787479f8f3e234c367521fa00200e487f82390bb6093c1d785db0b8617043f687f50f2a1e8c42d8845078a480424d84bd09563e4487c90ef0252125c295853321ce02543188416a43b1bbc0b583288497487c873921d108a1e8c3fa88410f361ecc04f8f0f244a176c046824b0161487e91285db243e21143d187f52445489601d8035244d487e87f83af0bb60f1424d85c1004a008490084bd09563e4487c90ef092e489486d83f1243e489e73b92051e1d489601285c10042125c0d084950b7a00640088d9307ce13fc076821303a2055a911d001244308e4127521f8a560ebc04683ef07e243ec73b92090be203d487e8631016247d420b521d875e176c2e080250042027c787803b078a126c87f84bd095643e490dd0ef0a66125a90cc85b11be20f290bc79b1176483a90ac0fb1ced092e04f8f0f0076029c844823d242a092c800521581ea0064008826b00ee021473b5213a002484601c824ea41b17d487e86310766400487f85db0b8202340128021241a3e44908843521f21c9c8f588b70f2a216c20b852b0a5a125c87752118bea43f431883b321fe176c26c84d121f243bc393852d23d6476c20b520da41a10e4787520f8d2e1942906c03d21fe023411c91ff0fe210d43cd90f90f66482e0d880b4a41300640088082a40f216c46f87eca40b006400892038216020a900c5eb007e130c1e246a18d421a743b851ff8bda093a8fec6ef02d614128fdc21d03fa16843f188f1113547e60a291f78fe61f1e46187c6a3eb216c46f87aea3e706c405b51f18406080416c876b065547be34282d8a3db1c342a1408b813a0362044c08b001e022232bc6f10de61dc2329c6570b66194a8f5c6310ca947a6092812304251ff6577874b8b321a3c22d47498e921d743a547a58f4a1ff2426c8991099479e46791e591be216a424c7951091200646f8800a3c71ca432a508d8c6618c484648758f3e21d245ac7991169205e3cf881690971e6442551e190be236c43947fb8ff6238440a51df90c620128eec65523b7216c46f88b6a3b323843fd51d78be640a2431c7a310c5475626b91d0a3a7237c3fc51d1876e0f32401c8db1005473e45087bf91961efa8e6c16502d200aa8e5c16702c600aa8e4c06904d1471e03e807f0055471678880fb1cf1470e100820703c54706101820903c546fe25e84a521ed46f61f783fd07f23a928ddc239049546e63ae91b7832e0d728dac49f09623f028d9c2290745) (ReplayFast.packedGroup 6 0x200415252eb8cf64baa98cc0e7262f0aa416b53158e6623b63f088eca627064438383448a630644298531185460b12987d28d0b454c360af8182a61706642a253098cf6113a983c18f0aaa1c0c298530590b223aa981c41b0a894c062f492d725ff48fc32a52f3843a4bca97ec1a30e32151297dc13d03754be61a282a305ad4bde07382d6a5eb19b43a052f3a5b24bc690681bca5df039c96f52ed90b6168a975c0dd089d4ba633d83d108a14b9e3ea8836a5cb0f4420252e3a4960212970c18f0e0611d429752df8d0a0b5a96ec68f05ad4b6e32482c4a54b21d4421529d90e24b4a94dc7030a5d4a462d0928d8e664a1e469889ca4bf03340ef4807900e1fa292ec7a11135494e11683aaa497016402d8212a46307f4458521b8eee156c2d052178d0a0b528ffc82d114d47ee39885e50e6547ce1229286a367012491848f9847a4a4247bc58b23f523d6120928c91e7087490b48f184824ad2477d2af2535239e01b91f28ff317943fc48e58bca486a470c5952549237e2c6929c8f2b1c2c3ca48dd8482494a46dc3932495236611c925c91970ebc92f48138c6a204a452c03d23fd22662f69220849b08e412641d38086074a445c7810e89091e11c8246854b08f41524419876610622d1c58b0b450c7e1cb831e84af08ec12b425584760952129c23b04a5096611d8258882b0ecc20a431b872e0c6a1a0c39506810bc611f82f090770e4c8d943a387260e8a1e2c3af078911ee1da847a87bf0ec41ef4477876a11da23fc3b508fd11e61da84788a631634298444f8b22113a3f1c83b0fc520e641d8838905b20ec4164821907620823ebc83b0fad07f645281fc8fbf22943ef486d914a21b242cc8a511151f0645287c0905f229442c47d5914a1f52408c82f10211fde41787f68f7320bc3dc400d9132003244ac89911291ede44c87b690ef226443b48c991962322435c8cb10d5215e465885690f3237443c487f91ba21fa42ac8dd10a90486473812091a7239c472488991ce2222414c8e7105122b647888ac8f4323c43d0488791e2221a43dc8f110f5219e4788866904f23c4413481b91e2206a461c8c311a5224e4618892904b230c412489191b6224242fc8db10bd203646d880c8f67236c3d946dd91c21b72411c8e11045202e470880a8fd7237c3f5479391be1e4a438c8df10e11d6e47c875a916723cc3ad48b191ee1d6a457c8f50eb522b6477875a8dbb236436e45bb915e16ea455c8ad0b7522a645585ba8fd722a42dd47e9916616ea3f3c8b10b7507f63f481fc8fc71fac0fe47c38fce07f23d0c7e303f904863e18120801b1e84006479d8f3a00323cbc79700191e4e3c9800c868f0e541a3433f872a0cfa1a1c39506850d161ca83448a5f163429744f18b1e13c227ac58f09e913be2c784ee89e7163c279444d8b221132228c59108a1104e1d98412882f0ecc20b44118766104223ec3b508f916862c585a08b3b162c2ce459f8b16167a8dac4b923694ace11492b2879b0edc1e651ed8b2a47b2933c23524cd4a161209284a527090c949528f877a4a3a96cc22724910a9e31a82a6907f1b0441f5201875e480296bc5e92421484e02f92128f370e543cd44878b2a121a96ac5f323a9116e2cc845a8a7f165429f442587761092248c3bd092109a612082688573090c15c4499877a1262249c3bd09250fa61dc83e88a13165c28445078b2e141a282c5970a090c0e122830287d70ee41f543e787720f9a1f1c3b907c50f961dc83e4892f0ef424b45018b2e1402281c5970a0516c62c985b08a8f16542a345438b2a150a2a0c5950a8115162ca8544a5730ee495c5283877a4a0a936c24324d947f62cb91fca5a7233c36652d182fe4b3e44f87d191ba1f42966cff9098640223f2c7e503f91ffe46e87fea597207c441c8a51105207646e881ca58b4b1436652c98d0a1aa2963c2a906b14b1642288d4a58708b41d452c18f92235295fc6110c121bda95ec6590cca176295dc77105a2084a95cc0690c260faa95bc2450e1e1c2418152b581de03ac01552b38b161dfc2d052b18efe146c2ac813d1c0a483495552afa55e128425d84b71f3d4abe95784af09563e82957cfbf0986450a2bac70d0aea1d1224ac3bd09294ab607391eea557086c1b292a9831a06ea953c4af2289451e26184af228d4a960d080e304254a8e10e92a1914e4a7e0dd87e190761f8294ec1910e0e11d42974e258e1e0d6a2d2c58b0b490f3602383cc8cff1a0433f85d89c0b162c10e85590b41325e6458c9108ea325a0d9ce25253a06cc0da8e04a53b38c40d78e149c4b389470681b11d114a6e7d491530946452a94ccfd322b212b48cf52978ebe1d943a044958d82125294acd451bd212b46dd449582661252949c3bb0c8a1762948c633012616ec15288b3100f20bc403528f8252125a040c017003e0202946c60d25094a2e00d8080a5134a24252849d20414a2682184b1203d4a1e181802b0566067c1af528580ba09a2941c5950b2e1242306c6110c1a1dc2940c2a906b50bbe11f82eea4ff0ef40948494a4fb1c3c1ae47958f061e5293dc3bd09291eb644c87aca4f325cc49a833513d949de0228086a4eb0cac0b38086a4e70ee430383e6a4e31c3c1af526f832e078a936c645014e0ae2935c22d074949a616a91718d1a1a242ec514fa2e2453c1fb912ea2e3)) (q (ReplayFast.packedGroup 6 0x536e04a84158c6210523cbc25723b21e5a99ed33d27931de49e483a2a9b31f2c0a154d78eca1d7c3a153ed8dde4fb28eec0950c62477420a54d5807200cc70754d3a54a0f12a68c0410bde0f12a67d2ff2375532e08f94caa99b17bc0209220a9971adc23e54c9918622f2a63c135061d304e1b58c12a98b05143e388430789530e0948156a98318cc32a54bf8a5a11f2a5ec60728e952d636694b511a952ee8e98254a8d30104a3454b9878a48b432854b789560f12a5ac845240152ce13691baa8d351a48dd54b180be5222a57c4ab0d9952b60858088a95712b41e25469a8d21fd2a54c63311c9529e04a852d082d529612494a3a47e1942901c04324055286a2c91baa93f0a0c8dd549d8fea1edca4dc0fb0161526602e93b8a92318c4a4854978e4e47aaa4ac33114ed524e35886cca9231a44328548f861207640ab548d916a1872a45c1270605522608593b8a6bb09249ae861ca90f024c058548580660932a41d4410ff152063f68248a8ff21dc3fa547d8bd24884a3dd23f23d551e602085ef078a211c3fb9220a8ef0254a33547589ee51ce02f83e8a8e3025c31a8416a8df025405a546d89ee51ae2d38528a8d321141e254678fea1edc05a54658882077aa31c1330d820c0aa30c0ab2621517e46186cca5ab013496a545d8fe6230c364545b848e51663d980b0a8af1ca462052d38d660464969833125814b4e17787a925a54b060a192c10d99483e2ee920e8f671ecc3f85455800a01eaa29d443237551462f991d0a89f1fbc45a87f12456178c34b86510b6e1872a26c03d028647dc8dd544b89ee49faa24c4f7288f181c1f45445a442510e366944191861fcaa1fc04d23a150f635986cca87717cc1e65439872a1c14456448f8b920f9c24754378486090416a448f891e1422a1ac70703220d1aa19c7890c561aa29b0c6bf26c150c63828732a85f0bf4186539780564ad49cb542d807a091aa15c2d705b20ab412f85d8a8531d7c3b586a8a84f033411581e2a84b193c8dd542383461c642a154218f021be29d5c7772755507e3c586f8a83b038c072802a8af715eca0dc78b282550660c694178e0a0d0aa0ac7770a9a168aa09c22f0b6150463c5940f8aee16c2a06c219113622843d087bf03520402a05c2270b49502636d8161063d501e1b48c10a80b156c0de5403905222caa00c2eb061d4ffe2ad8be4a62b0da498a53fda7fa0a441419004a7fb39ec1428e3aa7f7208445353f9a39600ac17a83288f47027412187a2a7ef15542a98cbea5e308740c7854f0ffb4bc42d041ed8ffa2bcc5628ae915f22bec33d83d12646156c0f653f58f1a4f6a9f9d3f31876153c5b353f38a9a156c5b053f18a262b829f7c51f0a262bca917d0fb245e436a9f6c16b0a114cbe111932ea7d7153456a53e98e064c3a9f3c22303054f960ae815f18014f8e0c981dc825b04c40968212a7c3186c20253df808e021a9eec1e324de065415c53db84620eaa9ecc0110032021a926c38324994f5e2aa8416a7ab065c1ba81dca7a7065c10953d1832e0d7a9d8c07526dd4cb62c2932d276200aa9e7c25b05b50c760b0831ca79b06441a253cb839e47a29e4c82910654f1e3838191104e0d129e2c0ef04ca0b629e1c4810a0949762c5851502be49742d253a38d1e4e8a9e0c07503054efe32182b8a77b1c0c39953bb8faa207a9ced39d03754ee60228082a76f0b4c15991ca85ff0bfc95a53b590d622829d9c0d706f249ba9d8c1930296077a9d6c55704464eb29d7c16b0a0d4eb628d93ab8b424a1c39853a989321382987c777261d4e9e95a82d8a74b0ef41dd8540a74703cc16c431d8db60c7299ad33510d121be3f1886ea7430eac3af876127214e7e47681bca73b1f7c4155315831a1c1498a81bc8f871f443e1539b8092022a9ccc04901b14e5e15582d6a72b0e5441387a1068605641758328a71f096c16a82d30ed64e3a9c9c4290a8d4e4612d82d9271f0834195538d882e113a9a0c61300d20fa21b7c36f26814e2e15492dd81e64b729c4c0b1270f1ee442353858d1e11c29c1c045249600aa9c0d2870b414da610e851b027a4da4702537f8fb606f29bec1990ad6078a9bdc87f113d4de6444889ca68f1f7c41b5341a68e0aa41d481ff04064d029bbc767262d4dd613282ff0055487e0c98195238d205e062921e8f3b205c3ce537385464cee0c6933aa6e3064c0ca802aa6770da499d536f82ba060a926c23124994db60cc81e2a6d716949b4d2cf03094d9e3dc88c0a6cb219c22753638dce1dc29b0c6bb0ee14d7e116878f07514d7645a87eea6b720dc3d585a4a687065c9a15359807602d29abc05f01054d5638b835ea6a71e4c3f69220a4e30aa498b820924e14d460c6836503794d3e44f885508094d3610c934926970da498d53498ab61ddc2d1534785521d743b0835f04124c5a9a2c57d0e8d4d0e1549341a62e4cfe3b3835ea67b063499dc70506894ce639988d310654cde42b88a0a66b21fc279533381b607cc97c530383324c0a998c22700ea147c997c5a5259e060a996c0d302a2077a946c77b251a4b62995c2d305b21a2415c52e787464b9c0c15329a3960caa993c7190a8d4c9606380bb00554c8e289932187a24c7e36d931d82c213ca98dc705031a156c3bb821d1136227441387db11a60d140de873323f6024c3198651116e) (q (ReplayFast.packedGroup 6 0x11c481b85a707da414a80cd58d1742537c13a87af1fd6200416782a51fe5403e8058761074e1d9c802839b201e1d0c610500f8e524172805c7610ece40543a1900b201b18a4923500b8be6402c2e0862920321c9c809864b0ec20e9c3b5958d062210f42148ee7201a00ec04a94df0df21ebc3dc84d523ca211c20b92610a5612ac947900eab2f1edca6f559585c2295205bc0e7022102ce1f89036800302dc00080b2ab27017c9395247975e561416f924718415646ac68a7b05be298aac7c51f15ad563617082e31741562e07395898456033408847b18f62561e40582e4ab0b2ebc1708a86a02f55f482d8629202e401c82f839b0ec20e9c3b387430ede1dac6108ba10e560c44184828d04ea415c7268fe911ea0bcc1908c0b06d22d640e881c72575560e1e89034ab03039c169557f9142232434d557d8c2e55ee3b0876b0ded55e65d08baf06ce2e7aabbc1ff04120442abac22b03b94b0e5d792c3173e07fc0cb83a92ae14b0e1b3836917424b0c59f553980be0f9a30ec4592a8917f62fe861c84ff09fca9c8e8d00ae446c909c459242555ce1158110aae32ebc59f836b174155be16e8c1ea80f3104608940706ce4b0c60f556d8ece0b3c1ad556b8ece1d843a1540796ca501c62054a58bd252922fcc0390bf150462939410a72f50dc9cb542ba2e250aa9b5c22326d54976111925ca6eb09149ba53e78a3e4f9aa88c5e52a2152ae01f94aaa89f0a14a2753e98a9a4fa2a02c21d28094eb63bb93aca763087c9d855498c065522a95c54f2a5555a601c91baaacf00f48dd54bf895252faab2c03b0789558e2f391eaa7ef153c9fb534386f24d0a97ac58325e94b862a992e0aac31e3c1d5554182ce5502a6ac04129a950661b49418a897132ca25537d845e4df29a4c21d26914c0e2b99302a4c30ebc9304813847a204a452c239114920ee3bf883a8af7149c2bd555fa7fa0a041478e4a854b024c31982a4a75f1bbc9d746058c0618143b8555d8ab64a32aadc2a9246d556604e809905ad555e2d193b508a155560cc8542aaa7011c04153e780f20ccc9f3554d8e225532aa8c06707c9553e103820103bd55360cc848b0ae6150a247c01b02ca123aaa5c63f0849552631b85f10bb1551e2c28573092d551630583e6aa87018c109554184c20caaa9fc5190a3e291aa9ed53d197e147459d553d8a32147c596553b845603941094fcf897a130c7e755398bfa0952a12d42500f554de2cc80e904254b2e110817e927b13c4965831c927724ec49e85d8aa6b086c1128221147154ce44888728d0f1a1c2ec54f781ba19ec2284791846a1e442d84651a9b618c422394f70ca154c604e82b8aa5f1d843b38740aa5b1e0437a52f9830e082497c552b831e549aa94c21d0375549e10e81bca6a3086c9a8552585c62a0aa91c0dd01c21ebc05855218d660bbaa5fc11b297d547e0ea809d05764e628fcc03d23f246eaa8ec43f1b6d49f693e8b88909b21343fa551ba3ee5452a8cc1d52731545e25786ccaa2b00f40a1548585165212a89c05d27bd34a669b883f1a5137666ec852d1bc9333e6678b9a8eb71f843ad55118e4e1b1a667cccf0a9e3342a87c4d529d554361e293870169542e35887eaaa13069c38e858884ff17f4029827f04a9541e31e82b8aa0b0c546b95503899e52e2a7bc69108e1218e2cb8595099253da3f3c7cd03051f0e3e1817c801714b41d994a710c2218c43a87e7001611f2a80c63d0ce948462f19210a9ff161c0f054fd899652e2a7dc6b30d9d53e690c88caa9ef124c94180130b824742a7ac79f108553ce26483cca9e3173c24c54ef8b2616545c68cbb0a9e32faa6cc5950b3213ae05386450849112e01f94d92401112627584e90896112491854ed80320362a75c5930b2e14a2070c0df01c21e4a59bc5970b2a20fa59ac7630eda1bda131c32906560bdc13185d8959f2b3ca758b350ab62cdaa75c54f0aaa2ceaa74c38d0e895366a6c8846a9cf20fc27054e58cd21aa2a71c1eb0b49532e02e8086a973165c2ca945f8252124a41fc3bd107d510e02f83e4a7d71e142c09412a4fb2e3492cc54d170d48de38c81a306bd3ace1b583691611390e31885e7297138ae120829a9c430ddc93e4acf959e4fac5684e1f8f121bf240cc1190d66050c91b82f0876b015c12a41b3808e11cc0d983b5086a49621dac047076a393c0d9811b005a387c40c8eb29c3f0ed402381b31c3e06c421a8ec69c3f025401681b3023602d43e3c1450f8e1ed240cc431085e3b3476381b10bf11bfe1a4926c8bf347e496b43b5886e06cc02383b51c9a08e42f685f90fe622922fcc4af07b71ac4a2f43b58366011c1da83db0bf210d472445f991ca22f446186b10ff10f6e0d98047076a18c42138e42876b179425786b128864b5a0d9c435009a011c71b8e31094e06cc1ed8e348367011c0268e31094e1ac470e85ed0472012c0168011001e0ed42188e2b012a14b40d986ff082e218443188750fce11dc2fc84e507d20f5c71446ff8d6218bc31a8e1f057a0ae419e83491c42047c17894cb10ee20620d9c1b329c50fae3fb92d687b7011c0268e1d0d6217b411c800f076a109c21a8e2b1c620254318872711ca14b437f88b70bf20ed48f288710fd6106423b844707b613941f58e28a9c717b4a339220a9c31c3429f54df812a02c2a6ec6e30a51) (ReplayFast.packedGroup 6 0x4e32729c2df05060a04ab58c21019a2d642ad843d021639e24b5cb590ef61d9c3b092f5182e4da4ad6448da6922d9217fc77f0452310405585c30ece03345b2836b0ab60e8c41a8837103a1f7c9a89405182207c40c3835d06be032417582cf0636394c603810905fd0f769038416831306140b98bad0ec24f6c2358ba10efa02ac5d5822903120f7459f923d10b622743ed9351173e0ddcab543dd81ce170c2de876f045602e406281932ad607241be82130383578499541898d1e2e8c5d58ba104521df44b580ab0472170c2ed87670cee2ebc0668b3f2ae2156c9a495f11136227401e88670fb646eca9594050fda2ea40f981870312062caab844f0f26102402883dd0a8e2e9c24680bd2b9506fe0df81e9038148f63b387610a921d0242dc5a326921524a978bae84ff1a5c13f41938ede472c9e982132656064c132802a83d72cfc5d092472ae2216c9a4418582e60614ab78761074e499c1d58c3d045a2d941b1836d07063044620931b26910616979956f0ec20b84afa9591074e499c1d58a83042a0d8c1b6838314f256140c687050ab64d24987889b113a209c3ed933b247a50120c0c18503d60602afbc1f1037557d6ab7876124a54bceab78761074e499c1d5822d06c655bc1b68383175a56445318bab173e56142ad9349031a1c1444d92f3251a209c91e933aabe74bd45d255f18ab64d2490681c0abdf499c2385595898651e2ac8d595167d55beac88bad2ade2a12af6c3e701de0b4aaf5c0690c3957a61a48390abcf066c8e355e586920c32af1c28f04ea3f9aaf0c06504d1577eaee8e7b04f23942aeec29104ee41b2aedcae517ae0cc45de55d982ae0c32aebc28d04ea38e2973c22125cd57560af95c2ab8f026cae355d380b61422ae8cae517c6146c5f955cf8ae21d02ae6c46b17e556a672382771fc54ed607595a898bb057c0ae8c5ca37b4ed42d24ebd9d7a46f474b55b7841256dc1694ead9d5a3b2c1f78e9ea76f019c27e83e885ff0bfc10693b685ff1dbc3b5821305fe0cb2ad0c56d0902136aacec7670ec256823d8cfa51f9e3f5a0b9c7b102e63fccace87612b9a4f6c04455cd975a56743478c1f06c61d843b5957b0df23094ac98af9066a4d6c7fd8c3d07a21494619559dab3a18a4150559d8ec25734ace8c1eab9b2eb457c833500f238ea9adc2210a3e4d6aa76c00f29d9572e064802aa4cb3fe49328e3aab930b8453f55c783920362ae1c51f265d56be3b780192b5e492aaddd38724c156bead79580a5774aecadd8e3f07da3902addc3f507f6406aadac22926b556c622c806907cd56be1a6932a82e71d840b9959da4ce56369ed9384ab07298c03c8a3c82e73fcc0b940b38166393a95dce4720420fc481752b987a24b94279887b10a149961f88ffaa3af00dc9324ff38ec21dac31486f682e71ec40b995ac9edb3d9c16f8c1507a230627b3d5b1174505ce3b587610df256441b185bf0ece1dbc0b983051eda56acae08f6705be56bc71d88f5021e49dcada95809edb1d9c3b0876b064e0ca41678265040e08040b1836124ee02dc02481d50722055c26a87409ecf2e84110850b2b224d6cadd41738ed61d8437b85f30df21a3cac8958d06c616f418695c32b560bd495c86992b3a3db416f95af182a4aec13a81731ed638747b2810b059e3b3c7b3803b24c905ce3478c152b5e0bd42f986170b8205cc7f991d7182e04f426184c1095e2d648119547203d475e28585230a4e3064ae28c1c9fe7475c7278feb007e042c1678ef71fe649961529265290d4aee7fc90091ed23fec26183d1182e148c60c4f6d8ed616f434787610df21bdc1b185f32b8656acace92b90d32185cac880e70b821dbc5d08ba30442560c95d8f791ed63db41f883d11c3a571c5d3810f174a05ac9f684bd0426125c29a8f72ab3b49cc1f184fd04ca0caa95dcba104421dac3b086f70d1e2e8c34c85f30c2e1be4ac880e70b7a1dbc0ba959d2576571c5d2813d098613042578b3f2046407c11581cb092a13ec10955c78a16148c2938ba7175657169729337a66e169295dc76b0ec21bdc3478ba30be61be4ac885c10ece1dbc909810f021640dc1e88ba702d6148c9f6832b2576125c29d8535088956765d18e4f1c7e130c5d28523174e0f8c1e88e40ab073fe48048f690986567295cd027200e417c7bb84c302ea3934ae282df04ea305460b8fe90a464ae4ac18c18ab8b2e945d185232886560c5d355c38a160574ae090071ff240247b486990986567416f95af182e4cbc2938c1cab3b142c5d08ba50442149cace55c186620ccc5d055bf88d63012adec0311c7d56ee2358baaab7311ac60e55b7869a028c99555b58032492cad9c34d057156c61e88ba6ab5f01e45d055ad95ae0b7c57655ab97f60b7c5ce55a9813a0b4aad3d2d10b4956961e884f2ab472bb41718a3cab4315f43a0559f94fe0b8c60b559da6b62eaaacdc20d022156661fb83fd2265515e959885b90b620ea9adc77f26b620ea80bc52708e1403e2d38470a01b3084805c2e3150d1ec63b0957d202e0e9c3b387b1183e402c1cd874328ae4022805d015201618a45d6500b9fee1d841d38c1f066a2be23d8c761074e1d9c805900f0e861ec4806501984b60caa3d8c72d0e52416480491d7073610f42148ef7208200ec80c826b2b321ec4a6f559981ea03ec727868f2426)))) (q (q (ReplayFast.packedGroup 6 0x265c2ec5601935226ac2ec55ff85ee0ca2afec68502e61a34316957aab831b6c0b087670ed621fc40e95c0a5a3146c111813d25a23812afdc7610ed61be291cd23921f557e681983f120490bfe36d82feabeb17a48dd55f38a3e30aaaf8c0dd25e54e163429384abd71b0426f55cb84860904ac055c189e20c7423982eb0d8556de1b68b9e920b241c48285d8aabf0db41d353fdaabe0a349fe5365a6ca167a950c519043a156495055b18a8e56be1038508a7cf05749f355ad84460574a0355ab8fb654a2979c16125e55616381818f0e6223b647681baaae31c141a05381a70250c2979c3d10db64bcaab6c47327d9551e0ae851f2a5554de0af952b8eee4cba14ed539053952ee41a83a2a90304f40df52a1a542167aa03d2d10b3d5006179921c82e705cc312957a9eeb0a0c7ba535f87024d7a9e8c16109e14a8e95185a2a75b05740af8bb8a71b48342d05365a41a549a99ac36d26370c0c18652f583fe150a979d33508a14bb60ae8f6ca58708aca9b523ba476060a95cc46b1879491e2ad836b28ad48f61119072a427096c14d51cf82ba4cba479c1f111e505ce0b985f12af520ee3bf92ed107546f63bd85a4a2e705740bf514f826a500275ed14f1d7944ce1fe83f72035446e28a8cb4a1370ddc3a15099861a0be41c85093a3d205b2839c77b2afe16927eac77925cd3db63bf95c29ebf04bc1094f238ef6570a0b9c5c502e53c0630083de9dff068c0cd849694fb05ac195496b92d6062a0b9cff302e5216e02091ba8dbb52ec3f645358036020a1e9cc1505c629f21dacf5f1c320fdc79e42ff82c24ae20f5d1cf0201062e30083b4830b2fec1718a7682e706149fa81728313086c1b588da82e705cc0c58283050206240c281eb183e11ac17f8c3c865b222441942ff95f21dfc3b0876b2b864d6c0ac815d06c6301cab5940705e655b419641eb85060a1414082df0d1e3054073846b183a1dec2e095ad0ede19dc3b582230a3e570c2d281f702b2057c44f889b1832215443381eb080a101c2278b59079e0efc204822b0a121114096954683d7147c9b49479080d062e0c4818502e61a3c073818b175a2e8c34b82ff06c607ac036846b17560f4c59f85352b5a2e84114877b0a3e57042d295ab113e21549728407174e51e490e92b105e62e7a29acba104521dec1d188370f56216a1e9c46b175601b41b185db0cee14d4ad68363174208a43bd858b0a3e57042d28249113e226c1ba838d0fde21545cf8baf25ca101420394390e0a0f4ca3c86dd0d8a4eb229acba126b656b217fc1850312039c5d681eb00da11ac5d5877b17420bfc1cd853521262e841cd806d08d62eac3bd95ad0ede1d8428f95c326d6056409a821303ca161c96145358ece1d841158ad7167e55c49b495f285ff06140c480e7175a07ac2358bab0ed60f545d08ad705fe4d6cae0800f24ea56aa1eac05d05ff021c13fc045062107ae2358bab174208a43bd87670ec21dac088820104562b5c59f851f0b4a226c41381eb06c64d6cae095ab06520bcc1c88b9f25ea4ac45d241eb967e1d8413f956b03d509fe3b595c12b560ca4ab582eb05e62ebca0c8b9e831714d40c2818902e62eb45d0827f05fe2cfc10d836303161a3c5d080e70bb61dbc087846b24262eac1ea82cf2b6e56bc1098eff174e3d9c28991730a524f7c24d947922653bfe0b58ad7173a3986198935a87ab1a3c5d18ba10efa03d43b3876f0ec219dc7809581213200e447a8f6d23764ebc3fa850b0f6e1694058889b011e02549b242ff86c6062c0368ba10efa039c07a85db0ede069c1158e531e0211ac1678bab2b6e56bc109907302b22e7456b83312b85062e5d080e7022208cc56b8bab26b6062cae091f12b5509fe3478ba317422eb407380f50bb619dc1ea8b3f1e46086c01c91bb0fda1fd48e987b70162001404780951cc2424c17f827f04aa44ac3009593223539865d0877d022208cc56b8bab089e147c8de43d58d1e2e8c07a85db034e08ac72980b71cc2484c1678f3d1dfe0f54300825512d7474ca404535830a039c0c480f502e6176c3b3876f0ec20a8cac08bad12d623d402e9073167e422c791836300ba1d9c3b0876f11ea2e843be868f01ce57ac79e8f6d08d6043c9f6816b275e2eac109850b25e22ea429a853b1fa93c8e7919093aad655c2845c0390f66521a839c0e70d1e03d42e085db0ede069c11592131ca63cf47b693ed02d604b41099547032a0664aa58fd5a7be1112730c76727a23c8cab595789ca700e400087b38f6646ea4b5cba10efa1d8433b876b022208541198ad71756147c2d288a111921a6c30b86f6891b3ecc1fb8fd485ff422c16790728393063c9cf93bc8383064c75f8eab07da3a720c9c19322660fd48a8419387e20fec8b9418b8b7a0944167818b2b62064c2f9909907ee426a0c9ce61059e39620c5c5bd059e56c4730909307e242620c4c18527ea0614235817303120a040c2876b0316307c61e81932ad60d8c41d8837247a1eac959850b2841064e60f828304da0a0462082ff06c620ec41b87ab019a12320c5c283050a0a0416f8c1d1ca6062c4b580e70b8616f43b7822b017203140e4837d0426064c0e0418b86c61a3c60a877b0156176c33b8c21019a2d6410e93492be2226c44e88a1007a219c3ed88c9244254aca02869b0fda07cc0c5864b23ca) (ReplayFast.packedGroup 6 0x26c6301862c935f156409e851b043e01d42cf8821113a07c4ad549ad84820a624d5c48b0d8526a61418e548d0f085c34383a2932304f4110836b0aba236c343c835106e1f443ef8686931f5514284498d877a0ee49f689a29257161c334952e8907120c282492783fe0ea2482c1590a1122ce10391ec9103065c1ba886b85e60d72404c58503c91a2e1208245064d1a1eafb817e83ef163c9708703111222ca0c2c55d02e750641b4818d273904fe7c885a71f250386345868680e305cc3b5868f0d1a1a14afe813f135e26cc8b8818500e224146198af901c230f409bc527283d038634293f5183e08843478c250efe14542d2889f10fe58649918c0680e357f4135813f030a03d4174880902e61a144d789b322e21a3c61286770ed6249c6198af9185a143c1e893f5183e26c44d6815f0442583c60383310db607dc440888510d61f5c0c192cb00e204dc0708450924f1a149fa8c1f185a039c3b5961515f2301c0ae833108d64fd460f8af9187a146c3bf92d116ca4cbc0369588920b1dac0df41858d0a04fc54293850ed60614a0f48af85f60d720c2c68f0d0a04fc61280dd02e626bc4d991712bfa19dc3b5850b0a4a30cc97981849043156409e859f10234b3c0be4185ac1e301a09fc13f030a123e293876b283d061609f846b027e499cad1813f24ce061428e959e830b04fc235818487a70cc460443018ede47a40ab4185827e499cad1868f027e1a343b38761091e08bc2bf85b10a4a0f8ca7495fd027e499c34783d30a4a263c1e8815f0b2205cc3468689120a1a1433b876b0cea40343ba960f030a0e5c18086db14f65694198887f21c6438438f88ae891f04fc3b5941f027e123c0b9868d0d1257f493389052b3a192434783d30cee1dac292957b0c2e583c0c2830114f62a043be83312b82231c34d448f8ed657f409f81730d1a1a249338905201a113c3ba868f07a619dcb078185060229ec52a8a812a6a0cc41b595c12975113e292941e86030b8c06e92f3183107de0b095a4832b065c710413fabfa1a24346868f02e61dacac6813f183a5804a928af7032a145c28e8c31037e30aa0cac77d0d1a1a24b0081951862057c110868d0d1258043478c230ed6583c60283310db65694442882110721f5c18e83a325960bac1b194c6832b08843be89ab13521a3434787670ec219dc3b59615037e123c602815d0662065403691c725ce060c1b187d3119255ec30b82970d36560432482b30e86303c1b38c3e832b30ac11080e70ece1d84ac48b63027a05fc3e8883507460d8c1b2836b181e30fc17d835d0e8a1d0c2219576827f1a24346868f02e61dac09f851f0a32144c5798929037e2bc209fd3852b96039cac695fd0d121a3434781730ece1dbc3b0876b032a2bb411491bd113e226c43f8827060204fc4968aef12524c8c579848f238e55ec37c82972b020a8c15980a3014e2bac087821309f61b0c2a382eb286a2bd209fc68f15da0c0411491bd113e21fc07386890d1a562409f8af326462bba09fc229237a22743ed889b110e219c1c9877b0cee1dac49481bf15de249c4958ac515e21564abd861720e619240fb8811089e23dc950952701be04e409f9522889f1d9c33b81f3030e063c2278af50812122c2a348118ece1d841b1836b0e862bea0fbc7670ec219dc3b581f702b207c422883cf0a1211cc2458af50a5e1c0c3838afb21362baa180c68d0ed61a24494960f15d106569c2958d2bfa05cc11191bd113e1f44180815d032a0cc4ada92cb06c61c8e09a8310837f148cb0641958ed605cc347868d0d1256343bd938501ce572c11191bd113e1f4443f95fd06024cac2ea815d1136209c07a826b182a0b94991880f102230643db848f037e2d64115958900da471c0be80b9032a04d40ef81dd0852161c2b9836306ea02a46108c1b18160a8c38293cc837f088c8de889f10fe4c8c60c8991131a1aac0ae83970fa21eac3bd858b0ece1d8433b876b2af61be430b852320e6305c324813d02fa01c40df83630e863084391864d0c9622c436c87e8837f156444e87db1136219c95081bf03e6537c227532b82ba580c2ec9323077a0ee44c989a30a020cc429195c32596267c036813d17fb56244a64301844646f444d8867104e227c43f88552b96039c347876b265645c4180961917fa4ed49f28c0107a24ba4ad284ef03e61d4c239954d2b1201b4abe92e4aa9b1d9c3b58b550d860bac17d8bf906ca0d0a9dac223237a572c8b896191136209c34787610cee1dac2479611238e55ec37c8617052e148c8399581276a2ffc1e6864905460acc0538bf9088a4ac45aa954d0b0e300c604870703220d9c1a256118446586407387670ec219dc3b5958916aa55ec37c86170a4641cc5ff8649256204f45fc82fb0d86122c601818f25420d8c1b59610ac331dacb0743019136219c413889f10fe30545fd825b2c2a5604195832718320a8c0ac82eb06024ba4ad28c0b03e61d4c1a3532b804a262412d932b05e60c9ab0bc3bd0772268c9f68988ac1f096cb07561584b629f2b09c04902ad1fee3fd82f0ac231d0c604560f85ee0c9a4c7cc1905c62a02482c90505c6263c4c985d8ac1b120cb05c5050a0205a41f35609877a0ee42805607848a0ef436085d8ab1b1d84342958ca7434e8412d91f0ac0b0e0c1d34929925224b42ec5603932a)) (q (ReplayFast.packedGroup 6 0x43bc87f84ab21995c0e37185230de947d6a6f91f529b54f0610f93c0ae0321ec27756ff80f23c8aa05c77b28155bf63c0874089ff13fc03383e8adf71b8c28356f98c761092b7bc3e329c65bd63078770ac1b454cb068ec0ac47588c87156f3a6820b6434794e2ade350dc01592b500ba0b62836c26d050241b2b77c24105b55bb61dd83b708895bae23a83d122d15ba633a8444adcf17542eb942f00555b9653f8c172dc70b8c61651a1a3424572b70c5c900c55b7e2de85c70ce957c633d95f0adbb017c04256db871e5b663398748adaf18e433a56d58b061d22b69c38b0e91189e312861f2391188631086272391193e2f784ad023651320a3c0fb0c9e01ea0a0c14700060502b68c6070c595b3e14195c0a41f18c490756cd86ce2d0ab65c37f249d2c0e19a832f16055b265bb8c6306d2320ab63cb4517b20da45e0558d86ce2e6a1bcc3792b195b163bd8777193d5b0e6658cd10aaa2e5ab60cbed2d232fd42aa8b4eac631564b48505b8bde416aaa0c6492a81585610f963089071b9c24156058f0e5812affc6e92bfd583e374960ea01b1b94b0a4a7d8e264032377c6ef14f911262c88448aba7017cae956bfaaf65af634e967a9023088c40856bb8026006c04355f3abe62bc2b5cc6030be618b2b5bc10b05955ad65138a2f08ea2872b59c0a306a604bc0d2564fac9e45c2b58c015003a021ab57c05f27bd5ab647792af0972127c7e3511ba23632f2180c04506015aae10385429083224442056a99dda12ac77b5681895e3caa8d0d1a1095a3f5a7b8cf712d023de27b8c4ab09863dc2b53c77d25cd5a96154962ea237446c59596a38a1a2cc288dc51b22353136626833316315a8662783331635201e31a880710255a7e0aa804eaaff14445f34e598ef655fc2d14e4d8b721b2213dce59200e09ec7264e59ad3e09ec1378e58ad3f39f4138906e84f70a1c13d8fe8ad3b0574967c21d027a4b3aa03c223280d548e21d8744a247548c891569b80f2060ab4ccba12b6a2eaa708ce1107de385ab4bc3fd07e245f2251c4a3096a467ab4ac4bb096612847e05687acaa307aaf3d01d1dd25a1c04a802f2bce2012b49cb5d06ca303275cc4bd094a3ae2b48c54b16995a3e143827120e15a3625e94788c9f193c123568b8bd64172b43cfed10264072aeecf891f3212ac7c74fe7862259641844e398bc646c213ecfe72bba392c71c827d1c755776aee828904de395aaeed6871cf53f9eaee829304f60a1c7f3505b8bce178482d56898bc617a42f7915aad0f09cc72856858996530aab5c66f2ad55a0eb4184c3095a43dab41d0d5095e432a716d6831c4e38b42558e36ad075a0c26184ad1d715a0e74f84af1d295a06256904aacff1ac4367567da03e3dac2579028acf7180cb3cc5f10c59563eac78baaaccb5994b398070acef3e840ba90ccaceb127c25b8eb89ebf09147af5673819e58eab38c6b10d9159be77483f11dd5589e3609626acdb024ca2d566b807a389ab34c5ef211555062f387a6a86b0d944f14c7998f250d29b2c21d26c950d6aa09434acab59545b256679f8212ac7d156658ce601c2b31c2cf0531311e6238331162159860c7854f2a51597e110817cacbb317c1988b38acb71354b2cc12702ad595e1f88f3aacab0d946085653a9861b0a131c68b04c55946182804e81770aac05d82c498f35504110821b15a10de61bc836706d62dca1bccc7906ca2e621afc2a9032e0de41af48ed8e0a0634476564f87160aa417d8e24ac9b1c0c0c785550a5d592e417882a91db23b4399564985520dcc1615647a69247fc99d531ba6360c42b22ce7f01f63c5ab21ca59155159061f88f2cac7f15bc3a0563d8a1227cab1dc38b059558e602b8256ac6f4e5444d5629871e1d9c3b085872c5158d60a981e4ac67054c40452fb8aba4bea52cca5914b60da454c530b8ad64c2a52cc36706d629629a2c673268958c6110821714b558be1b9835e98d31c0c6344b7d8a9a2df2928c2290b490e1e1c39250ac5b19bc2ec562b86c658a633987469ebf3d7c01552518ce649420f5c1eb0b45589e0998496ac4b15a43a056239cfe0fc486a562180c61422b0fc37f074d587609a830ca6370dcc98d561b8ece1dac1b9938d85e64e341ae53458ece1d841c59344aad70e2cab54f0180ae3c02b0cc043010558463bb9556ac1b0fc48ba56038ada126426f55fd8252136aafbc3ab04020caaad8c7670ed656c2af3c7b70161570e1e8916ea6cb06349b255c1807257d29c0c55b270156ae17b83089ebf1dbc0958f5eab3f0e24165559d833e579aacdc77d07454cde99b8404ab23091409791c6ab1b2dfc635836919390c6e0ae831aaafb43f434b90faaa9b01540299078890b12142825541845208741118ac8aa4b55049fc400b8c02002aa91d52307f20ffc7405523a2260fec7455123a246443c1fe8e86a9d308ac0658110a9c7182c1f154c78402566aa5dcc9f17020da46364b839706153c64c54359632085c5bf53b584860b12244c7670ed617543618489005521a61e8845110d2219c43f889b29c6569204dc09b0132084a031c06307cd4ec61798e21271b081c1945385877a0edc26d532b8042055a967c51b0ab2501a965c383249d4a863e693b0a36f153c0c788f6a137156c9c69404a0e708740c691bd23fe0cfa806c37505f646da612d59116c9) (q (ReplayFast.packedGroup 6 0x5f768cc914d0956469abedc5190a3a2502becc19927495f5e1818308afab08a41b393e88e9703cc3a557d38c924fa2be8c6e5065208044514dfb8b7a172430f8dfa8af314842bc46bd8d7a1242be7c37f2eb14be61b3870525f15f36af28310af972d6416e8a54af93117ca2257c79592591c58457c5802600440e581a4ad830b8c5ea5631ac625b02aa2d3a32a8a0b6239dc7710a725ef239ac73b0e6a1dc2be1c2f329395f062309444af7f5efca22846101115efe02f93a32a8a0b640738088af7b1ae424b57b388da5ecabddc21d0a9e4a8abdcc36728615ede2ad821d261d578e3c086f6a0db183c371947284f341b4af18278af6b479443884170b7211da31bc6370c721dc2bd9d56f2f6301c4bc44adb95b60b8416f8a42af5f19c433185d895832b0416e8c9e8db30aa436c57ad85be2a82bd5c2dd19355ea68b885d90c7a0b5abd3c38903c95e6ebcd8ae4af4b2e2c6458cbd248e3302ac6c75d0d8552eea5d8b75ab1a2dd41b58c7aab1b0d94ac657a3856e1a2497b523b8db6057c91d931caf430aacbcfc0c305895e7628d8cc6af37293c16e8b1a95b728ec56d82e315c95a260b29782890b1b8c242505bad12416c81385dd20490e161c2926aaf332ad45f182dd19155e5e17082e3179d5e5686584a121a95e4e7d484b31f453f2ebc98fcb096e3f62bc9c4b9098646a2bc8d5971e9212ac7ab5389a4c200ec9c4578fa456194abc1c6e30a09580e2e7978285e31acc1784279a0da3f7413c9004aa2b580c271506d850a41b258ac0bf265505c6baf8b14822b05c408a9514af1b541c05082d8af170a3c140904eaf13039c16c57878c7a0afca98534fa69e46f29f0d1bd113e21549f0578580e21aa2ac1d58300ee01d456b5783855a49a22bcc5790f0a16c2bc0c45328895dfe312962caefb09a403082d6aef70114a65577980ba0a5c043577788a60f9abbac533092d5dce12d82d8aee306341b481bc839315540e45379843a153c92493790a5d5dbe198936eaedb5db453a82e317b15db616f82e115515dae25e9564aed312aca3c53638b2e4d8ab27c749087a0b2aab5c0d72b3d50169b0830291f355acb2746d986e60b0236ac8270ab61c140c6933b06d250e4a1891fb280a1b5436c88f8aecf1924acf52c18d62046c960555b86e6556abb2c5ef2ac95c5e0229716aec70e5c0ae87e2aec310fc3a3575f95e25d761bf975b8f1a0e9abacc78f074d22be38988aeaeaf161cb8957558a3e1692aeed6832bb95d4eb1393ecaea30e249cf42ef823e0bbaba7c5e304915d3633d92f2ae93188c31485d8a127424c10956ef8bde178c868568b8bc25a2aacbc49f096e3d3aa89d749225d53f612196eea93b1b941945491a6e207726fdc67f0d5137de29386fa9bc30d8c1654dd38bd2528cae04dc5ab2e1fd26d9cc0706622be26b3c4532b2534661108225149933c66b38cf11a3210e46d94d798b2e16648f64d3d8fee5332678ccf11b66346669e947899e337146788d1904d6011c6e9846d010a09b402e8d789ba7346459a85f304d618b4304826d1af134666f08db31a32109c6e94d199bc236cc68c85e9086e37da68ccd191bc236cc01c91bb0fea1fc43db922b012a164c2cc80b101ea10dc23894911bed37b614b95129bc3346401c85ef23761fd442283c51a7b37ec25b84c3095637b469e94fd1bc13716a4e8dd3084e3712a4ecdfb0bda34641418095007252748dd4dc59b66165c2cc83f1166a47b46e2574b886e1aa2ba4d1750956459aba3c11b095e5d16358847c9f0b5d147c384ab1f095d1626184ad21691b7636e91baa757156c10e93aa91bf154446f574384020eaa444c6e30a011d363a7874d08ea13c4297887d911221f29cfc22b0196078a3fec21d0ff947b630383e28ae315a48f641a18ae232a20cec1a103391cc69cf8730ae8308c41d2573f8c0e51cab9ec1c702ad06760ce802aae77122c373960aa6734ce41d15347a68e0e8a993c1a3264d5ce638887150bb15cde3fb95c0ae6b00540138156a65700449955733809a13448e85731a8961724a3a572d897a37aab93c04526ad21de43b88d48c6b344cb938d0f19a61724b9644198b22163404b863508315cbe43287f724215cb6a3a8d14ae335c84b8c9724ae571fdca4246f58dc61bd2b94c01b02ad5c762c8858d2e395c9e6898cfb1a1e512c68a57258b1a162cb9255338b1a163c35884768abf16342c786b1094e157ca9984768abf16342c58727094e157a914d22901695c8e2c6858f09561ac4b9188caae4b1c9c2af5723a54a11dab90c5910b1a18c4208571fa4223482b8ec09508255c6e0d88560ae3347944475717825200aa177c6b705dd5b6e2c396daa96718c420b537b8bde52ca403d1bd26f613ca11ec23d100d20ee114883aae2b1b943b8431f8da61dac18f825105b151160349444ae270e343a455f98c4a187c2ec51338dc61bda7a9cf2d1e6e0fbc7a94e4b9c9644ccafc54458c260f9a725ce4b1c7e0fbc7204e69869e4efa733c5ed288939967348e6707da39929cec18d273a4ceab88c01901d609a48f746b98d7a1ae43b8570f8dce1dc435e8508a03f129c80f570d89564112031d2730c0e018c03491eeae17182413457098292053c95a570786d659826c9cd93042558b637086df0bb11986330962cae0b1e3492952bd8f124af436f86f6a1df) (ReplayFast.packedGroup 6 0x5741bf96cb1266256c4eb89e30b2203749a4889b0f42061c0c789e10a8e1d74b0f495b82ba0e5c10c85492fce06341b4895b141a1ddc4b488f701ee426a4b4c51b0a2a280c4748a0692b706340ae83970432164406e87a103fa1f644159771267602ac15182c092670dfc10c8a1113d628cc2c880dd031a5d8c45392d92eb228da3f1c40d2fce1f8c06e89348fc75f9c49081eb06de103410c85490fc6251449789310e0a0da40c6837f2d965f3c1d3894112861d7cb1b92d88fc75f9c490836f0fc6063449849218b2224d23f1c7e3114e2514b65934912811f8e1cb82190fc605640b085d50b8617442e583b9077a24ec284875f2c3d07ae20682192fce17542e185d10b96265c4db859101ba07ac9d0898924ce58049a488a712425d8c496492187760ef40c7818d134e4c9c4c541eb881a26dc2a481eb081a25b4bf3899701ba164410c85d50b8617442e580fb05c226cc23496010eee4d2444f88a70fa20204494892105024da44cf856d134e063cbb189892baa2632490c3b91c820f449f3961683d725b4bf3899701ba26dc10c85d50b8617442e582e1136611a4b00877703d601cc496490f927e4c9c4984901ac0a00323c7c3b9077a05740af89cb27da288a206d75d120d0dc6006840d121e1e3c234891b0d0a007c01285d10b965584bac8203045a0d8c96f91ef120209a4a1989330c920af4bdb82b906e224823c7c78f0d0a17542e886e511460e9c0ff8201040608149d2949d25be1dc41c183490e3524ce1dd83bd0e0214fc48c87032c0a2482487d7e72bdd10360069705081923a629185a8881b00340128017081a5d7406c46699462153c517440d881a5bb4334894d129219ac17089648cd319a4b768649081a23a44c2896d06de19ac4b8898106d21c14aae96cb12f923a6b76840d003e005c47486a3010a4ff2474c6692dda170c2e8867506de0dfc92782e1146e279c9a68a308cd30e0cb7686692fce493c238444387760ef4a70440d876e0eec222840d004a1744221878f2abe0ae4ab084e984064b7a221c5c30ba2110a206c40d09d20dfc1db83bb088a493c1b7866b146225944f38a37100b4d2c9a444e98ce65bb2206d3a12fce0edc1dd840d09d20dbc22284e90ce628444b489eb13a2164406e8219031a0e541bf924f128a28ccbb1877b24ba229c515940b0e67142c2d444e98d22170c2e896ed0887581433a440d8d22170c2e883b707761c74bae96e885cf0b9c2ae855b14310b9e4ad855712c50036bf383b707760ef44f682e70ece1a144fd8993088614fc4fa84e912aa003422286490ce627fc3ba87030aaa5fdc4748732801b10fc1738767088613a44aa890f0d0a5fcc4c986770ec200344fc934513fe02ac10c9314801b0ef41dd853f13ea063c10c89fb13265f9c4f680dd0ef6153c2d19557113a1f6c49980ab03d6015400695272c5627fa006c9fb0ef6153c10c97e713da03740f5818f0b4622743ed81b90062226c4339309081a264c47d83ad0e064de4bb889d302360aa400687f5100a50b44098ff092670edc1dd928d088913a61de83bb05ce1d9c221853f13ea1a144fd890f13265f9c4f686770ed603741db80d706be58a422289d313fe19241ca870703221dd449989f9044e13a2499c3b708860b9c34283bb1326035c22286492c5227fc3b094132806149c4f744e98b220ee41de94150a9a58449f4889b06c6221c45691c30a5e13a4b1e48b985520b1a221c90f05ce1a143b5980113f6264cbf389ed075a5fbc2bf857d0aee25544ff89ef117202ac221823d2ff522e62b389f50afa27fc2bf8955031e15dc4f797ef2fee22e497089f30b4e582245cc88d0fc25fe22d4c6e32c110b9e2d48691121e5f9c4f683b7077611a44fc822712665fac22280ab1326035c4aa82e713fe5fa42ad889d0fb65ff2173c5ff07760ef438e82e70a9e5ffa173c22701ba167c45087bf020201dcc0182e70ca6202c45c5803876e0ee48bc83f122ad5fae3358992afd34d24a0a97ea926710ec499843d2b3e264a499c5a91326255423489f9087a58ec4ff93112c8e5fea2ffc51f126516a61db83bd132660042d486490ce610ec21f89ff0bfe500e487801f076e005c1de940312aa15ac041893313ea01d42a8925aa80727ec3ba97e713da0eec1de97f70aba23a439993bd2fd123a633d890f003e0edc00b88eb11d221b446494f70d360fbc1fb80831d3116a6c00859313f6264cbf389ed0cf616442ea85d1076e0eecc0184450ace15fc2be85a913ea25544ff818f0e065fdc3ba9649058a274c38d82a3072a1dc41a286d32805600e4c9843d30065b4c4ff5803921e264c06b9801087a02acbf79315afce27b4bfd895513f6243c1d683b7077a08f42ffc9ef0a4e136a11ec369031a1c141ca87750cf603742c8855d2ee24c5439887d90c9a209c43388ad0d8a4cec98494f70bfe08f2c00d7e708e15ffea7089f4affb5dc4bfdd64913a55fe697d8932a51b089c4fd899307760ef43248673087610fc4ff855b2fee4a349f497e98e025fa2bfbc99306c60da44e982a9058115ae2b597d8afeb1b8c2929608afe727ec170890eafe30da4a1857ef843e24cabf6c5732fb15f9e34797e6afd727d4bec8954afd314fc4fa57e787720eec079845aafcb007c00b8082afc70edc1de90cf21e212ac88257e187e245a2befc62b0ded))))) (q (q (q (ReplayFast.packedGroup 6 0x27febf38a1093f71eec08049f9926a057c503490f87760ef448749f586d24aa24f9c3b9077a26fc9f68a0693db3a64a3c8e4893d70ee41de897727da25ba4f3c0d72f4d1cce17385a98e6616a24afc78b0b6116a62d4850b13ce27ac511941b0b52142c9c289eb12be17442e585c30baa24ec2d48029076e005c1de8a1502ae04f48da8fa3093a3e7a4f5c5a90a164e144f949e78baa170c2e885cb0a26279a4b1d43512c526debca84b7093e43da2d4c5a90a2616a439989ea81d303a422d45a98b5215dc39989b7144516a64fc89f50a1617542e185d10b9616a44f68a1493f35f6c50c49e18e0a1c0c4f049f58aee27ce28b850f127127be33d8e5893db147449d49eb8baa170c2e885cb13cf147c49d49b78a2e25024d3c21b031e06ea4c5d2c52ac923eebc88f2c90b70a0413a8fe28fc717bc42d447d8dca0c9a206c7e320410f6601b92d285cf0b9c2069223081a40041ec803b081a0ce400f80170776020c04380f504d623ec6e290e6881b0f641738339003e005c1dc8083010e03d4135840d131640bc2f7804111f61fd43db884508fa537c79b447d877a0ee48b38029078a126c256847d1f59262e4c589a70819262e19c801f002e020c0858087136e0a5c13583d91dde3bec2f780411315274e30086dc934f0ce400b801f010e09ac04180f507b20b9c1de803b012a02c43dc87b7108e1fd447d9043134e55942559052936f0ce400b801f010e09ac04180f507b20edc1dc83bb0fc617bc02091bb0fea1edc4e983ef136e462a4e9c3d907721f8c02080f506720edc1dd9161136f042ca6f8f528fd311b431647e3a05e0fbc827440d87b20eec81d85ef00820a048dd87f5108a0f143f1918e87b300a41db8017077644e481083d9093610343f48f2d007202544db92210fea1edc91449b7876e17b48a947e987b21034173849b005211f60eb9612881b10341ec440f8472103a1ecc3b720420f648a9440f807202549a943d9877a0edc8a186b10bda433436688d70fee0a0412443d78d6217b411c803d114a046c3f687f710e211ec23e83d707b21fa4207879285cf005c00f833905ce020a4d4c5ef28d10b9e4db8339076e0eec1de80f505ce408481d90432512042c777803b012a02c43d787b923ca211c4d4956485cf26dc1db83bb077a274c89c91430a5a279c26d83bb077a285c22193a52fb214fc50f81ff0eba16c417349e7877a0edc8a184a722a5274e19c8017003e021c13580f500520ef42f7804123761fd442283c50936129425f8fbf02ae069c0858e531e9126de19c83b7077641348a69189008226dc07a810b1ea2025405887b70fea53324dbd7e5067126a62d994a7209a269e2f3843b20a1264e171800c931b00e43188dd305c6537a19cc3b9076e3af44c68339076e18ac81090cd1266443c006898d04d60edc19c8e970066091c3fa87ad0fda1ea440083b9225e01541de9143077644e44c9807b028e0b8c79689b310260aec847499382ea0cc47d082ef060a42a24c6c3b706723a5c4c68283204126361db83b9067244bc2e185cb1d7a18b422f85a9120125363bb909a92670e6c006490192ee0f444b94339876e0ee495d85ef126624041de83391d6a39dc14091bb0fda1fcc3d488c3104a0bbc73283bd1d6a0cdc1cd8e87060a1034a498ec086730edc1dc92bb0bde24cc48083bd07e20a0c86d91bb0fe6230c4128339066e05d41cd8fad222e0c14a899175287a42b2480c3b9076e0ef44a692bb126617bc48083f10506459c85691bb0d6e1fcc46195130d9a45d2480c3b707724aec2f78933129a0c4c00f85cb077a3ad473286b7120209a413591bb0fe6230ca578ec092030ee475289011caa262e8dd87ed12ab474c0c5494d876e0ee495d80410bde0ef44a683f11d6a39dc14091bb0fea2114a5b8ec0929b0ee41db83bd1d4a459c95d828321b600341cd8331222e193c1828fac926700d40208e46920356a413689a891f717bc8dd47e3876e0eec1de91390956460235ac7650eba1be230cc6012c7110361db83bd255e454c1b7cfcd095a466a0f5c50b2d590036206800d06de4fd44ff86b513a61c144aa861903d611ac06789f92c8e5edc397c2a325b51ad600693f5132600341b7840d27ea18644ff8955077a0eec99389f505520dcc23580cf13f20b1c10e97d28c3300341b7840d27ea27fc4aa836306d2274c4c985ff8552033c160440d801a49342068673132515a62b48442881b10344c945318a525374284440dace60032205d66526310dbe006840b06de102c33981ea881700349fa81eb01ce4d0c4e997e713da164447d80f5075a27fc382840d13f619ec3ba97ed13ea06443f1864908d627e42a685ff0b3a226c44e88a1110e50e446988c90a6214bc397869b08161ad42ef86190c36561c45447e3801a07ac065959e881b11b40064371acca4bda1b7c3b7077603342c3844483d700349fa8992801b00340f597050f1a587c4a641eb801a0dc42068549120207ac3f1893306dd256e371850886df0dbcbf383b9077a5b2c4ad8a1113d6274451980dd072a06349f697cf145628dc3bd925c92b7256cb65837f1316272c9d097cf12fa0b84518498b86d21c1410c97b72692591c324889d05461f6c163896981565dc24adc36f13764e84be7897105c2279a499c7e303d60dbc20682190a925f9c1dd83bd072e) (ReplayFast.packedGroup 6 0x24be4a1873307720ef49f680250b5200a41db80170a4e287423380752d6a39bc2b584ad094a055c09f492187a239c21cfc01f002e0e7c4b9490f9ce20fbc73d4905804a0ee4437c3f107fa437a278d7431df511be14b862c88cf00941db83b9077a436486583f11ce90e7e236808281d3169c2224025801a03a41cf802505ba2492074c0e908cd0e7e0748025073e119c4c9894288cf009447f439f8f1218ac964866b09e103a60748025073e11bc49282df12850e7e07497e707420e7c01285a90baa170c2e885cb07720ef4492893512820a3c146832f266e24bc1e8846681d303a4278c025125903a6235802501d25f9c49a846d1286039c036839f126616a42ea85c30ba2172c1dc83bb077a25048de889f1136215441384f10c2e0a5c972978905a624ecb3295b105460aa44a2893f13c24f3449844f1873e16a401283a108da250cbf38935128246f444e88d30fb6227c43f889b0cf6248417389330baa170c2e883ad0b96484c49793231276148c37189392bc625142ab80cf09e21b5450c9767124513c6498890f2fa65922233d3ed127503a62d482e707420e7c49980250baa00a407394e912460a6412d85ff12620c0c0c6830901d20c341c58527026a25144a0855b254500964bc846b004903a6014801729d25762012c5a910de1754014802501d20c0c4828223237a22743ed800d066226ec4c48309061a0d8c1c58389026a27444a8818d0ab654a2074c0250d2216a44bc886f0b86172c18986e527ea0034110833508ce25f431689eb12e2578c37b91bd130a1d8444d83670e0a03a4413886724f24ccc974446789e2270a012c97912ea1b949fa800d004a0cd4518898b12f900961dc83bd12ea4fb418984f112f221bc2d480250ba2003419a877f138626044f5897108ce057c480927924a2227c44d80e725de1a1443f882710ce0ae4ad294e90ea61d5c4a4845106ca4cca4c5c7892fbd25d64bc800d066225d2482c9cb06620032278c979001a0cc443785d50052007c00b80871c82272427892130606273c3c492ef25920af418444f192f211ac4e48e41002e007c0438979001a0cc443784f113c60034909886f066216a43be82210baa00a418189bb06120d8c1c5838913a2254434b938089e31df400b801f010e08841c989e30b1601b407a85a907760ef42d2889f11361f4442a887f080e24144c594cd00821fd43db89ff0b52175401483b9077a1acc35786ad0d6242cc45683030cee19ec4f993ed01d227e4278498ba08e1ac482e4905877a2414823905d2d16042c255898b1de5241603680f50776533402087f50f6e24144ffd1950216537c7b049058b520b9c1db83b9077a399c24d91470a525374482817c93c7484c4e549dd8d62275e0208e66939316a47208017003e021c4bc800d04420cc4036886f0baa00a41dc83bd0c2e18ac14b8ea30efa27244eb830906220c0c09a93ed1df605640be87d30fa2215c44f8ff093af00342d4822107160e244ff89dd13c64d3c1e889d693ff0d8c006877d0442175401489ff0606272c4e88951061a156c0c68135254527fe1b1800d044216a41dc83bd27da11f41758f49146628ac9a783d113fd3d263be8f4910561eac4178ff1844216a4baa8a232fce4b945064f49aae20a8cac04ea3801a0ee41de89cf27da289c751846b14613a8e03685a90efe5f9cae28a0e9c830034198886f004a174415c8017003e021c9c78988939311ac4bc427d8c5a09f24e2c075120525e64bc85a9003e005c041833910de17542e883b92fce00341cc83930662088419a927912de25c44f589030b2203741e8815f00ea339417189810f121a14b8a896d12660e8474183890716252438d8985031a07f492e882b12fa4be42d393a492f30034198800d12f2007c00b80831387096c14c482390461fba4dfc7670e8925ce31582a090df0034198897310de0cd44b7897992f2273c3c4862b259219ac4c4497985c6242a437c3bd07764c9c006833112e627242c68e4104420e4c014801f08c226fc073846d139e25e44e585932fea08cc0b689c50426057c974818710dd25e64b989c292eb11b44e749739e921b941dc83bd27da3904006833507764c9c2d480f512e6111cbe182f327620564103847d04b625e44bb8081130a0ce47f8897d0a4e25d4480807508ea3a8a7f8c779077a0eec9938979072616a48db894912da0dd49634973801a0cd4bf389729c83003419a83312fce3fc406e89bf12e725cc12d8e409fe33d24006833112163fc423589ca9fe33d2400683311386242a2ffc3730bfd270e006833108da273c3be82212eaa22743ed902f1fe20ef41dd9327001a0cc44e489c32076254409e89332cc140ee1ba822b019a49ba817c3bd07764c9c4e483b71f5a27447f884e1026a054cb8389509fe310ecb2489889f5b1c3c1bb858311153d26006833505e611f412d890308da0bcc23e825b0dca5f0c1038f490dee1d74b52896c9e93170c2e5862c9df71b941954ea58eee168272ac36d2eb50df6387878506fa16043a24e4185e611f2517c83d2401275ebf389d693bb0ee41de89dd27da26ea50fc7650e892866bdc9287256521f650c887d11bd286623a93d093e719ecbf389f2942f3cbc7a584ab1eb92856b3297889423088cad340e987720eec07444438ade110a503c22b019602da501c0e72ee5)) (q (ReplayFast.packedGroup 6 0x27042a996ea870f255c979894e847b2654979898683ef50dc12093a30486485c16980db04061dac34585d50b8a00543b084ed0ece08248e8801d041a16c42eb80270a8a125c391850b048a0d8433b8a05142625745108553047a07dc2228673134108f64ae82190482090c90b8a2511fa09141698209286e1d9c1b089db27462814ae58023002a02ac06c823d14520b8c1c389f089db50dc12093a304860b4c06d82030ed61a2c2ea86770b4e19a20fbc73303ee253c4a9896112b21d5c4b341f789da277c4dc89d913ca27a41cb86db0eea07da276c5c50ba61e3c324867509da27345168a350eae286a276c2e309da5b2c4fe44ed831a0e5410c85910e0a1dd4bf888eb11c621b40fe88ad09da53da3c7d3b5134a26d44c3899b0eaf1b6c43e47338e664ed44d04733944a17142e9867505c65b2c4f847238ed6263a334c43d0bae009c2e6843b0ace4ed424b960b130e266c4ca89a10a1e4bca2eac7610a4e503a2e8cfbd09563eda2e5c38b0611170e06b937c8b530914184456b8aee149c26e4569848a090c1bb8e24893b085ca0c855b105605cc3d581791d490d763b2875f06da249c1ae4467801a23e2221c3d110ce21ec22887572b49102e1c4831087af13448d143bd8c120a5c94243bb89ee4d021dcc5232df50dbea44810b240a016c02c91b283d74abc47781eb06dd0ede0238084875b003438987172bf10b9e25b84a12289020625984b1093a452a014c5530aba15646664025af325e5cbd68a6a803f2b6cbcd4017802e3a041fb9112802f0fc41f78e8a801b005c23580291282005c01485a905ce00942ea85c30ba20edc2e583b9077a007cb0097e7141a033c00680810a52288c24d83d121c63c247fd90c721b21ac401d8e6681030ee41de895a801b005c2e585d10052170c2ea801f2c02033c00680810f1e1df401285a9040e531c03692e706c65adc160843b0552509c4b1401f88d6005e00680290102009400f801707720b8c48d97e72fea244c48b808307a239c401283b70772119cb1186b1075a431c7fd80350fae399a1d6c6b10b520b9c01283b707e23fe42d38033219e129c7334029875a00a4040877b004a16a42ea85c30ba2172cbf3800d01ce265c92882df00e2227c4b6978910fe096c4c49323134623a44cf8929239e057403692d117f900a601483ad8b36020434898008053020401482df001900a600685a9004a56d41b183ad005202043bd85a9004a01b4391936a8053039c01285a92b6a0d8ca7480291292491c1b28985081625c2014c5d500520a642ff825b2fad0eb607383ad29d2248c1b285ff12610eb6067836305825adc154867312620d9c4a2427d8ef62842043c3f7218d020613e8081010e0ce63c492c8810f0eb4335808181026004040827d067224140128733003e005c2d38527010639e450e84a508cd020604089cf004a021c13e8339120a1ccc150800d128605747b685692fea28c21d6c9b3004a09f419c8905010217542e185d10b960034234892d13124bb4b00439f8876433a19cc02507720edc04390c704fa43442fd826b1ff25bbc9ae427d804a0edc13e90d506720e7c7c483b7004a0ef486583bb21920ee486383ad07ae3fe21cfc0870c561ccc19c8a1d0a4e28c413e8025076e13540a990cf12ca19a42ad8443146d0ce61db8087004a0ef413e90cb21aa18ac24d95dd2d06129c01480171286055c1cf8a312fea15acb5a427d804a00a41db8017077a09f419c849b2bba46fca4797e28faf00941db83b92c4612ac233439f8102273c01285a92b590ce6043862b0102273c39980250b520ee41dd83bd143a23a42938a271462250c36d816104460ce486b90e321b24c7435885eb110a21ec36687d71136233c0bf859f10e252fa19cc081010e18ac4e788e9144e058439989430a4e28c401283f1123d09f6043862b0102273c39980250b520bac13e8a1d11d2149c5138a3112861b6c18e8223103e220c3ea931d07e2249213ec0870c561ccc37880250b520edc1dc83bd09365a0c8df827d2fea1424518894302b2501a13ec3bd0776020401485d506064c9c17589cf004a16a451396b50db6058449e4087803e005c0438081073e24044818339003e172c13485c304f90ce600f85cb04d224cc485800d002e007c04285a906720e5c01297e71226485c8f789070b220aa406d8209121a23fc0ae822103063db43e6891b0f42169c0c889189267007c2e582692559249601285a926dd240e48082dd001924061cf801f0102172c134898112de4ab448180250b5224940ae821f126625f4bfa846312ee240491d4933804a247e7b6800c8e9f4feca04439f873e11b44a1807913010e7e1cf874f12490e7e03c89c481030e7c04089811286009400f85c3076e172c00b83b9010e18b403c890f1cdd02061cf800d07720ef49f6846d2fce02023a7c07711fd020604080250772247c492890312021d3a48fc02507720b7448b88ff123e244a497c3f119bd248615d8e68923f01e44904919a74a24623a7c0751ce10e7e1cf8943001a0ee41de93ed123e1ccc4e18569944e057c11080250b520ee41dd83bd00da060c3e6887b125e28c42938465141e0f44ad290d90e9e5ad497393270ad615a45ba492f804a3db248fc39f003e005c48f8083073e250c1dc83bd27da289c0af800d004a24bc518877f2661) (q (ReplayFast.packedGroup 6 0x33e20a1c5eb2969025e107876d03c215242708b370652283c1d8849b0b2a16646c48d2f1b76360c11f81190d66284c12b8ce300aa05d440c8143067a1f143e4879311aa02343fc8db72df2369c04a80971a1a5e1c6c042578232362450783bd1ae6180402b83152a4220548ec827504ad284e697803d1aa9283e6bc8d591af2368c0f0849b0bde51a46bc8d8b03c2152410785970eda1654135826f050e35d467283bd00ba0ca493b94e6941b18ac504c46d011128163b1876d0df128065008ced07e236ba500c3f507da338a4ffccf90e4e33d24fec6090c5927ee21c81de93f353c421249f39af20fc46ac49f1ab82481ca5349eb8e5a47aca6089de93d315345a649e58072399a4f1d4b300125d124f0c5ed29f5277e6d394d91b01276635886b313b2357a319c6310c663574a6c8d4c93b71acc4d349d9966e353a4e6c7f70fc517862f0803f0789218e007972883c31d8c3b4854903c2218c3a041e183c227644e694ee93b3164c2ca802913b2152c2a88b9893b316542c98029172a155c5c8486393b227844ed94b913be130443149df9a8a12fc4ef49e1894e12944efc4371b75276e6f484bd086e36aa4ecc1e1139a53bc3398b5d03c22734a7786730b2a27642a78c2893b307844e694ef0b2619cc61549cd83c2164c2ca89cd24b22e224e6c5930b2a156c2aa8cb690c7218c4e649d58b2e1654089811b092637a2431cd45094e12f469b88631a5d27362598d3883c307842c989cd13aa27642a88389071a30fa4ecc9d503c2164c2ca8389186d27564e681e10b2a0e241c689ce939b07842ca89cd071230a24e6c1e1139a27541c48c2e93ab0e340f049cd83c2164c2a68389185507862a48205041616540f180d7139a07844e789d1985e153461449cf8aae152c61d41e18416152410281e301ae07842c985970b2a30c461b8475185507864e68549040a082c0f094b903c6035c2c98d9d139e10b421f8dd90e5a30fa4e7c5930b2a30da4e6c549040a082c0f187690ec65d824e5c6b10d6636ac59b8d82930b160c94b47fb843e261235bc57f283513ce36d831d138a13cc35b87fb031527263bb9330938f3acc56383671591271636d93d086bb0d9ca2b423d86ba4e34194875d0479270632d86670bb126f633996d29377197c336895893730a6c04449b582ea4b024d9c11b095a11ea4d3c5eb097a1c9ca7a88ca934b1c34ae749a38dc61be24d0c3ed1e75265e2b98199132d21ae2f8867480cf019caa141a383461c641b9886a933f08ac0668585133725740ef49978456497a4cac0f10055264e062957491670ddc33094d68adf12049e1856f11650cb60c7836b25360cb44468179253d0cb60c7929b065a06224c7c05f076d262607d80331b8a5b3a4c3c5cd0c12181c035802a86af25941ab81a4930b03740af8075088627ea4c0c5650a4216c410093c292fb190c2ec446f8c1211ba305c60b2de9003600697a892f30034bd74661801a19824bbc00d1bf525d600693a692e30034bbf496f801a580a4b6c00d2e2d259e006974892cb0034b9c419d801a06724b1c00d2921258600696f0902f003440b495d801a4dc2310c00d0c41189e006862692b7003495e4959801a58b24abc00d2e11254e006932892a30034afc494f801a3d7a131c00d04c52536006959c9293003490f4945801a54924a1c00d2b21038600680e092830034aa4493f801a4e5a49ec00d283924ee006942a927300349fc4935801a4cb23d1c00d0f4524ce0069170926300349ba492d801a4e0a494c00d264923c600688f08cff003433f4927801a47ca492c00d24d1237600688dc924700349194921801a472248fc00d2395247600691cc923700348e3402b801a00aa2ecc00d0bb1194e393865292330b3c1628070922f239c39387b50f72230c46086cf8d9e24562dc88e4922752a4a649510922300f4486c6b31ccd1e763ce952092173e541398f6892131de450c478f843a1e3a483c21d12991d3628d874c85cf12cc173437b86f649c2482c2232ea9240e2e4973a92031c34b1f48ff80824dea0dfc6df037d1216291848491fb1dfc92848998072226247cc5eb2ed523be2f7968a91db08a468c48e98efe5b12471c09d124121f60068023256920861b488ec8faf0874951478f8eee4e02244c5d709111d3610b88208e671554ac24723807259b2383c21725f506fe2e481be8cd319ec91e45d58ce659ca251c4bb0945174e36f941e89db054c0ef43a98b0e1d221c3c553134d08f610083a883ef08b49b640238482090cac08022804f0914120847c8047009c01184710482090c90b402781e61a3ca7e40238482090ca1b93a305a61dac345802303ee15fc00e87672616083406d87610cee175c01394130a16149c24b8723047a035c1c491c0847b08f44d041f7a86e10ac21693b500e1008ea1b824304820b4c10182090ece1d849d185d7004e008c2e985d503ee10942b385430b62149493d41f7ab9650dc12093a30486485c16980db04061dac34585d5041a08243b387610bae009c00e84ed0b62151428584970e4607dc488891d12125d3448a41f7a86e1d84121824105a6080c276801d27461d9c104861d0b62142c2a280db0ed61a2c2ea824506c219dc0fb858f070e086433489bd1402275450483970db605840c685530e0e1d3491846698bae009c24b92f3138e) (ReplayFast.packedGroup 6 0x5ae416c47c7823606bc01b87c7000113b62768390943314f45074a138a2e3322507c64108491a0e3418088940b25942a24a018c620ecc2f286b1244e48d24ffc5e50e4e194c4f1d4c90da1217e1d685928d074f7c00e804700ba006c23696b912e916ee04a83b0833f179431883b30a5a1ac445585bb10be21d44f1419b833e066c01540858be61a0c023842708c2116c07880848d071a0c4d849fb8b0650ea4f9c02f293527ae07680e308e1277e111807927c11f0e1cb815d0f8508f6179836d047927769de930525352766159819f267e0b5a4ebc5f12da1275614182851d95272e0328061042526ce35889b292fb070c109492f925e25f47e384bd1f3d25f625284a71f5124beb338fd2925b028c10949238dca1bda489c70506d24eaa47ac10d0f2923762f888dd2dad235ebe887e90f3a25f204bc5e90491019e04b80668c17025c305436f812e0dba31bc0970c6d1cee04b873a91a3025cbde4735812e1cd243bc0972125206604b9404902b025cb87409b812e026a35cc0970d711fe604b96f68fd7025c97147e9812e5c523d1c0972a75181604b86048f3b025c9b04799812e4f2a3cbc09727a51e5604b87a2825b025c0964771812e24b23b6c09724951da604b91b28deb025c3ca460d812e1832350c09711e9195e04b89228c67025c3504599812e1e622cbc0970cad165604b91e88b27025c3b84213812e084a286c21b06ca4d1c95543c39632143458b42ef85de0f0c5f0851517bd0f0e28d957e85df2b7c570850d15c508fe4ac86f88007002400180b0841f1e2c29286f484171c9c726865483c30d2416b4145822e06a40a24097812e2cd208cc3db1085025e0f08119140a1da4177820b28f2025c67884291ab9082e319820f04160784a3c8d0084170784add820a841f18cc0f08d1f1a86380c10593872401082e0f09479012a00ec04b8cf10b26166405880f508e210ec3488e431ad9046650281190ed218cc2cc8597288607841e1820b1b96130c698420b893607841df83af0232083c2cb876d0b2a16641058d99252a348c6a289d5166e4a0c2498d850652173c010823f077a10946bf8ddd0c02015c13a8315012a1e5a105c49b03c20ebc08c820f0b2e1db42ca8599098612ac6958cfd1a6e082c59b9283092608fc19485cf022600841de84251a4e34d402b8315012a1e723b7c36b1075095e34889fc83c3095c0f04769812e543c67841e19aaa18cc6868dbb012e33c42c985990bda0784238842908761a446d38db725ae1d8e91f923483c318cc68680391b7617b40f080f528b24882269d45924210ec696b803928b108162e485c10c59078604a809313bd04663b1876d0df2025c67885930b2e046426985288233046467c81e1012e33c467182052a0633ac3b489dc840b046467181e119f217b4102809719e2164c2cb8cd50a521dbc2638ceb0d621b3446b87f705021f8a08cc1e1040a025c67887630eda00cc14383b10fd6126c26984c70dee35e408c85ed0fd2514a3f5d4eb07611fa64e586b107e236fa0f0c7e919b207846b147e999b2025c67887e909a653aa3f4cd5513e62cd23e2c4d50a511dbe2618cf887630ec459a4211831e5eea105c5970b2a34a20f0c09719e20fd421a81e0840b08441078763040a082c3b68cdf0ede364c1fa86fd1af2362a3b7c5930b2e14a404b8cf10ec61db450284d30dee36246bc83f11b151da667c8ceb0956338a319c097087a33c21d8c2571af228040f08dc085df025c21d8cf084af025c21a8cf083c32cd46bc8ce507f6368a0a1c0210571046667c8dbb07e2372a04bcb35012e10dc08c8a0503c2025c26b82ef02860ec467a4143828628140f0809709ae046417787690c66095c3e2876f084e34d23e2c1430d62078408c849b19d253644898cda8edf05d42138d8e8ed336643e28d448c670bbc08c8a0503c2025c26b89ff07621c9c6cc81751a890ec66a181751b2d0bbe50281e1012e1d8c3b485490e82081426b8593041616544fd8ace828728140f0809709ae04642648d790a921da43b185970b3236fc69b8d9119d605d417781430e822c9c1e88b3285df28140f0809709ae132469b8d91023233ac0ba8de9040a15242c9820b0b2a1c743938acf28ca379212bca0503c2025c3b187690a9219243a084d71af2165c2ca85990a5a32ac66283d11b9634c435894bf10ee1fe20a1c437012d04663b7821102320a5c16c4119940a078404b84d707921dbc108820f0eda0224b5d94cb06560464186831106060d2416d411983c2025c1e385c90fd1025e50280970286078408c8dbb099636ac358849b1aaa17b436688cf11ae23443d487f72456095c1828d9b113227aca8e8d0c84af3624107876d0652360c1de950505dd050e50281e1012e04646dd84cb1b561ac46c4849b19c6355401985ed050e514a08cc09702860114bbc81191ae227642f58a0f03c2126c6a586cd0c0208ec4ec85eb0762233c46a87eb108a18cc47c8d6d087e34020a1c119141e0fc466c411983c2126c2f794690502025c50281e11b32132c6c886b10936275c6a8409783c215242708097041e1db459b8329077a1dbc10882d8812f025c0f0854909c2283c08c83f119a904664978b37028604641f88cdc8287050c12b47c582ea33e212bc1e1093633746c281750895050e0f0849b04ae1acc0a1425787e2)))) (q (q (ReplayFast.packedGroup 6 0x5e3416a4cdb8c7a176266cd2dd08e13356010816c999b25b41ed4cc980460ae448e834d04251cf639b873d0b2529f635f871a8d131a244998a7d0571331673690bf07e24302655ce0b1e0e0fc47844c3b9cda42fc1fd90c2946f18dc33a9665146d2ff6acc8e9d07de3aaa5efc78912ab256437b4017802e25548864b759f0605d48424a95952a0cc45534b3794661d94af14b358e1e28ca56dd57b286507762d482090406255c0ee4ac7897a44b251bc8e50ce928d63ce83230c6e1762519c7810e8528c6134895d123e084a515c01b12c128a6291934092631d943ae86f6832b039c0628197032a1e5c49889cb123a103a4f1c09d13c64e624fdc05f288a55124f8c4ab1dd925362f8863d1299278e04e8769039a01943ca499f82da084a4aad11907fa3a0a4a6c675127b0b3c30488e592b2195a27ec4fd07c9233e02393568e6312fca34468180be5862319c7890e1e19944ac85930c661a044ad448f824e00aa1d9c18f0e061cc2005c4390d06123c9fa807d0c4610dc1d9800b026a50ec023830d062209144cf88cf07220d2417c82fb129a24f40158967084602a2467c5f313f61e04454c9210e81123e341862b091d1e964b28a0e8e4b546ca164721923a1422367c19d0a85139e4b2853e876710e41d9447785760c421d9c3b30c561a0a1d9c43705960dcc9da82c51bda002c09a804707660f6c1868efb05ee247c34182b112cd0ece1d98437276a0b140058135287610d43418107021e0c3426e8477042601f4095891b056211e417b896688f3148c20744778146250a224c7f5048d103e095816c8767002c09a80471bda0f5c21b82cb06e60f6c1d9847087b7518c18643d79df6016c04143b3826a15aca1d4319a8ce091a11dc37f2e81082e7fd826d20c9067e1369070824343c40d88f0c81fb025490540978bda559a005d43b2b261a0c13582970016025c21c8435086e109c07e8f8d1ed2048476840fd8936135c26890ff21c640248858f1721ee43b488284e72b8214b423c87ec812f002c341829704d650ecac98427012e126c21c8435086e03f47ee8ffb1ed2400c803823b0c0213440cf8ffe81fb082c76880fd1f2d082e2f6849b09ae134410590f521fa3c5488190e10d6214b4273803908ee51fc8dd420b847203f477c8f091e1a0c6478840fd8c6257043f687f123a648ac47290dd031641aa04bd0d71ffa419c21c85ed00ae18042248f0a801710dc105800b287603f426c84d70d060a5c135849b2b260ecc04b917f23520f5c8d7843909ce14b47b18a2b007202548dd97b50fd9025e26884d90c62025c8b6917b087227c479f409789a2136426b80970fda103c01c83da881f126c20784391eae3d3c273852d08f1103e21c8f5c87b717a431880970fe248ac32a87f50f6e1fb48f291d3012a52cc05a8555031641fa1d9c4370416002ca1d80fd09a2136426b8683052e09ac24d95930bda103c1d98039012a46ec3fa87b7016203d41ed86311ba61a44247c48f08e10f6e01c85ed23761fb48e983db031641f21edc5ed23760f6c3f943b38bda09243f68871076610e43678f551e9a14b439043b38fe248ac3f685ed076608e431886550e4e10e477e8f4b0c02542a207c40f087217b479e8a291e71103e2f6803923761fcc46186cd0da21ac48b4872722d5082e005840f287603f426884d90d0609ac213943b093610dc10584390bda3d0c7a28f410e4e025ca20967e841717b401c91bb1cce1fcc3f886b1118648ac8c1820b23091c8635884e708ed1b3e8ce8f5b0d622792207d593081e109c8b2440f80161a0c14b826b086e103c2f4842720f6015c30084391e8e112601c86dc881f109c8cb400b8016103c2139040881f50ec07e84d90016103c213903c881f564c005840f084e40aa207d43b01fa1344005840f084e40e2207d43b09361a0c005829704d610dc21386b11fc240fca888955119d002e21c800a863318040cf400ba87603f426884d90d060a5c24d95930632002c7788ee31dda3bac11d8601033e10dc77a400b81fa0c64a1d84d109b2135c341829704d6126cac98437081e002c81a902d0c621ac4a8891e7294d002e0059049035b18c40d6400b8d6211248288fe30c62179400544498d6214b42738a2b253a11da207c3b3206241147f290570d6208ec30086310bca22a48ec818a863350ec26884d90d060a5c1359593206e41648258feb0a5a10dc77b809520be103ca5940fd8d060a5c135943b2b2610e421a8437084e03f47b98f6f1eee0c647bc440f90ca1e940c543198c62126c0d6c72711ca17944f140fd893603f47dc8fbb1dae17a4ae087f30fe2230c9158fbd0e4e1b3a07ec49b01fa3b84090ca2d012a00e48dd87ed0fea1fc48e991e50f6e48ac05a8fd90c6252cc32a8555146503f61d985ed04921fb43fa87f30fe2474c8f288710f6e230c9158a3100720254b8e8a27016a03dc07e8a351fa23ecc7bf8d3f035a015c30c840f06320c543f281210a5a1ac4b3f847708261c943908448946b18c44728a339f5e062c7be4a319dba525c76f4a2d8bd217b47ec4a2b8a5a16cc2da94a723c211da23cd1e510e252cc00484788f6700e43d98a2694531c9ca3d8248944f00e4a6f4a258dc6582a511c6311ba50f7631883dc891f50ec02380832412006c2478960944359941c84a1da00209b48344a1ba3de) (ReplayFast.packedGroup 6 0x5ac4bc492f7129a1a84133902c8d434a14b6f87810d4140b69ec808929964a1481680451b1140beabd9788a05b4a1449197c30ec2541c97b46758b8219d280dd01b167d40aebc59238a0372eac5d7878f173d40465a88bf717e61e3c5e44ff797d22fdc5f9953715c93fc624c84da9fc724cc16c4fd5a78a24fa7e8d15d098245527e3c55b16793eeea6592749f73099c2ec4eb380264a2a6e2c49b1d65343640991df28e1333e2cd8cce90bf1e2442f48f5820a23d24dac4af13690036011800c92c716a44b141478506051a4efc4bb1a19276614b8dc492eb147c4ef4145806e0512233c56908cd25bea1b8974927716fc4b74925804624ea389c02312490d6e389835a9383087490d4085810a002a332c0eb13b1121601189c082cb059424246598cca19647dbc0230bb1051e019814690d3144c434493986d24e72345c68b127129fe60b8ba505ba29fa7d0d21d04ce581a6d1c4b11b4512d67d084b52f253e868a6915309823e826dbc0231b6d368e25b8da2833f067c8044eed89aa3bb26ecc3290d16247a192cdd904820c927d9c4a91aba452a1a4c2c506920b2a4a9c68b12a513362a384cd14093ec61fa90c69f5f433c86e83f11cf13e8e8ac917b07e23b1a7cfc33118ad3e6e837826d200d04be0978212976f2edc56f4f83a9be4d9c91a4f7f8f1225c437c4f7d866a0cbc5804f779efa3dda755ceab16392efe5df8ae69ee73a0c7b94f7dad8e0dac1b28bca9eef2d4cb668b4486b70bec1ad4b8f84362e3a7b9cbf515c62f845ea8991169d2e3e3bc933895a32b4428b8b8e9edf2b4428e8b889ec30d5418744e78d72139a6dbc67f1b6d3d7e03f891b123a04b42844f5da5322a84953892e9627247427b806a938f2c7458995b506ca271a715c28320a92b6e3158e2b12b62b6a7abd4450c0e1bbc1f14f4d85d650627a5c2f70cfd3d260878107042535566aa859292ef1e244bb4ef99df22bb23c7c3690f1d3d1e7288e3b04ee3f72728c26d05060a047284f459ff209b48314f41817203140154cc5a02251e48874a1d998a1ca4b11485b90b6287279fc50b275e3bf2350d3d90d421c3ca834f3d9cee0a0c8004efda7de3bf457b4f3b82ba3f5279cc335065e2ba279bd5f30a32147457b4f2786d2302a609c365182537963138de49dfb4fbc28b8c309df32bec1b38aea888705240a7802a8307057c0c184430f990a4e3d287e885133be41449015050e3a2a144c289052638f277cd0c51fee0a2c7364ef1a1a651e480344d38072134a0cdc95d03353bb602296bb02ad3bae5d08ad706622e724adc95b0dc2578a76fc551186d3b760ce85409daf4ffc5a44ecf840e02a448f4ecb92ba21da759c49503d53aae5ec833318a13a8e3bb9290926b1e8c49a4e8395c62f541988bba976f2f3c1988bb69c9b2fac573851517e939062ca8156933f1db44cf4e298ab2155c5a94e25807e3b3a375c6eb0c292e5601994248a97152c5ca419b83360e42708c0a5033a10924dac0311369380e93983e3001e148c8e84dfb8c86164a27ec06709fa084a6f6c93122661fe256acac3168a4d6c5a749c7938e2b526f4c4f7093137963c187429bbb1afc1844dd999ea0ca26e5c0a32b653716bdf93af077937069f88ae29b7f0b6416a859701d639a26cccd9905a936ee9d184708897130c22541e1861a07841c84db78c8e17626d7c0a3057136162f88d849b572f1c3828bf49a6f17ac2f7954120bd0d861b087131a6d369e26f81eb2ebd368e25a8fd29b3b384cb208f368c9f05d43274d9ba5ba1a3c6ccc8e30b2d365e1798390926b038c49a4ccf999e156c2a68b929b273ecc1f88e349b231c4c38b89669ab3164c2ccc5991ab1363e0a6802a9b171c4c1b04537a1a639f41f890e083a7010cae3920903a50d461a885372f892df62ad8b7c9367480495289b29b130c841864d858c6e19d240bc0b9102d360ea3184e099ab006466a4d81a43a4d026bfc6b924f535e63c689228e7f08ac0ef47398e721cfa6bac06104d128ae00c8a2a9abf357c70883fd2cad0d3603a8a7283970d349368391039611126b9c6e52bc535c63c087e89ac701348ea4a3b9ac628ea6b6c68500461e244ac85929ac70cc45324bbf86622efa306c60d04d11cc62f787309a9f353c7744d5f9e4e3cc41fb8e0e9abb12fc4974aa1925e130c94c4a8994820cc45444a8d9542291c1988a8c8c7318e46acc7130bb128ae0078a2a9aab4d8c37585d89343268479383f31e6126861fc89a09aa3354480d83f3204935461fc83ed2065353e77583ef1de535362618f569a9705c464285151911351652e8aa11566491c55b43c38786146c2888c8e9a8701d458c4d3f8446290a69cc6b909c134de38b85d89a6b49b42224d319e7e3cd41f88e1a935725944d54d2f895a130c7a74d2b825a49ea694cfc509563f62693ced31dc212ac76c473f8e7e164a691cc8b16560cc462c4d1f9a3e12fc26090d49a3f433c26191049a3312f47c94d0d898613048a644b5897212ec25a91589a0334047d28e3307e23ec2680cd0107fa0fbc7144d019c4e0fdc7cd4cfd9f5e3e8c1f88e3099f33e4c88284af21e133d637686e90bb133c64b2819d0a8933b615c85cf06051906320859283a7074c3b6961899d74f1c44d481190222412674c4352a9d33967e5915099c710f42714cdf9ff240141f78ffa99bb)) (q (ReplayFast.packedGroup 6 0x39ba7abc04906213d1e06a804e9e7f39bc07d8f069dff0ab47a242779cfa09dc8374eeb8be650fa755c01b1dfd2efe77581cb24ce11acab74791886a1e42411c33b104646ea0a2ceab028a2efa38dc6430e353cf60a983108c1f51143074eeb88d2072a748c3ff1d2136de3b286df1b6d39c6b858e509ae32eac59f8baf173e4d2c4e041cb8df635c473881cb2bf64bdc79e8e718d4635c26cbd7052eb258141b6901a9ae33d1c2308e711a8e3cfc7a393f5174201c4bd98bad175623f435a86090c5a092c4ec8d71175e0e6c073889b10ce1dec7758ba32b124ebc33d8b3f1b2e3d9c228855b026a07cc3eb4f479e7e3cf6738956f2e0a58146a38b3f175e2eac79e91ff13813cfe738846d2b063afc01186911a8e391c7bf862f29493cf6038956f2e0a5814bad88a3167e2ebc1b68203173e4dcc16b4d479e7a351c1468f3c9dd7181ca2291ed0c5a3eec1254e71ab1e394479b8efd0dc61be43c48d4b0f1a1824738862d1e7e3d5ca00816b0be64b7415c80a31dd611847b282369ca33d1c72895d69f9f3bb47c484bb21a93eee37186ef0df21e344ec4fb38b9e10a42108ff0839717c412181ca9f3733d4195460f8dde0f8caa8860f06553dc634780f305b53d962c2815309c53d761b697589e8b1824bbe4dc19b82147c28b8be69dff00640d289ca864f33d41934ef18be627f20e5cd4b039621aa776c4b709723e62368c20905b51b2e2ca961284f717cc4fe827a8b6b1b442da86ca9b1f05546c74ee3ad1e4022738c8bb2bc25bea6d1c3fb07da39c26a8c4371cf9351e1408e4698eb39e43938e7c98ab17ccb684bb989aa5cf22a5c0290aae152a5b8cda3096919d62e7867496bb2d745b88c8d06d231925c7c36b171d2d765b8836b06ca31d2583cf712cf926c61c589b095c3057462a4ad5892a1ec2250c4a11e5528266178c1706d62d724edc2ef24410466a568118936319ccb6a492f8b520754b9a412f805604ae095812e922f47bcab747b19eba24bc2608fb2881b35442064301860248ba320c643058909663d882591fa118fe31f864091ef01c497b47cb8982245a39ac2a92b0118367d093ec8a2319cc038873489e31fa430643d58cae1cf42d443518f1a13c2180c30121a20fb486f430187e60fe486342ef808240ea12cc7b11f9e12fc8d6420b8f0225520e5c9592841067eb7d8efc828b0cd41978b0682330bbc04497bf02320214abd804729965e2208cc11903961bc450486172d76022428583d500da039c1a8978927460b4c4d880712cca0a8c15485db0b82567c2358c79021e067c0a2931b060649dc77683010996574c10595db15ba3a0c9a783d117722f441988ae0841709d41408ee31fd23f6c7f58fdf1fca00ec4ed414598f2022407a850b00da3eec77d86ef005a01140ac85290936082c0a28be717b62fd45e38b4f25ca592c99d414591d24cdc2d2889f10aa101ca3c83c5107a211c8e987cb0f72062c6a38ee31eca000405888e7028a023c47b420b84ea0a047718fe91fd63f7c7b29261122e211c7f287b90852537c7f0419f81120f5408c8a0903961bc41a897892cca01c4acf80e705a60a8c15489b10b8211ac08782cb06c6176cb5d850b00da082c98d8ad51dda0c042658f45033e3e6c24d94791dca3ffc801803b0d62269a105d7bf0a1601b41898fbb1df61bbc01681590a52126c778820b1fee1a6412c8ae325ce2f5212cd5b50a21082e1058f4528f20f1412c8fdc86a328241ea93d903960464379808900ba0ef4a658609123249dc3f4862d25ee0c44be6830d07860e2c190925506a23d220e5c089039640ba56aceff15aa2f5479cd04517b1072e04493d92d76072c8218f38977f2efc7554f3980e2258497b9789008a4a142e397cd0571072e1ea85f72d6202246b986e51f76011408781cb058a41041038f38839702241ea86e51f76011403892f72f1236240e58f4884b320f402b860123a609621a8c53d06a21112822d6471781410e02e928524ee172498d50419df657fc7dcc2ad1f71072e0e58310a07f4b74936874aa07b0e2c59b50218dca1a2a79cceeb041a3624abd82d89dd7084c1668efa93b33ce4775411982325abc04286fa82330464177d3f501110466afd8a090df6352c17796bb27b202241ea92f712c25e24151802d008a0ef423789d90dca176c2e0824b06220c34be6941f06c60bac6e282b92b3e40f493d811917c22f8c5a490731785046614090512042414c821811911950bbe50486fb011211acb5d93d912c25e2402289d9207a0bba6a5c5c70b7e18b2177c2ef1a9540f618695eb2a293d861bf82ca9e733ce45fd833315d9365e1888d970619271e1b38c608a2323a499789c68787190c7348f6105710bbe24d83c305de0b7c28896a316711446288979c938f5f1c4e34b8d85c22e326a5d11b1a960b7c1774e258076389281dc039007a3b4a81cc05f0c3940de57c8c330a2230b27bec375046d2f362bb84e2976b082416b46a1894a466a1eac0890d420f54b5f97888d431a840448a09057a3df42f889b125ed2b7656e8bb506622f327bec6a101120af4abd92f69e77156c5654effab6a2eec5fa8f3b15c50d6e1ad8eff06b12ede5db8f7d18920ccc0b850358bea0f32819cbcf17ca0dac5a4502dacb2594a5c6c2df1549134e04a84d296e32dc45c6836716f11a8650480710112) (q (ReplayFast.packedGroup 6 0x87c552508f975e156c5d5507f8aaa156c5f6507d91da34fc58c4ba98eee16925c1cba9175615345d74b7d96fa2e0a795c0fb1e5541ee0389772a0ef096c9d1507180e2164a69fc2271a7d3f8ea0493bb26193eee96f8d7505a93e86ae48c2c9c57305cada8c2a9c5354d45644ca78b16163c2c88ca6925b38a44968bf4973738ac7614a5f8aa2297a5c9cb93171615445cd4f1f9d7603ec7a84e1d9d1203ec78f4e03850a0a4470e4c4d887610ac2a04b0396063132344c2430d110d5e1218356865b15541964b718a162dc25dcc12517712e460118fe295432a842a48b908ff7145c3fd47178e2e3eea4bbc5cd12ed24ee011893a9433029450c448f848a123a66dc24319b513ce0b084f28dab1ddc36a4a3788da28da518c24114612c4e0078b128307145c0c1493d848224f20cac0b90329235e3c688d6899b25942664a358c0e380a408c51f10210ece2aa83b29167091451a435781460d5a196c221065915a62b488b29abb3e843774aa1877e2a825c8c3bf1ab9152e93e854b172130de61f8c370aaa2d8a805c06905313b3e04a831896433b3c2e0927e961730848058c408eaf2c843ab8b0a863300e418c506f9c92393c25e8e3e801b5b7c33a800ca03325740f14151a03208349e7414b82a2052c015506ba37e4352833cb5916ca0b8c52a506580e20b5282eca83187a0b8c60e4eff84463bfa82cc87d12660b5a829d3c504ca1dac4a94d278ebe349a827c6a124b53fbe8f2841299eb33d413143038cca0c0a52cd64314b22a7c1b28a6089cf172427343b780ba0eda560d76d15822fda257cfc9234e12bc8cc4ecfa8be06647674d5584ba3fba0e7c25d127d07160e781c50ed914d6009853491df355447790290bbe4092809d1111352404a825d12f031641da824c19d14b9411e1558ff08d671acc8224d2f80760f1442387b90fee02c4a4387e31a5d4116a2e8248a087399485483f1215906d63fa81b50f6e289c7585041ac62127a80fc03300f53ac689d919107de458a750cea11d620fbc749449989b6407c24c5023a5ba408a81dd6f301de03cc1f2502f887e0b02811c713288a16f4af6501fabfa138a80dcec109563ad24eac9d520ba0a447274ff79d3e03ec79a4e299c52127a7f8c87d05a53fbe167893e9fd70a441428e489d97053c7654fe99656291c7f2c2e302e13f86117857f2765119e11980b686f7119c1bd4fdf806a00fc70e4fddaf825bea7e1c24304be0b3c4724f7f88561d2a77bd25b01f6285a70fce1f10c53b6e12182cd04ba0aac0974ed781f63bda767d27f28be17245024eb9a9763ddcbb682e114b11c4e96e94450e265b841694eadaa9e5e0a74ac87d05ad2b461fd83f5214d2b36568851f0a262b324cac0ed132926fe3b089be9caf04ac40c4a1f8ebe287a70fc1d1038e084a6dfc5ed28ba4882337c5a90cde1d1649087448d7b1c3435e4d5591de17b42f1915c99bb56bc2a04a9b8a1a2a6a5cccb991aaa3372535c2e314d5365e744911107fa44a2173c08105cd337680f9028958f2b1c8894b99a0b25c3481146a19d723a542538e9e8103020435084bd19b91a8604086a122a5127e76b8be086b748dcb13835a85cf5f741739159093e467a5c8cb990aa22e426aac4bd094a412a697c0951fdd349e3b2876b1aa933762539142956f46848a38fc309563e92558cead2d2e44d41fb915c8287190c1aa8143103129764b28546936b349c69796811e6924b62ae8b4e922f03ec8fa490fa8c61c64b13474392421d0a050c0a1125921be04d93988e77177c4da468ba42a3c3a319cb79190e1554646462194ba2ac42aa8ab6810f021c437890e80c711a403144f98c42490a13ac4f90e75072e6d18f6480c7072c33580630671072e031829f0f12072c236802300e25e1413a8917242e337410682b50c663bec4ec95df0d1509d63c497850c920a7c6df8d97051a09d41478e569b7f0a7caef8d969b6f1e2449143d395f60f4c6104d99958a0cc45aa47c58f8a28f251dca3b15ed2bf657e83350666310a57ecb09065e2bf238dc3550e3528ee60e833118091f16a4a8a7a8deb1b846db468b973a560c56b8bab2a8e2eba031c0631df6187c37787890dca1be429481632bee11f4312802305e60bdc4a8867f0dea18fc3f489650c861a2c3e283050722161469c468b82ce3b3c061868a8f8b018c37787890dca1be4294802308fa0bdc4a886f505e618ac0e58e510d220c440a98d708c8328ec53440639b321a7c31586a31c3e165c76d8dbf0c821a8c3158e1f0c4a008c34f861f0b2e25943c482c5061a190c4a893a323de018c275820d102a1f1422246418f12008c3ce864112a1366634f862b0d46387c6cc8edb8c561a8c70f86f100461a7c2cb885f1bb93b3e106969f1d9d37766ee8fb09a73148c69c93a88d1703543454e2f9c5e130c7604d4d9a9a3b6a796ce9701f63cb268fc3f121b5346668f8f891a323e626fdcdfb2a61021e86880871cdd0c2e3ce830a9dff089c10e8a3893d31354188465d8ab627a20e5c50b1dfe1bec28580230c56072c32e8f7e9dff142c14c8e1f9dfe50a470f49b7936e43ba7edc5e929464882248c6b909213f463428fd49f770abcb174eff977e3bfc5df802312763dfa7d8c30929160c4277fc69f1dfd3d9686d8e7707e2433277fc78900461ad437c87e91dfe25c26d1cda31f62) (ReplayFast.packedGroup 6 0x289c7824b5f9fea112485d94850fe2263e915920e88933fd44c78f0500722d8c735828308921edc5b390ab131e3c145b18e6b01f63fd42138b5e96cf263c7828b631cd603ec7fa82830fc61fd43db8b6507e242bc034911696cb3c145af8ff4931f2d944c790af00d218241f4944506120904811809d2c3a3e1c024802b123a04a46cd978296cb39ac5b1c29702312d8621f90bc96b70ff45ad4b5f944e42c25adc42721552d662448088931f10e41f890aa8f0f0ff473545e19f0e178425c8f8507de42dca3a90ae810b263c04245dba3ee05021d2c1b111f50e06ae08dd30fde16dca4641f78f0e1e0cab7400dadbe0034b3c843f023211ac23080f5085610ec21b86752f62511447b8cdb0bb6039cac4823d1abe392ca6a92210fea1edc5138eb11d420a0c847400daade07dc4518203001a17c449341f7aade499c5d7956f1caa2e7c3828a630c922eac5ac8227047a08b40fb930f06c60e920fbc43b087e2e0c1c081f696b32ebc5d587438e0a0da4bdb427f84fe020a2c0c5a90f02188c314874286fb0df42c097128fd7010c08587ea96af1d045aa870b0e12259a1bec38d06f91d1e71283c486fb0df42c0843f03c90df61be842b0e8d286669582128e8f0df4216837d27d616bc3c28581071a078c3a3845d1431210642083c4871f0a6c08c437d86fa0e3c2c087490ce60df25aac9310e810df61be858103aa10fc3a448fb807251dcab4437d8b0223ec1be838d137d23ee2c084372e250df61be93eb0b5e1604222865f11f60e340f1492784d604649fe48fb841236bc16b44a1894223ea1aad41108e10be67d8830905f20d5449345038a0e140c3af87650a8a2342562c49b15892cfe5ba8e5c958b49ec1734a5592920462508c5f10df50306060891e9297147c47e479b852e4e8a11ecac500e701cc5b2823d0f362cfc16f912e8f3708f49fa879b00e22d646cc88398dca4e423cdc23d208a2d8c18f8b670eee01cc5b28905114e20e444f881d0a3e088c038879b16b2566cbc4836304a2096c5aa815d0636453c508479ba7ea08f234ad38d0eba0d466c88922847b08f48228b6314aa01cc5b2831f16ce1ddc48280751136209c44f88550a3e162c03882e316b24e84bad878d11462d541b18203072e473c16b82a306da2d5c3828341062e22b433d869516b610141e79076847b3094039d04516c60c7c5b3877708da29541a8879b167e01cc28f8905239e226c8778b55104e08f23cdc79b12962d7a4c5c15d1391252e371898a86a31e6c5af86e3131641145b1831f16ce1ddc482889b104e11b452a8b3f05ba0d423cdd04508da29545b1831f16ce1ddc111815f0a2a169444d882720ce2cfc03982dd2a560d465ac833316aa08f611e8b5700e21e243f48b3f12960464bad83512fa20d8c9fe860905d618944b2879b16c1419e315878920ce1b4c37b506782be41145b18515063e2d9c3bb82230b4a227c43f9066a0ef41dc81f8d992abe2d62833c45f2b4a2d6a18fc31f14aa58145ac82dd167e2b6c833431fa49a41145b1846d16ca1dec482889f103a2d6416f8b3f00e2252c073978904b6097c5aa913502ba0c7c32b86292bc5450e41a87d12273057c28b93c0a26b3664897d3f516b1446e08c8bbea0ff057c28b969aa08b41142348b6505c6499c5ac504588d62952712c2ef1c49122608c82970912043c083810b0c5201f403f80232f620b14bc4893305561dac3b3894f123604b43614a37857a5402244c48902320a5cafd97888913046423086f10de618a4311829700465e24ac08489146d18e62d486391bb92c9e5938c1e9b6717b48224beb8bda17bc86a4be78b2a04ac1864489823218a43118cdb0dbe090cac9810f020e11ac14b807d00fe57ec1558f5f129e12242944b2788da36ca390c6e30e412c8e86689a920012c7e15d8fb0925b145c9724757963e2c8c3ab8b26893f24b424f4b4b96962d3c5fa8be7090241fa5a5cb4b0ab6153c5f5848117e12d2e5a58b530902197288cc089177d23962f888e4a22f181cbbb511180e23a52887c4a529a126062b28481130216c43b292f493c70b344f1510d8b0e0792375c4f70dd543de0ff85449d530fec7544e1593523a620d9ceb703663852754c3ed1d5143bebe58b3e8943565c2508f34a1bf437c61e4f399e722d12871c7270b6a53248f550dfab6a307a244c0e72f1212245c850dd8ebe563249ad4c72aee08ac49a9572a1b3135426b8444a1af1a5c1744f278f62169c0f54b11a8322c42695c4fb1a551c6e3ce871b0b25283e7938c20934b26945078740a18b22ecaa250c18bd24bfcae044a1af221282859c959283d182e30583e8a15b455434b9156a07b19cc81e5055a2be3b341f8917e9fd712541864f71aea64872676cced0ab2155c5b34d37a66a0c423d3cd370f4d3d6633686c69a4f0904034802a99db30fc2ae8b6293f3156c5b54719a2f20fdc8d5453b8e3214ea363c5a91242222a29dd39328450d4e051812b06a633b216dcd270a110a9e29b96230e4e3eba127ce5d054e3a4a03dc035078a093c03d4131a6820b6c7b894e2814b04c4052853b13f1177e2ef86c697373fac5cd45bb8b763d6229fd42324da0ae438a853e8b7741548d585bb232142a649494c68f9717943e5509b8576531a849c437058930de9f98c369a7f24a408848ed91da34fa83ec8ed20fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f47e985fd050e3e622fec6310bce46ec4d487ed0fe2479491595630f62154427b8411088e0f8a220cea31fb2021445a43dd810a38dc20b8fa9145a3f5c1f88fb50c0e5e042298f8107c609c421484f7154102161ee8ee1021602143408fb4810b02147eb841707de3ea21eecf79082e3ea47518fd90bce11047e985fd208a0f747fa8fbca08b09ac0444ff588823de40428fd7082e3ea44d483ef0f623ed427b8453288517f67518fd91ef2105c7d48041010a3f5c2f380f5023209ac8dd89a91ca61a5c2fe44418b4e3fd47518fd91ef2105c7d48041010a3f5c2f3844120ce536c223847101ea1a5c7c14ea3882e3ea47bc90451d463f5c1fe83ef07f238dc7da8fcd2f7e0a6c1dd89a920ef10ec3d84ea3810a38dc2208417208a3de47d48ea31f9a0fc47da89d705320eec21d8aa1954226a2830c9210b2d41167bc8283050a3e1a76fc4532a7128b676f84179ef2109c7de84351fa610dc7ec84391dc2105c51683dc882f105c0428e370be61104135827113fa3e0245ac9891c6d105e83088b51ef210dc7ec90452b821fb48f28fd70bc6105a822d0451c6e41ae135811887bb0254ae083dd0c6223ec2aa90c0a0cf178c43291e50fee22dc126861b246941168308fd7208a10dc7ec50458d2e177407d802f084e3e0c7de4ff588523ef22fec7f10aba5e3a220c5fd1c6e3fd477080fb08823f643488f7905065b3c3f8880d05d13fd67bc85fd1c6e0a0c2208a2d006646ec3f8922b1fb21a4491a842d1f79110622085fd1c6e0a443518fd688833fd477085fd1c6e11047d486a307fa3f5a7fac66b0bfa38dc351846d01f60a8453145fd8bfa017c7fa45fd8bfa3fd67da8ff5086e3f6408c826b1ef21a448228dd320c310e47705045886e3f6431888b5884e3ef22fec46d0bfa586477045fd9ef202147eb92110fde22d4be49045010a3f5c7bc85e30d2217f47c05045810a3f5c1428f789feb3ea404283ef1fad3e1e71b80851fad3e162cb8bbe810b12247c28fa9087210dc0058085084e3b847ec844704d63ef4a6d8f792e6e21927c2cb5904d60a5c7bc8f8111fe1fb48e98f8503163ed27c2cb591ef20a5c7c088ff0fea21143db87ed23ca17bc020848900be359cac996191f7a111c770809529b6559420980b51fb2154c21d8fd29e0b10a43a54edf87fa3ea220bc631012a23ec8608417086a15547e94ea3886e0fec7d449ab8a4a5bea373c6e71355397e381854d1d45333e10683291ae921be3b395552a950dbe66796c28263425c72f83f1212103c6216852306de135c09886f30de23b7c80b80f110de054ca76486fa88e01c422d40f18046080c106809901e221ba76fc0230c3e1a7c31280631ab237ec16b8203041a0264030886f829621ba098c52309ae01240a9808b273210fc04c85f70262008cabd893108b6191c5ef90168e8b18ac37986230e8a125a758d32b27313a86750906b22093a8675090f10956433a750d1bf094e432a62dcc5b06623232735cb5d002d39763c486f89cab1a5c2dd49cf939e3b7c61f4b2788da2c9a6f2c05d25aa0e3a6d7c03b2a19366601f94c49b0b586466ac05d071d125e37986f11b0906760ce8496984b00e4a434b83872e0e4c5fd4b75881e0c325b3c4750aa22772192c643276e195c4b2871b06492d9666a80a0957f2e3455f4b61a6ee4a025afc6b12a2d2d6e2d48de4966f160459b4a23a5ae1fd43db87ed23ca00e43188095082e4c0405a852b2a11193e143864e8f0f132c93f47638bda00cc14391ba8e5b04a4a2584f709261c448f684590b2d0e062f4876311fd09561c090611fea09b43c390ab0bde23fc4d487f50f6e211412a90bd087e10ac21d8f0516ca42c485c88fb01f6443c25884bf034e39ac85a90b71f0e1126022968484ab3fd41c090610f0e42ac47f87f5108a1edc3f691d3100209b44d48041089242ec511842d08523c1485c82a5221e12c425f9083216a42dc7c38243014e1cb486085b716b602c4002825496b70e048308ff504da03ec735818b297a42ba396c72d0aba429400080fb1cd601144b681c52d09288e7fa838120c21e1c85588ff0fe248ac3f691e504da26a422490bb2162558c511843d217212fc396855d0aa23e1c852947103aa420c15d823c94473fd41c0906111fe42c43f691e523a609b4782898929b639ac223818b2b2642ba3c3c38120c23fd41368439086e109c21a8f05217a42c485c85e1ab8217a4318809511f61fb486091e527ad11261c090611fea09b422490ab086e10e421390bd1e0a42c434b8a228893185c1c083fd07de39ac857829b2f7d0e067fa844921760a141c080f50bc21a5c85e87871e0a03ec735805d086e42ac21d89a9217212fc9dc8f868f0f112485d85e10d2e2d822f0c44921763fd41428b5b21561f8c1f790af0c261fd4422838101ea1e1ca4c85e08f0f112485d8b5b0f0e42aa5adcb5b086e42f25adcb5b084e42c43188ff5089242ec1428dd316e92d6e7fa844921760a142f190ab0fc61fc4915923507de42c4bc090ae8703112485d8b5b1cd60e045af90aa8703112485d8b67217a3fd41c08b7588723c121c0c697050a178c1c04b6796ce10dc8554b6796b639ac22490bb16bf3fd402e82850fc61fd41f787b7108a42bc30997810bc252245b24b5b889242ec7fa94850fea1edc1fe8b5b215642c45af90bd0882) (ReplayFast.packedGroup 6 0x1df42d0889b113a1f6c4698b6b126e2cb45808acb161a1b5434997f096d7227446983990662316c5b58c4520365fc2594cf9f165123f657a839918f2566c41a883710621f443d5882715ea17fc07388fd2a7a2e249a4894b15952e262858b8918e24cec15195fb05ad23f657a85ff202623f45948b89197e31c462b94191fa64106175961ca03719247d4501988d64fd460b85d527ea305c57a8b79191232342ad817127ea305c646846d191640646448223237a22743ed80f5034e033c80d8649117231945ae93652c8e475c4fa48b986e622e280dc7430bfe319280cc17108d6147c644501381ce096c909978905a61224b314fbf85460dc2751c5e9299d12be03882d6882f12bc20b9695010919b62be8437252e19b4af14e359ffa3ffc29690028cdb11a43c2857d137a19b42358023259610dc45486232add2f3e2f48bce91cf03ec4734cbb9c6a3a8c70c4343831a0d0a5e7c5e52011086e11e821b043229ea257c417095e02142538fbe8cdb19b42be87850be62d52535cbe314d62f3a597cb2f0a3a145c6594b2f965e143c594454ba5ca0f44b80885089034f0c24096aa8053152c9fb80291976156c65b4f798ab608749a4920d2ee112fe25f8f789a6b54c469a4ff5841a58827f7c41b0e953f66a04881f11061f5498f83f726193f5e16e82df150e11b46204c1384425dba507c23d1826283a2ccc7650b313f4e10b91729f9b004401081ce8eb700443ad4fbd859e598c244829a9f5322743ed889b104e3ea4bb8475b8042411a0c2c21b07261c140c2855d0a1a4aac18b875a9f730e2c18841cf839e25ba5b0c37316c11dbe2ad876e9f6b16ac2d784e291af148c7b844e98d0a228c46b84e89f67148c37193c29f53518499d4f9b86e61a527bad6fd0e1a1c2424c4e339eea38ca7ccc41b08b53e1e2639626897312dc25c8084972308145c84f81a682059469342938c4a0a4a7bcc4bd0109154e47d87e313521fb42a98fee8d2b16a437286949eb32504abd48898a4622221acc2a906b208245b0479384ba3fc2056c0ad0f2538a6213845a837f06fcb0a8e289dc3011426a8ec58a6a055a485c90b1ef53a9624480829d4706c47624e6b88da2b9271bc44728892b8634b80fb1f052af68bc83f51d8906b68909125224e06b488e44a382be2b8220bc41709461304254919a93bf12d44ef8b71097e469a530c62114c2154c55e49a5934a1112712c6e31df91d267ac8748850f0a1ca264b95a89a001c5ca401d803200724a2c6a30df5009e01389449c2f179c91a46e78bae1b9a0a1c75d028528d62f98a34942b1e1450a46bb8aae1aea4c0c5211301372e1df8e2491db41f42cd88ec801b11b4006497d839a25f269ccd3909c513ce27994088dab162c36a4b13884e3eca1ebc48907ad09d613a8d7e902f08ac40b401d803a2c4a4a6c2431299235e12188d69b2f008c82c4cf58b524062359c5ed0d6533b6b3a901a8cdf19bc3a446e78b921b9a0a1c7670285183630686ee99bb090c7dc4cc58afa5b62108c77b042132c60678a2c989b149c4af4a2d88da28b41654af588da032cacf8389145b00341604a158e1a5892508c38b166d2516372894492d3156c3ccd3490e86591c44e864905461f6c4b482c48d77088c28d8ea48c73385c1418ef2837f085c10c821b1485003623581bf0019079e244838e801b18e431e81e7001a2efca808fc3142918e60068a1083cf003431e8243057e19c40df94c703ce3e6c67a89fd0df5079e15e81bf2e8210ec15f9577273e10dc23094c70ce600340f382a906123ec4a3185c9040a1aec28284db05ce0f8c73541e7837e0af4184974108760afcabb939f085610dc23094c70ce219cc006863d048609ac15082990c1251144bc8a052c0e5bec45784db05ce2d748098cc5159e152c9fb8517196106fe00681b589121bea0cacc9f0ab62e02006c46b001a19cc006879901ce065407a863d048610dc038823d05b210fc336843b08c210ac4ac893d288a1cf400b8d5f1c962ac40da8898801b18f43cc81bf10d60a8400641bf886e1e640738195057a0afc15481e72aee18e41848a2d1f62518c2e496790876118462689271eee005c6cb903b037e4102516c2bd062218e415f879901ce079c05b82ab055210dc0ca824323e209941338d8f2cf210ec4938f77093e365a3ccca2d023212243cc80e70c7a484c087807d00fe0654121867505f2372c7a493f507220accbe6891d10ed2a867348308945b18e408c4799891218f4121866d041518e615582bd04860c44184812712360a8414c96630be2097c12d86390b2d17d626a932a832b17d43cc838d01ce17d4339822b0c7a090c9ee89bf2f0e065416c47998b0e17d631e8649145a0af451b8dcb10d619d4b6f85f50876039c066957301ce033439f87990456084c121876d0ee24edc93b82b3014e11ac0a9806d026a056469594dd0a523374b8292130dee1dcc5508af510222bb257ac81115d62bd4bea8afa954330ac6028af7183a0cc47504a2d845618f451680cd08764f72516c0e70456090c15f94e90556046448d859527c526e60738924916b08f46768c2f0ab630aa2fed06729b511064dc829e882f128c25743dd861a5f34a314085810a3f3420b8fa907f60fe47c340859ef20f747de84171f52021471b80351d463f641fe83f11fae3ed430384411dc2)) (q (ReplayFast.packedGroup 6 0x134775943f0b8217143c384fb08ca47746ad44658b2200e48ee8dd50bf635dc23283f719cd1196224805d293225747a440a583f609c42c8858d014a36d4232849b1ad610d46fa84c11a82109c7758dd71bfa0254b97841288cb07ec0528db5084e375c23285f31bfa35ac90885330fd9119604a81fb014a36d413885910b1a104c4308875112654cc6f197331a82119421a8df48a674794b8e40a583f609c42f580a51bde12dc1fc84191bfa375c1f68dc71ace0fec67940a584e217ac0fd85331b8e213c6f184f700ce375c20c849b097a51ac6fa406789ee114c1f28ca7014a16bc033484f83f609c42f584ab083254cc6eb88750852210c47c8df48a6700ec13885eb03f614cc6f184ab0ac3534ca99453383f60fbc6fe83f119e6122413885eb0ac237d42d384c70a66130c6a08449277201145dc81d10ed914ce2c6858b083232dc2998dd68ac307ec138858d0b1623e425e8843112615840d381b1089235023e0c4271ba11d6613587e28ea3534467f45ad896e5cb2232c58d0b165c6a0fdc43703f51066b8e92192ac907ee0fd82710832361c2158da52e3a2264432441983f616b413885eb007610ac1e2883d23ca5c746c6803b0bd610ac1e2883d108e47943fb971d112e356a0fdc43f1a16273435181fb0c7618f46a58d111a0609ac20c875110c907ee21f85ad139a1a8c68581fb13ae09ac42741fb887e16b44e686a30be2008c68581fb24ce42cc2c8858f0a4e14946428cb519420b8c2328aae8ea31fdc3f18cfe83f7343c35186170c921d640f781fb0ea2163c2c58adf161a148c663869b07e2233466987c10912040455c4b0d8c2e1d640f781fb0ea2162c65e83f10d36334c46684890f8204045594adf9a1e0fb468a49cd887e16b46858d051a360a3c427c9a919fd16b621d843f04e216b46858db1096613042538dad1a5a213c6d448998fee354c44bc5ed10bb0a04ab4484f8856369404a971d10ca1ee44f98ce1089204640d3826b0632354a2d6c4bd0876345c2158dd12e3a21943fb88991ac909d624d84ab0bfa12dc6ef8deb025216b413a484b8fee225a396c5250f16268a2fec4bd098634ea138cd6f04e238042fe8cf7086e36e42158ddb087e3484b8e91e5107a0ff46ff83f11b9210ec6fc9765221e0fec24d84bf1bce1cb46f845fd84e2380421b8db90bfa35bc4258ddb087610fc6fc8d212e3a479441e9765221e12c425f8de72e6237c2425c271085638022fecdc904e2380421b8db90b22163c21f842b1a42376cb8e885d07de212c6ff85f10d4611bc7808d7c84e7536c8ed8e1684e335bc13985fd1b7209c41f88dc884e3213c6908273006616441388ddb29b647d443280772e6d09c613985fd1b720ff46ff860707f637c4229978108520f8c6be8df909ee09c44d484a51bcd213e42787ed23ca5c8456f484f84e600cc2f4949e8bfb17f421c8d208bfb09cc21389891bb509ce67b8273091237fc08c826b01ea273469080390bd246ec3f8880d21ad09ce67b89cd1a4216441398dff0bfa36e442784291bb6536c69e8864909f17f46dc89cd0c9211146b38dc9109e2c061358b588bfb27346908427086a1a0c6ed8df904d61782139c9cd1a4217f46dc8435084e37e46ed85e104d609cc1db8d7c8bfb273469080390b222c046fc84290bfa376a580c9cd1a422c043fa884524c212fc1f797271b912c064e6971e8bf717ec2c8858f04e6015c8dd884d07bd27364e684391b7127364e68adf885a376a4e6c5910b1a18c420888650fee41ac3f1484f8b22163c1f78dff16c635f402b860107be273442741e583ca470c94782da95971c146344a338c86165a504c9bb2bc527e62c285731ee214a24f0c0cd04d604640739572927b1e0496e82ad274624f44aa432f88da5a842368335065e2c124c9c7270966278247ec489016d02ce00690230482188c244957704d62504355800d091203d42f8843b085619cc2358a05140e23f405995e71c7d02ce05985eb1326381c8378d2e932717acb3783f11a5e12f481840b3816640a247ec8fd1a623e8c014849b28f21c8c84a48fda9aa17b41248e670fda126c40080290262422c4098f428ff323f41f187f9032e495a49bcebd126e0fe47544937926e0fd41f98e9a926f3a4489848fd80ce0f921d9c2190765205e105802486f7259c93143718ab63ea2105c20b0baa02e610580e701720464a748371203211b4235837b05be0e645958335126d0dee23682df19790dc610580b920320dc42358be086e3039c08c94e906e22d2456f846d17c60e6406794c70a3e56d45db949d05d60bcc5e1849d20e63efc5f2437196920e64819836506f62f0a187c4611945082e80c80b9174a11b416f8c2c818f205cab940b9818e4064011846b01720e641058f371c55082e809812f97fe0cc457840b993f20d8c073825b04ba0dc4097830f2f4602e4ab984891f6217041058c0d06ce30ba187c443062104be1b8825d06c6039c33281970456110c4c9812f061d0dc61b1839914125a4c3878371001a28ca063c8fd06c62bd451680c71fcd27e607397891f7a0b4a47ec5d515ea404c80c839908da11ac47e8b2b1a4632f449bc51f2f4923f680c846b15ea0e6463c85ff202623f459489f9126e142ca9e95fb25ee0a8c28f8acb2c8e2c324fcc39916020cc44fc8c5a96033cec5964937a032) (q (ReplayFast.packedGroup 6 0x1ec01f81d119e607ec138803f03a2001c0d08dfd16c635ec02181bb1b8e071c4248a2e8377001c9ab41a1808609c401f81d103f60fbc9ab8dc680f70074003807b037607e402081a083f307ec13881d107de350467994b11b8d06ee0fd82711bfa35a402081d080f7001c00e807b034307ec1388d6b1a4a335cb9293b92932223c02f8d491092071c6ab407b83f609c402081d11a8233cca448b6300be35ec6e394cd109a071a00ec27100e6015468b84bd03de010467f400780e6001c00e81bb00f607e402a81fb1a3a334c2448d1b04e2157c0d083ef0c6907e62c8858b08d611840678c2283430154669848907f2346a03dc0551a2e042c677401d800e01cc03d801d020b07ec6da827100e636c439385b511aa2254b92401d80e6001c03d80551a1634b4082810d0b2a07ec6da82711b621c9c036858f093612cc253892f0d9636b46d481c329d23d04b8989cb003a30d203dc06d00aa07ec138858f00f606840fc849b097a12ac2fe8d171bbe01240868105125e5a1409681d5038653a47a097131b3e272c00e8729186907e601a827103de02940e881f5885a37420e8c5eb03a1068601a82710b5a07bc05283fb085a373a03dc1fb1a8201ec1fd8dee80f707ec02a8d1d04e237d425e8049020a0434036858d0b1e01ec6f196850996070ca748a191852122c613407b84e207ec6fa84bd006a17ac2b0400781ea01cc138813503ea06840ba81f90bd617f4146844b000e01ea0fcc1f5034205d407a827103f636d42f280731b6213041468b951aa506860fa81a100e6361c0188271026a17f42f581fb0b1a0f1441e887107e25d1c6ca82710bd60f144218893014a5c946ef8dd11b86019c6f541f5826a01cc0fd8271037617f401f81ef021633cc052842d19cd07be13885eb00aa07ec68e8d1703a32104b9241a1826a01cc2c8858b0a162dc427181a1061d06ee02a8d0b021633820d0c50b0466257a052d4f92e4101ce02a81fb04e210f42148d1d1a163444318972110ca47943fb883d116e480467d875100aa09c425584b71a26345467f805503f6347413891e31a0e076468284490ec6334a02ac271014a179402a807300765c8c1e284191086224cb9281a11b9a10a46ef41a180aa01cc13880a50bca10642c6858f0b1606840dd84291a66133c0e88dcf0b4e32dc65985731131074601d85e5078a211c3fb841907f237541fd83ed19ce36f402284892dba1d646ad41bb807617941e2884311265c9442387f725ae35920d0c271014a0154039803b0bca0f1442387f7114a210c4499725034210a46b241a1807617941e288470fee229420c8d5a80e70154052827100e606842138435037604d40e841bb84e2029402a8073034210d42138dd12e4a225446a8893117a1c9c0dd8d3309a23bac6ea89150bbd07466ad8dd11a665c9442588a4837706840398055014a09c40dd8dcd2a6621cc4489725086a37420ddc427034301cc6d28055014a09c46a984291b620f7cb92407380aa09c4052859129b621943fb807325ae354a039c4350b22536c43088932e4a35942c881ba80ab0294138859100aa01cc0d085ad08ca36c20d0c073014a09c40d0843503a210a46d241d18b22354c0ddd4db07d621920d0c591007612dc2148dcf29b647d4139886505c21fdc3f18d6080e709c405285e50bf601cc0dd81a10b2210a48ee8da4834301cc0dd8271014a17942c8803b2e46130c0e88429034214ca0e8c591085216da0e3c5910b1e3c020d0c0730376169c0d0849b28d613dc27d81ef089201140e881c725861db404141ef814a10a413885e50b22477444b41a18b2216342c581a1195906ee03985fb00aa09c405280ab1b6217f401d97231bbe06ec677844903f65c4c6d882710b16567c0388c3f04ea11120ddc03b0b220fc46e18067122e3742039c5fb00aa126c13880a5015607ec39480731b6217f46cf803b2e46377c0948db1088a019c6e181bb08d607bc1f88cee83df008c2249209038a25b20ddc0671b8606ec20d845511a20fbc3798df28377019c6e185910b1a162c6538a0b1952122c1f883ef084233bc6f98967023101ce13880a50e52142c02a85910b1a07d40f781f90b16169c3e08073164a32a42b98b85027a06ec3ee87d102fa05fc03a807915562f6c9fa8c7f0662403462940738b4e09c405280550bf61f04214858d0b16118422f80730ae62aec665970505c63252039c5a70e52142c2c5884f10ea01cc09e89cd00ea2a0a4e6c1f503de07e40be87cf0fb606ec03948758b162bda427c5a72eba1ca4285849b0b22213c01d97230986273443a8272939b34cc6e68899889213dc44bcce707e236f243ac03b0b2207d40f781f90b160254a6d91f510ca1ee49ac81bb0fba1f441718b191a8605f2427cda51446354a3e0c49b28d517ee02a80a5086a1644232cd6525ae1fb48f294db0f81015624d8271014a17942c88727097a129c260846500aa36a421385b7a3ba3732232c4b3097a1c9c2f285911b5a109c8ee8dce80ab029413887270a921794055859100aa11942db84270a6516de2c88427287e1704a2591dd1b7911960fd8da100ce111202ac7270bca11946968d530e4e00e42db8ce12d9e213402a45b78b1a162c22481a70ac60f7e42592d680ab16442c7805505060f7c2db8ea288cb109c2c884650a67477469944658b22) (ReplayFast.packedGroup 6 0x217c9df414f8c5611b488c822f040218943c4814302321d640318609004652740a7852905ea57fc33f87e912ca161469c414f85ee18943c48609004619fc4a887e912ca190c38988d6828718ac08c875900c618243c48149029e23c419286851e8a5c440a193430712183640c830882873e140a18aa0864b053c31581190eb2018c304814902a61e24312846d00461b943b091190d0a164474a8593056e0c94306875c8ec3053c0a48fd08ebb11a429447598be61d640a9943e8eb31d643158439086a553c77d97a72e0a27623acc61f0f1217cc31581190046018434f84390eb21b943f489650dea1d7421a954f293a1c6c38988d72f4e11a417a8529079244423aec6f508722efc21a97a68eb310e434f861f0be618acb858f452e22003c8e8843502a6046440497a70ea339a47c246f5a5aa1be20edc1db03b226d234ecb031d050d0e17583428d034dfc0fa465f8c4e165a32cc00d25ed18d625394928c23320c55682e3195d154e2f780950aa5016e02c805b1c3d180e093893e8bfb3c1423845b79466259a2dac461288a0e3a1efc071019e0b4e244958b27ea1224a6380b31df6039c16982a308d6599403882a9145a0d8c63c82990ec219dc3b5846d1ca21be428583df11d2169444d88271e7256d40a285ad2c8e07ecab88317168116b656c833117610f7e63c8b4f1d062fd45ea933d178d02ce038824101ce16d412e85b70bf60f7c05985ac8bf7043406480bd0b2a00aa2dbc5b504ba039c18685b7021a032405e894e8b6f16d412e82cf01ce16dc3b093db091259941ef9577009e17ec054842b123117ee188824100565b9c84c89410b59177e2368b6d15a60cc45c045b78912562a2dac46d0c0659e448c80cf00e116b616782c48b1f033449a43df886e17cc3b5876108da1224b5c86f9086a10e44d692d527ea24ccabb873f2cc60b141ef8a2105f6362a2c6c4fb0a5115d639c81d689c3553c9db857f13f1136e2c785ad08d210f421c85750c561a7c26d91ef0412080c3f5806289b710fc23680230c4a187c31581191f0a1d944b2858d1aea2efc66788d7107e14a407884e08933136c35c84988b5b163c21687890b5a1be4312843f00461b7c4b886e50dea0abc58f45ad8b1e1a7c06180d5087228340118597075a18ac03185911bba238c7a2459184ca40822c7c43f067116363c480230d0a4b2416b885f1bf5162eabc96988b0f1e240318e5d00d21d94278457588be511421c846d0d02018a2b1d59300c515863b286e30c15157eb8882b88a67016422d44f9a0a226a48a844e39cca2b4482144cf897e26a225ac7f30b721e7a259c0332cd512a6068804e88cb129c254808488b3025c3f988c30bda2d7a22ac1330619112e1a488188893395c186442181e23ac220cd1891ea241344c491a487d7384c7578e471d7e178475d43df945a01c21d4c5af046d0e3680090f921fa3c3c2f090e686470c8c308826900362062187c45907c506160118932800f001c0c24275800e1f0a139c007246109c6003976283fb001ca0641fb800e50e20fcc007272907d600387e483df001c0fe41e5800e1e820f1c0071161071e00388ac80c3161cb89838d137e078c0e38061004610fc8e0842b08b6073414d82a100d209fa0f1c1c703c60df423841e380c2008c3c181e3125653920f1c6a309f1075e3c08b56838b07149dc41d180b64ee20e6c65f0c0e23920b3c2cd1461034e4e5826881832a0c16e8baa80c35b6c030802314125d5a030c061071a0464060910d0f062efc1c692d50612018c3048b5b0d3a1e7432c40c1871a0ea42f88061071a008c08c8bbf040a352c4eb8587221a0e341be81530a521e042ba81e480c301841c680c103ae052418492b7111503061c6831080c30e3401180c10412080c06994ff01320e340eb8443143e01844a940c1871a3d5c011816712ba03041c68213039a0c420b3c38d038e00640b3831101ae1da20e3c0cd071a08ac2d485872382078c52a9572833f142c0cf41bb96e212d44ef84bf1f91068628586fa820b07642fa40fd975630f416f8c1c814b2b5c5d5969d173901ee3bd88f3259d01ce543807515f5019e3038a2523d900764c0875f0039015601b80fc803b1d74240400780aa001c00e8067086a345a033c055003a019c67d81fb1a3a001c13884c12e32109c6884067803a01540338d1303f634740038271086a157c68b406780ce001c02a81fb003a34741388435084e345cb8c8d1080cf001c02a81fb003a3474138858d0b1633fc0338cd3086a109c68b8d1109661c9cb908d1510c2112444981a70ac5019e02a801d000e13447758d1b03f634742138d112e425cac432401d8872001e02a81fb04e2001c00e8d0b1b6a354c03387ed2489019e8f2842d2e42369200ec01d000e01cc0fd8271097a12ac2d68df51bbe359492287ed23ca0fc4b908dc300ce374200ec073020a001c01a81ef003a09c42f581fb085a0f1442387f70ec601ec6fa80a51ba101ee13881fb03a2365200ec1fb04e235940e88d6a800f01cc02a81fb04e200746858db51b62001cb8c842d1b49001e00e8ce100e636c402a8d0b000e09c425984c1094e36b469681a11b510076003807304e2007403d84bd095617f42d68cef1bbe06869dc844900b601644be407b803a01cc0fd807b1bea359402080a503e901ee00e81fb04e2)))) (q (q (ReplayFast.packedGroup 6 0x10e47c98f971ed23e24020822d1f2a07dc142923f049908b67c480cd1c462d8c7bd826d099d07de34b81f6844f03347b44223886e0464135843b1ed23e2468c89a883ef385c2168f8c828709ac0a18f8900763e5c7ca8f69049a0fbc3f88f8b24560a6cbc0920f1f1906ae81c805f0852114c76f8f9307ca1bac2528f8e82873e5c21384351f1a3e4c08c826b0bc23da2066cf8905060fec4d48f9107e23e2c052c6070936577427b830f090901ee03d83a7014a499c5d540a5819a01ec1d3878d014a01c40a18b9d11465f44bad87e9040608b4175836306960b5c11e8b9f054641ca0a1c07b074e2b5c0ae807b074e5814bad95b7072a01ec1d38baf15ae088c052877b0b360334b8288a3047a08c44e0818d211e0da4531889b0ffa03f607b81e4819b04642858bbe814b02945d68469014a033403d8bad02324d7c5df850b1eba35c2066d60500f503160f287e6814b0e9c03dc02300ee11b4bd988f709c2046412882cd2236142c11381f701fa01ec60f8bad066a0294ac496552b690296111846d0566029411e8061045655cc06287971882247c48e8ba9180e1d3c61940a588da491c6208377166901ee03b846d03ee03f4113911b2f66094408c814305be01ec1058523174e252c44f881d0356531c06697c301490336066823d044e01dc23681f701fa050c88d807b0416252c44d8827113e21fc16f8523174e057c81d850b11ee0a8c5cf903f06ca06345d183450ea656920d5c0cd047a089c03b846d03ee03f40a1894b113a1f6c44d882705be23dc15184e1015606aca988b9f0c864cec9a88baf0a925bf20d5c07708da01c4aac807b0416050c16f81f701fa033411e97b31f5a03245d7859113b21dba066c0772f6623dc16681192b1102964ec9409173901ee03d814305be01dc23681f701fa089cbd988f7059a0464ab994c7047a4ac45cf97c313b2029203dc22700ee11b40fb80fd0286252c44e87db0156033411e807b0ab20e6ca40414380ee56e45d082272236142c03882230ef646f444f87d1028606ac5fd93c506ba01dc105859b044e446cbd988f7059a0464011852900f2031c9b4823c86bb2e84113911b0a4641fc60c41ab97424f9c1134143844e088c88d850b237a226c4138ba100ee23dc151811913c20a3c14689d9047a050c6b984e92c8e156c6058ec32f8610f4a63414380ee5ecc23689d90dca01c49e28ba113c208f4140828d11ee0a8c08c84e11f0a3bc4380835d298e381c0a1949d2f8638f41758c0b03560d1a1aed55911ea0f0a113c07708da2bb456b82df15f101ee09e855900f507de2358076828701c4734834f014e0e4439c844481831624173407780ee07dcab7802300e203044ad86a88183197c88c4077a23201dc53f956f0f12008c03881190182135c186879d028618942af8f8512a20bd432183c91b2d050e3c4974a818301dc53f852320760464ab7802300e203044ec855f010d0306038956f0f121fa4498807714fe0464ab780710f121fa422f85232076560c29388ed0a16008c30b83ad01822e845d78f6717561de499b40c18d4613a40608537054e28744fc83908183050c1408a0f072238f203bd56f00ee030428c80770efe08a42cd85a5113e1f441ae852f044e158a2afc7890c4a187c7c28fbb0b32190c2af4227844e2b5a297c49b02322efcab786910a5250042c581431ae10d7603b877f0452169444f87d12ade1e24011807109d20b742ab852f0cfe29dc3f48a3d075a0cd41ae8a788cff4f9c51e452f8efe08a42d282dd113e1f443898563147a089eac18c1280ef30845d08a7b0cfe30743bb82270aae168c44f87d100ee2fec9f38aec80ef29ec5d080770a32089c3bb85570b46226c443956f0f12008c03887e90e021c4c30b86250c3e0eb499b896518160f3c60d88df032214bcab68c188e2736dcab7467f88d255ba2b1cb9d05ba29da060c469018113a67eb8c2089c3003447b43a784d604649fe84e108be13849d186090ac64b743c683a724a613a413581191a963bc4b3c975d2b062efc7c28e69069e006481f8d35289240ec2fa8e2d0a463e822b1d75d00e113a623084e0806b00ec01a80411c0d1386270878d0ac613a4bae978489d31e341d58203074e158c31284e112ee09ac08c84e90d0a4b7cb88975d0ea117667018e328ac71e3425444e184d604643c684a90d464ff2254d3db2bdd1216a2484f700361bcc6bf432588e251142b1430b87120b020a7c225043e2bb20a1c1430046053c2e785c117bd053e01181430f12053c2e385bd12a9053e242814e858f526414d416785365264150414f8672050e31581190eb2018c304846d0046053c88c86f1064a1a1423680230c5604643ac80630c1218943c487e912ca053c88c86f1028601840b3879d0e360bd46cb84db009d059e315846d029e4464378802310be1e243f4814302321d640318609293a333c16b86432a6213820a7c14f028618ac08c875900c61824185869f04ca0b1c15584a902cd0b1e3c486e50c4a182431582d7199e22cc163414f8c4a18ac08c875900c6008c0308201029e0c2ca4e8f4b0dca18943c4860900461fa445989650e360b1e26d8389058d0c2e3128789028618ac08c875900c6182401186851e8a0ab41c4830b0bb1053e31581190eb2018c304846d00464464378814f064b1a147a297111f0a) (ReplayFast.packedGroup 6 0x362416b8b7506060f740f584df2dc90c0eafd820d04020904088955901922472149d11b046301ec012820d040209043798071045a362422440258c12019413e8025016a083410092df0f2a1a14091823104d205ac181807b0cd60c6430482410d4e117c1494319888a4364a354303855601ea012c065024609f4118860904d205ac012862d2ef6092c9a08da2804b080413e977b041a0c0c024811100ca048c118860904d205ac18c807b099e4c5c03d80490be217043c388a30b2e0554b1d8529004a49542b38ea0863309f44fe430380ca048c13e8609048200ac31685f12f4201ea118d77b25aa01341188bbe84fb0a5c315826b00ca0834100860904820c0c9db92d52c4610c413e8e3b1cde17b412483190fea382c42288f9049a39e213ec297060618249db92d524ca0904100820d00ca0a5c13e84318bf6044213ec43100ca048c315860906064edc96a827d0a02096c0b6450189f614942fe8ea084fb0a5c3048303276e4b5418c8cab04d60194091862b2c4617b412487f311861fd4422850b026a05642808a47156a09f4559825b0a4a05b2280c5ed25aa132c26a8faf11f218d48654319824601941068201048201243ca802b06322c54257443184820804106806502460a5c3048303276e4b5407a80fb195601d4024843d0056027c218849b1d421b2c27d8b20886309040918065009200ac18c8b1515e10c66120812300ca01240158303018603c2181c31921fe0c6418182971cfe0fec86a431986060a5c1358319086113fea238da28863182480090cd1eca13fc4db89a88633019409182970606090418c802b00921404304851309fe26dc29786b1086114be86583fb1ce910c64f284311c75144e14b8da286330c0c14b8065041a080418c87952046072a18cc303052e09ac18c85019c163c1c1fd8f0e8633023427494d50bda0c6412381a70fea4cac3db8845093627cc1e28e6e89d338ec800843187f63fe2181c29704d6048c03282410be6013477597330056126c26c808d087213a41818e3b1dca400c7ff80fb005e02c435887af0f6a479446186352a2216cc80394a708623ff2274d0091cfe591478b803328b50c0e09185ed04921fcc46186cd287a1aac35890a106420c1418144e19fde11c2267c6090d0a59e448c44b18a4a1ada232c697204d07ce0208fde83d300fc01e95bc803b159400e41a983d207c40f98075020206a40be434ba5aa17cc188830d048a11941a582fb1266165a252d2570c09121624a86ef28c5119623280710b2d119696a830d048a0c4437986f1078610e42f987670d7e119403d85b7090a4744009939110311216242893527b60e42242d2dd202d119637983c30be6011c237848907ae14d440c43c38c5601ec2f980230d3e1a9c2cb843712ee2594313876525aa10e41d6c2c50e360c321d3c78112010e065998513167504e6165807a815b00dc09c80ac86d3520c04b435d88ca468c2608fc4868b006c93d43259106078a187c22b1335058e0b190a885171884530855d14bd095e4e789d1185508c6b8595fb1fa908b66c88596844f3bc47284223a6820a620d5c043059505a6022860282870aecb28413f831a07bc415834482430e5c1c98395188503367558268816b02d43728e5c816b02d4312861f0c561a142368fbb0d6a35b41569118816b1e244a292c8814b1414280816924e501562138439086e00c401d80551e2a43ac01b8435220606c4a3787b70fea22948034055886a00c421c803b0bca015478890e9006e18c480192211fb61fb434b91e52202536c223800a80ab015478580a50f6e1fd44528ffc814b06c401b84c1016a00242fc8ffc80ab1c9c2f291eb117e23043db87f7114a01547724077a3f22d7c0904031806239fc21b910b007610d48828bcf201201dc13582850d064422018d009007600c421a9105014a442421c85f31e2e06c421390ed28de1ee4460843722162f3c2f0923504d6095c77140a5886a441401d85e3051601de21390ed08720e9478b403b819a00ec21a8f888077033401d843b1f2d00ee066803b087a3b4201dc649007601dc05281431c45029601d822680ef00ec7ca83fd0356388a01dc03b0bce0efc06680770d2211b4315869f0d4e10a47c680951f0648d472180fb116e126c71191e51d6652cc29588d12bb901de03b8e2300760efc066854907e20fec7c58f91027e10a47c680a524c220f442391e50f72536c223832501ea537a03bc07706c6179c066848916b209ac14b8f7b1ed223fc4d484290fda1fd43f88f8d23ca1edc915809511f60e0411894b3144e558c10c86991f2212dc39940778446388c1168b0100ed0936782900e80ef1924055822d0446388c24480771ed21f8c4d487ed23ca08c47768f908463033480784470852536c7c640778c565d641658076845b088c711864902860462111c223044f0ff47ca4223877e089a0fbc02f15c106aebdf83ef1f1503360fb8f931ed203347ca8285045a3e244d483fd09620fbc7118f911f16088c0d58444845b3da40668f95050a07dc7688f93086e3e5c2f08230819b03347cb8437045a089c71140cd845a388c7b481f71da226240668231884e3e32116cf69045a1a0c7c48d1928f108b60fb8ed11f26088c7cb8f6904d617847c68427099e3e220d5cf6903565e0448589a883575e040d541f7887e)) (q (ReplayFast.packedGroup 6 0x1c450193f5060e05642358a3a82b301c403d8a0327ea2fec183839b15d24bdc1518659004605bc11e81590f022cdc1bb857503ae2fe43718549256230045ff851512024acc6758c0282b305bc11e815900e201ec50193f517f60c1c1cd8ae908da301c3be822125ee0a8cbc4825d004630242ad8245026a084449c8c0317f20acc15a8d8f0542082c314822d12ce146c35d823f05f64374373889f08e630049f2887f10f2131440883f109dd0916038807b14060914604431f83c20c42122c16f047a01c403d8a0325ee0a8cb23824482df562c0acc07100f6280c9fa8bfb060e0e6c574846d180e1df4073802300da12242358c05120a22743ed831f026a20440ac93e50dc6578c604816f047a08ac4a4821282df156c0b7431f861a043c175807100f6280c574846d180e4fd45fd877d08d63014482889b104e01fc244830707364bdc15180e702560d4c4b0899f05661b8c5fc95e32ae23022183c07100f6280c2368c0727ea2fec3be8ae925ee0c7cadf810f00da147c997936b2b6a056409a83631e9202844a18306863f01c403d8a0308da301c9fa8bfb0efa2ba497b82a30cb2008c1b28061063e1e041108b3706c60ddc0eb83a317f21524418850d104e04f49898bff1202300a1b2c07100f6280c6048ae927ea2fec110836511b620dc3d5894b2b7d0d9603d80712f12097497b80e7140619641b18365071a08f41b58b3718110e361cd822b2ae61e5401d436580e201ec50192f701ce0d94ac4823c86cb04d41b28245af9a2fe2084cbfb05c6301a081c78f0ab6406c4e040bd848a042405e810282473b140ab812502463d22160c1a711f509fe13f838d16b20b04165863d1dce16a437886f312ce3c9418883090dea1b0478c97691e350e361c68f1c84ff01c42448a2b04fd0e362858b59052e57ec1888309008a049c4b7431980be14ca181c471083e116a149c9951c51092e14b843084831364a1f405b89aa016a0fbca93154a0cc452641cd8b5226ec2888a090c461d220b7c1f102de54a2081c91b020604aa089c1131cee05dc21b8303023105de12581131cee05dc80090cd03ee11bc87d81cd21fa40acabe83ef0fc6436c3f897812456385c87341cd831601ec0898e7702ee09ac12581f708de4334800843f1e1e10ac21d90e7039a43e20fbd0cd022639dc0bb8b6321f60fbcbe490da82ef07dc80090690316216c03d829b0482433447f87ed23a605da0fbc18b00f610ec87c826b086e43341498b228317044c73b9001031603d424480cf21f640ac78785e32116422400685b50631062e0898e770496062c21b843308764334591829321f1062e80083b7219a43f40898e77049610cc3f187f1245611240c5829721f60c6490781f68317112480083b7219a092c0898e7708661f8c3f8922b0fda479459190fd0536062c86d8d672b26439c22386312ac6536c2088f0f0aa20e320c5c24b022639dc2199001076e43343f187ed23a6062c83444498226046473b443384d640ac42d8431941a27f21dbc1131cee090413583b710b50e3621e90f8863309041804293897a43fa0e6c5531c6e0c020bbd069022639dc9d1818b2b26436a089d001039a433414990fd02ee01b46a387e30fe248ac3f691e5164610b421e811307e2439c87c829921b618c4ab194450aa2111c2084293887e05da0e6c43902ef0a4c8008f0f00da1a2c6a38177211210dcb3490cc82ef05dc87d806d039a188c08941cda00207342f690fe839b01b414981cd057a1a2c8008f0f005e527c3fa87f30f6e230c1258cdb0d56430c80090ff0d921cac51390f90866439a149c06d0526044c181c26b04810a4e87e90cd20023c3c0bb90fb00da26241f890e70226436c8059116839b4004787806d177e09ac14c81cd21fa262412090e7219a5e0468f41cd886e05dc87d806d177e18ac03889ad0d1609ac8008f0f049643342f783f12116436c0e69501211107debc090e682ef05dc87e85dd07fa0a4c86690e7087207dc78741778c9205dc912429387fa4902120c439086a109c1c64177886e43f2089c113086e43f421390e71cee05dc78789892001044e73b90cd07e20ff408990db21f61a7c2c341779cee10e486684db0227092c1f883fd21b65b4487d407789fe3d92018c24100365c2c13583bd05260c0c018803b002617cc8e88113012e17b448887250fe6230c0bb8439086a01da0bbc1330992398c0bb90a28607402421b8427086a401c7fe9003179e438a149c01b077a00ec149900909d249947fc9341289213944d98ffe8527006cb85826b048200ec14989a921a90a4e00d970b04d60ef40f484591352432c099890d213d09a61058fe88483126c009945100761154b41423184d208c40128065041a0804103860904820c3418883210256103c1c4837307165c2c98d94630c521aac35f872d06060a4c67c854300510a4e01d83030a860a4c014803d20050c0e2c4842914b90a4e2a180292006399c8824269804a019430482931b1209a2149c2930c5208c40128065041a096c492830d08f257aa149c231040218a40128065041a096c492830d0d82103c444902307923b6a118c60900ca08c43158269064200941864231804a01941188d8916e908c61498231004a0834afd820113461e044518311087233a40f042938526080445182312bf60a5c0128065041a) (q (ReplayFast.packedGroup 6 0x14740c68add01ba09d21bbc2e1037e0a8400f8817168a01d428e815d031a1d3413a869d01ee083c81d8d5e86cb5d741b28c6515322dbc6218c6d1612057403a874d18d62c2428e845d18c60374ba6872d18cd0d9662382e315110c8657e85ad1781095e88b844481d3003c00a80111b1e0204022804d0092018c4b9825705960b1418282cf01d25c2c19c40e9a43a1b9472e833912ee14a4312859708c603a218fc53d0889095e3358080843708345c84159997a0b8c64441559ce24ff2040c15501220d9403d8045054218ac19096e50102417428c81130532096c0248015001e086c23885fd09c240fc0ac82571e3e1f1210dc07b008a0a8431483650c560c84b72808120ba1464089829904b6182430b8071002a0f3c9a086e31346195c3b98b0b0aae167444f8855080a02f403a87c4810311740098015009a011403d807106ca0c84150846b0c565b9418f802d04d60134022800f24e64aec0e085e923761fb44008049002a004c09a86290d6e086c11e878b0df21cb435a823f0dbe35fc562862f094202042148dd321820a943238939056a302c1718a78863f0a8418f843b0b9e1cb4562436586ca011403d82a1053218243158071009a012400a80110c5208442cb92dd11ba03a63d280e886cb01ec02282a101220054008807b0c5601c41088cd886a71d9418283288643011403d82a10c5601c400a8011001e18a43c6975b1146080c16b8e690422164c11f85610c8a116c254431f8f1618a411f43079f9e044a180cce51f963e9c25d915e85df555443186ce806b00d4a6a8e3f005e3ba2149c41d08b509163c089bb0b2508a666a955283db041c08781e702565acc7a48321133d06760968d2b033a084a0d6c023052611c201bc2ef1dd200dc7b5419f86da3df20b7cfd5117505663c084710d1e1c3c2c989bb0ac217f494b410dac364c62084d6a505521b42063c50b0d6d03060848a76817b568c57c409188d6024402a80610e3a05641cb807b00e25e2412f825d14061964011826b249a31e405e87810b0218a445485751242165c3698e250ac2044c5938a3b0ef646f444d8435257658340e08db30d261abc0e340bd8466024602a807100f6196401184890122578ca6e86fa8123160c0eb405580f601c4bc4825f25ee039c501846d00aa2bec57c877508d62bdc04880c1013a0acc0538aeb018e122437d80bd0a4608aca3981ec818f039cab9807125ee0a8cb23823c8183056402a8afb08d602440608af30db605849fa8aed15ee08a42368af91dfa201c1e8846115dd030657b807b00e24bdc151978904ba039c01181651236031c11e964715d6363cbe6409180aa11ac57d809115ee082c2ab807b27ea2bb4114846d15f2056403892f705465e2412e80e7004611849248f372b122bbca22889f047a21fcb23932115d62bcc15982b501820804b7d80c9845a0a82060c0e7004602dc088831101923322048c05508d62bdc57d820b0aae11b457c877500f64fd4576815900e24bdc15180e70046122479b92b3113e226c43f8827021e11842da8aef0cf64c8457986e31ebe0acc77c8aeb107607ec18b957080ab11ac08680e7004601c402a807b016e5e2412e92f701220a843ca84390182338a086c055012201ec9fa815900e25e2497b8a030cb2008c100822b021a067c15982b7014e0e44507824512ce06b40b789e9088906b624d834b086a120c77e81ac848b01ec02a82a0833f04340488055045608040ff807b02b201c4bc4825f25ee280c32c8023033e08ce150807a833f01ec13580710c5208440b78435084e13342308c37288a067c20c83ea842308b49df859682df126c03d93f501ea09ac23094450772067c089960d09f2367495d8331164e28ec4f286930d320ec460a8c190d5a023c43440c18de608b43788dfa80ab01c4bc4807b00fe1224048815927ea097412892f701ce280c2368023021e02f4088816f0076043c03d807f09124fd423680c100a905be0608a3a817b2d9429186fa80ab01ec9fa8a3b0912126c09a8055017a148c2da8300817b30741108a3b02ba02f4085810f091201b407a8b6518623bf448d8fd9048a04b478987c721e50306036815d11d2204409a86fb06220c34291819b0256267a05ec06d08da30f460f8b271ed902460ac815d00f64fd4038978904ba4bdc0738a0308da008c05e8135012208ac76584430f2a1b8c06382b311fa113c0368f3722661dcc4088c3d102228ec60e8c3f181e0d9c122409180f6039c05e80712f12097497b802326560444087807100f64bdcbc4825d017a23d4038807b14064fd4105823d0046039c97b978904ba02f49958111046605bc0ff815904be1964048801302520a847758fe7072214ec11680c0812322d411e807b026a4fd407a807102ae013415086291e6e1184a2282110b1225942cb81c11b3a4aec089960d0d320ec41988a3b0122308439487d6842318a42228faf24da13ac9498331045a0bec3738c152b863062088c5950f2a246c088416f88da30f460f8c41164e146c92340bda7ea039c05e958900e20c7a05ec46b041614740ac815d00f64fd403892f705465e2412e8a0308da01b403f80bd02de08f4115899712c60d8c10890df048b3c8cb538c1c842308ac1988a3b1842306c35d93d511364f1c605416f827a00ec3a68a3a817b02f4186415980f6) (ReplayFast.packedGroup 6 0x2ac36c8c65031a07bc13a882b11d604d40d781b11f7232343ba94170e0a50c418b869304e502e606e845d18f902ce3c58c49071202cc06d80dd268631f47d883090d1e1e72059c389043e040405586d926fa31946438311032204d413a408f80ea087c624815d072e1dec28f91bd102204d47dc8c8d011e102c5bc408f83fa037407b8c7d1ef24e2c6324081871258d203bc19705e64b1a016c6e30add005e4d08f52802b005433a807b00e2000c18481271d2a21f44b7907b04ba0be200ac1cd00f5001e6c0847c8007003c00a80110886363c0408045009a01240168135000e28b4a6383050006527419b4003945a0e2c1b994c7047603d405b846701720854a4e801705320a84059865925ee0a8c15697c1054218a44b3895900ee141c3d384e32576091c3f687f50f521edc0018519165d000e6ce960d0d66394c001817705e101de29486f31029005e07390c5002e5c2c16982d8802f02e407a88ef03423dccabd92f705463ce40438e4b1abe16b40a281771ca5001e0408045009a0124003801700ee183a012c1bf102e062c560401780920114040800f002200546c780e9000e1b640128443009a004c09a8017060a0dfc1c589c3037e487400f881715821474047816b040a59e493d82c50546062c146904f28d6351a0c5c17102ee2d145a882e314a505de2ae893882e3299c5e082e3179105ae49b852902871e2c491408f8b7a171c1338326802f1b6416589c3002e16f437682670d1a050c30a4017acf2023cbae8eb9002d023ead58660804b001c0748081008a0134024808f02d6023c0038045009a0c14043949d004a11f20b5c9c3059619c4043814393fa086c77d408f80920114003860f0102013403bd03b20464e8c0b5921d2bfe050c66e86710595001e074800f002a00442218081008a0124009975d0db2001c0b8807720761874371872d046e11c407993a307c222ec150862904fa249410981a506ae122c2cb850480ef0124040804501d21b640038077009a023c8e285fd0b4e072a047c049009a0114040800f0db2001c03b8f3f066e06dc25e964480ef0204007804501d205c415680490db2001c00a80110886363c026802d00ee15240bb808f07163774445408fac461524bae8a5903ea39bc86390bf07ee0af486882a7011d05de2a4903b0dc61cb40c58177284254fc7b7953d0aba2aca0c5c2ad2eba142c27b8ea105d101de040804501d2012436c8007009a00b403b962320761cb478b910508e210ec2148447221647d48764077801e0054008844301d2020402480450db2001c0b88d8f009a00b40fb818b049a1cb404380770b4e3eba126c5fd1f5d062e156975d20761cb4126818b09ee0b947ff84ab05d3205c6a28299054218a47e142e5aed23c348788471087610a422390f523ea4392126d53f096e2aca0fbc00f008a0cdc024808101d21b6400380150022110c6c7804d005a04d48678ff91e0e2fac91087ed0fea1fcc3f888710f6e230c40682e905ca1df40fb903b0e5a09340bb953f15363dba126c4e509ee432cb3886b10e3a1624295800308fd07de73790c707ea09340c54171801e011419b8049010203a4bae86d9000e00540088d8f009a00b4162902302e2588c0fb839f24ca17ac91087f50f6e0cca19bc26b02a90cce1998e0b184a396a199c5eb07e23c24845908683ef07d47fc8f071cde42145f58283211507d625e881704d606de4d4926482e3591421d91c51e7e12f4a3c9264811f2b044b386ab1b7e4992003c00f008a03a4040975d002a004422181bf1b1e012409a8365011e0e8400382dd05c6576c69182a10c4618a40b881f506622db40db8c6083eb2b4c0db8b3c800f0e84bae81bf151a07d400f8a3f149e28e415086230c5205c4528855d000e1a4c41041f5aeba06fc198833514ca295c15086230c5205c454b81b78aba2084397893882e30e2c1d8408f826a0114040800f002a00446c7844301d25d741b28121037e0134024802d02e22a345458a4314b62a9c199815d031a19041728299054218a4407880b0f6e1fbc12381b703ee3ba40c680b1290e023c7f681f5055a3f0c414933b155107de521851d07e207dc777966f28925aa20fbc18d1516290c058808f04e2229c44291bd263e07dc3968aa2836f147413a8e07011e02c20b8c135008a020400780150022363c22180e92eba0d940df804d009205c46918b1b1702313c28e8075031a09d407b83a31c1d05c6007804501d20204bae8011002a363c026802d05c205c45d98aff066e31241508075104a14741db417185c204d40228081001e00540088d8f088603a4bae8365037e0134024802d06ee0e34314833b02e22de403a815d031a0f040be82750f9e037407b87db18fa06dc49e8b5c8783003c00a80111b1e05c4040975d0a2e147c642872d19110ceebae836506ee0cec28c851d0a1e2c643968b1686775d740df833a87630b2c21d86c686770b841d8807501f60cec41287f3048e3bbcb378ee9289227c476b43b18c2e0b841d8833b104a0ede3f982471c8e38fc8378e4f0b4e12ac2fe94491c890ec6170975d02ba05f43e687d30fa2219c3df8857113e1014203940b079e0f041d18b7f08ba2ddc06e974d25d604045bd88fb0a4a4aea1d1c15d02fa1f3c3ed818d04ea03dc0dc84bd1c350e360df970b003e205c5a293a300ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53cc26485c10b8a08740ce4239821e554a10ecf6300ae10d48d78051023209ac08393b9015b0e940424057a0d608748af805104aa4ee40428731235e02247b187a70fc61fd4422826d22fe10a48af87e30fea21143db87ed043a3d8c1d787a70472465c126956511f602b41f7805723620a5c840426d84365594a55849b28da468a12ac21d1ec6457c028821b01ea12248d88119020e043c03f92110fea1edc1f7917f049a3b7c22985c70b9a384427e424d84da3d8a10ed20300a3014402f805d22fe4204126808504aa10e43d3821c84ab41ac12a915f084e09340428f6304de06c4767919684df10d48d74255849a021401e805d2102017c8bf801b0bde1cc48d7910b2ace1fb43fa91d323ca211430c8313062a09541e28085093612b48d196270d825dd41ee852b232e51c484e424d80ba4204885826f049a457c020805f22fe18043d380510db909366f2821ba0be46a410d8f6300720934244827104e61e9c8af91bb07da1fd48bf884500be55949dc830084e70934213800b2bf60c640c542719602093612680f520be086c7b191b124221fd43db91a907f2457c213826d944e465a126d1b123520fe41f9915f119e45fa10dd1a9043646c4085961900be0fcc8bf421b8912586402f917f0872086c8d4421d807a09b44e9421b87da457a10ac5e91c710846006902283530f8c1f285c9068903261ba82f3110246e41a8402d819200b207bd32b0006009a016caf901ee08f40168c3d24ce307c6038023066206a4616813d0a3a00ec7e989912656218c00194c3091e1f3c620802b0fb604942b88e2118725a1c1c341a9805a30f40d4872d186506a60168c3d24ce307c19885170a4e044a07bc0f7005a4ae207bca85180e00b461e8af902ba499c60f833100c231043bc857b185a03dc0d482510422083c6199409103e1f5489c4211805a30f49338c1f00f601c401180750a3a044c973822d043506a614c807a81ef00b461e857b185a499c60f8c0715f20cc4110807b00e2008c51580f720ca0b640758957035208440c583068353110403d40f780da2be46038251077a083c61990371fc500b6016823d2e0a0932064c07b00e220e2016c02d01222a12016caf90a3e09cc016855b0a9e31040648c38805b03dc1b1802d2eb6307a016c39b005903de10e807b00e2167c44f889d1142229c3e887db0f7e06a40de80f704e20852139cc2d049a5d6c9fa970506c62a1457c89af0479093660f802d00f601c457c8331042b20e460340c980e2008c3868245074d00b62cd80c9042a30b4139823d0a9e156c61c8c41012200b4126427380c231042a68c3900c231042cd807b01222a14126900d180e262c57c424da076138210ac5590aae085411e40c98192147c57c40c9a8ae01ec1b1821b01921a5460340c981922be208fc31d138a047c27940c9a8ae4acc44f87d10226086c03d80710046304c03680c884370e64b438c1100c20d9c620421580c231020fec52703e900b6291802c83ef07dc5e98bef05c629ba0fbc01d17a229b41718be8838f1ac42f28a01246a19f445b81c710e21b5c23d41f58dca507a0f8cf4909f651aa0e8ce151c9107363d18442838b114c22241c3805609744b7407786e601da05ec091017906e63af8322836f003c82941b391ae4eba0d7c00f0f2503f62eb80fc806f372c01b4197808212ca0c5c0471d490076290801c83030efc3a3417f9696127a0bec0470365054e3c08b5481fb170427340c589723532047c08f038a03140228ec4818b023c18284cb029a054c062837f06e64ee402e838f0232482401185270de2188c11b89790eda1b0c38881a4818b132c0478305004604649dc805d071e18ac2f884970de2188c39b83d50d863d62047c197011e05fc0be408f808a4ee402e8119071e18ac2f883d70c2e016c02f920903a2065c15f863d0546008c0c5813500da142c32483092eb61bcc4b3862303421afc36082fb0cde19dc16d93a3035e218c177852910de08bc3b68187011e031407e8181160a0b8c57f418185fe1d5a07ecb3105c62c5a062ca49148a0bfc51f408f82420c24175862b0c2e01b4047827f018a06043be80fd1d42128c97340fd85c61df41988a91151a2a5c5b38a8e818b31740db82212cbe03143e680fd1529023e090808f18ba06dc11080c5188e0cc44e340c59d42031455a80dd194906de64b8c810a963242047c08f1d420e6c0c0c1810c22324c62895f11551060656587750d36231c4628855104e10141a38c6307a2319a047c26b011e06043e988571192101c34d89a9073a1dd471a8c98811f0e6c0478a8c835f18ac80b4197a05e065a0d0c22d1bba165a0cbd499032e008c08c838f0be23b843a24197a772017402f801902a6008c02281970a521c841ad84850611065e0a4805d023200640308023045e1dc40e1830b08d2125c14d418b89ae40d20bfd2090d0a0b3c9d187670ed6008c022838f08e217c44a08689026e40b20beca2b277105ae9d886ed0dd215a2080c77f1c0a04f42ac821d26d203ec44f889d0fa21f6c0bf81f1037103a6179837306b102e609d92d281670d34572408f811e322403a821f189205741cb8101016603a405c92a08203087c3de87bb0fa205f409a840b01732de405c81e5031a063c632955b190d03a60478c8900ea087c624815d072e02cc5bc80b90202) (ReplayFast.packedGroup 6 0x1ad4122929682071c140c693492f6e3de4b23889b113a26644ce8bff0c96193415288270fb6234c36a8803282e19e417688aa82030404645975d185904060818101027a0072080c02d02025d746454101821a0e6459581011a450436011810d0f020e2c08f410d81922cac0868cb51716040c55a8cc122860622086c6e3021a33043c095e307162844311824c821b1c74086872d1979043666080c90ede2e2a064cb2b00c23304b828c8b0ef2040c55a8075027a00740648cbd120a147c44f87d118263164616900d021a14a408940c982065c14645813d003a2ad403a806119821de401184b1196a145c0af813b019231cc1b392e7021a00b209dc15f0a2e040cb828c8b156a01d40308cc10ef2089462c8d2324764b9c1e896e306ce32949c58c72820700b411d802d02061754660410382d6052c0818cb9005a033c64587030ef22cac11080f5145a2bd41b18b8b11b6063c2aa883710662e3c34387df10b2234c09d81bd04da4c1a0a5c103197200b46458b2b01ea04345c5826f0295040e0168b2b191608840c18b8b02d606a466081771a46068c639846b020632f20bbc18302ee06a62ea802c82d711ac0b54183805a06642b9975082ef11acbd2816b997a147c595414b88d632f209ec2dd1569047e59b80bf2a4504767f98184821b0e14691838519162cac080c023066a0074909938f2c1e0ab44b340e98702147c50940e58992038e27b81a881a3294c538855b14e902e621b80b8817f1c2c3848967126102e6215843b00f6008c331867112b202fc068874b01724e8a068c4710232031c1088936818f5af432c40bf8f16257c37e820313fa2e4205cc8bb268235748fe40b38c521bea040c6c1031501deb9f8222803b00b45728077177a057407480e316a2020405c8a73043e00745f1970517ae576c46d88370f561aec5f980c701022b9405c877901664b9a03bc01d17c602040728bf30aae57440718b512e0a1b945eb807700322f2448486492b3e034405f902081cb03a40718b5101ca0404372878b01721bdc5ac80b30afe3a22080c081003a2f8c2a885c317dd03a60718b51010203a45eb8367179201dc00e810d2ba20402086c08101d22f5c1b38bc901c63f845a8410195ca2ef40ae80e92bb602045eb83671792038c5a880e5003a02e453993c10f9a206c43d835926860aa41af811f121e083481187650a122fa2074c0e316a2039493540e38102038c1b5975d17ad038e00e8be315ca02e453980e901c626bc5f940e981ca007418881a701d22f24001965906b103a60408ae5003a2f8c5eb8779034e4cac431855d027a1434aed80032041039604080b914e62b9410f801d17c60d8c016837f07120dcc5eb8b5117921de409e855d031a1c140bb89f50a1a0a8c3ec95db25ba1b945ee80dd03f102065fb826501022f5c5fb806116a22b9400e8be3017229cc0728bf32ba24ac40808bc9175a05acaed40e597ee33145d64081ac0a2fda00ec01d17ae5d74016401d805a00745a88585010100760728bf7003a2fcc3b780e9100a2f22074c399005a03a4aed401d821a00745f485210af2080437196fb2a5a275c12a96d4803b043400e866d0a9213942938f750ce601ea086c10d17ae08d4a08410d817200745fb83990af62d442aa81f7017229cc112839908ba2f7406e8ae50166060c0fe95da803b043400e8b50821b15dc03d808181ae020200ec07b1362038c5eb8bf706d61de424d8393017229cc10c897f003a2fbc0c78703021a0ecc0e481bd0fb2221c983964d08ba2f7406e81c7023a1a02086cbef0aee038c5eb80b914e602ac22e8bdd021a2fa42908ae502323c7c19684730f161b8c0529702821b13940a5401d8aee02e4539801d08ba2fa45ee810d029740ec1e880fb02323a9a086c45d17ba00745f480b914e61fec57240e3ad9600b205cc0b917ae00b41bf80b92e822f5a05cc14b00f6038c5a8821d1cd608841cc80f517ee11ac5f9810d0ab62704923889d2bb61f6c1378bef03462f24808891313ea12742f280b884df270444e88d30fb6226c443855b06d61de411097070e06397c9789307027609b68fd8f82829708745f180e593622eb2071c21d17c6008c2c2822b00f6046406594e92aee038c072814b03bd0436285810c839b23840e6421dab9a04342cd849b17c6142c5f98529043a0e64735854904da2d44958813d179250045de95db2b59087610e8b5104db2bd45d6421d88d62fcc1cc8e6b25622eb45e489bd28022fdcaed876e821b11ac7358bf3021a147c089410d873239acaed86e528422fdc88d871d0b360e6408c826d0936147c089839b2bb604345038bc920222d440c6849d122617942ad890707b20872136c1190b360e645f195d10226576c0868a0717924ac45a84265871600b212ac38b1759093621d866e84731b7c361421da55648349594019801e0064132895280b7016c9dc421b825e305a10ac6f70dbe34da0ced74f299a50b47d2418b89ee0d14a2440ad8936530c17340838e221c541bd40578f1a44ca028c083063211c2023d05f00a2015c0c580570872085402b842700ae086c21a91af1ec6014408c9197015a4ee426b8107008d02b613580ac808f465c02b8047086a46bc0ce91a30a5a3d8c0288239023209ac1e685c51dba0b04720808506ba06c45c3419d8436014402b8239008e)) (q (ReplayFast.packedGroup 6 0x39c492865925ee1b7c064801305fa0c2418682bb029a04a481689650d6a162412b85308193003c00681cf1252000c02740a7801a0a644d682a10c52003c235846d0dca0984053408780aa003c235800d08da008c6688c9b010e0a8414c80c92cba1b941308629014f058ca4e826305ea24a4abb80170562108c05340c9801a11ac2368c9b01622e5c1b5829904a20a841ef8b390046003c0c48835106e20c440e87df104e08c40648c5f2812331c0658c7706e608b461d40cb831a4cec38382a30202408c1dc40c99f360324a4e408788d611b46688c9b01622e5c1b58b3900aa007419a81891062209c235846d167201e4235846d01622e5c007800d1cda0dcc63b933b05464bdc81183df010d03267a68c7681632bd40308054815f005ca4e40a793d602a200bd02100fe013a007c00f002e358c2e285c1086e10e421390d9009a0034abb94c7014e5a14947822b0399029e0068439298e11ac0078437084e005c86c852929ba358c2de84610a623fd41f3957310c500be1ef957a802f005c0078435086e003403d8105135a075c1a54017887228b4057800d08da005c1358227005e10d421c800d01ea2e6c4ea85d909821f2c4ff86970c71005e0068435016210e4abb82a3001e00bc213843708d611b407a80a70716005c00e80c906e6032c2a084c9093e3952065cbed178a2fc4b238b4c8193032400bc439001a55dc1218435084e041407285f3002e182450240a7871614ac007802f086a10e4213843708da03d406580e5003a1a5c2dd83df014e0d3c2cb4105801a0a82065c52b001a10d4058846b01960396006800f05420c341ef86f10de61c6a065c52b2d2219742a78b52815f10e484940a78be61bcc0d1400f814e00344d68439298e55dc21a842708c202bc007801307920f2c026820b05420f7c31192730a0628142498416815f029c048800d135a10dc150829907be17cca2880bb04ba073c4dc8d8f285d029e23680e70df63bc450d402f805e032c37d402f819600bc21a8439084e10dc230846b001a039405383c7126214a402b95770542151405780f5176e1a740a285571eb646ac8c984d320ad03960658435086e054a057c60f0365029e065957b1ac6032c00693f5054210e421a800d2aee1cfca6380cb015e00bc21b8461014e0394a229788814f01ec5a28ac325ee0cc45a095ff014d03961da8cbb0e3206c424640cb886a10e42138437001a0f7c2f980c92aee26b43118a0503ae032c96a86f106961bcc1d640cb886e10d4064800d135a075c2308105001a10e4a6396fb086a03244d684272aee17cc3118a05019610dc23580e5157a2b340748acf0ab6155428b8cc281cb109c21c80af086e03d48c68f5520a21ecc2f691a8819755dc2c78eeb0e7d03261ef846d1de25e22057c437001a11b4135827b005e10dc006828f051a3b22017c0cb086e003423680c9220e3bc413b80cb08da10dc0649107001a31542f984391e2a109c875843508d603d4072802f25aa5ccc08988891b8100be07a800d086e10d421390eb08723c5473e802f015d039673e802f1dd602ba064c00d086e39f421c8f15005e10d4881842721d6442c065846108da03d430b80c90df60fdc05790e109ae03946f690f50f1a129c40b40c98c2e003421b80c8819709ac21a8439084e10dc230800d01ea39f48758f15005e041c08980af25aa441c1fb80cb053d02be04a9103221600ec0d880af0f6e1fd404b9006820f003421b8e7d07fe441c08383f521c1041e2308105a88a005a065d44521c1032688382911cf902c611594e9019608240ef40a799ba5e22051c9650d9d028602684d12ad6530a03fc003091d01f63cd9592802f122414c400d801a041c244957b05ad00362358017001a043c08c8243020e04b448d80a1014606d2006c1b5002e0034213810b014e436421a8243023201f403f830f1dba148c0f6830c814f041c08c807f08c227ec235824300fa12242948721004255ec49f8090814713242c640178122122408781070216046403f807d014e10a4006905b04d6044404680a3039204ac06480b1002e353c12489a90fe23cc4794898f1e65005e08c807f0216041c08784890936390400b89b48163043c0858119001a0444244810700fe01f405380a3039204ac04680c920b609ac07a80b10936390401b94a103d102c6244810f020e042c08c826b00fe003482d8111011a04ac03e80a7085203d405881050df502c601b80b10f721edc42388c10fea06048dd9025203a483c81340c98912416c08c826b08da03d40d3858503b2076c72981e9019236bc232902483d3122458381f10819076e08c826b021612240f481db002f07c400b41e988da03240f489a903cd07a677986971de904ae0858a2c8223043c083811900fe01f4121802b0256044418640a788c20034121844503d2029c27587110a7214fc2fb89b883d3118422280a709d600ac09686ce83cf3cc434b8f3283931184a9c861303cd071e1fd811283530c44186836d28c504363c0810c83471294316418383d23daa0bbc45d084905ae067847082970e2c0a5415f8fd23d120a5c5f12c9d04f634f80230cbe02d209dc10302b22aca081c10324ce5d7461541038206047ebae807a82070404b82878d2c3e047cbad93a106c60e0c1b68c0d020630ba08fc78d2c3e08f2086d5fb0df2) (q (ReplayFast.packedGroup 6 0x10a42d38e8d01763a12063c0411c1a23e47474041808210e474040419c7a00540578285087e3a343f187f1245610b49078e84802b38f400a8e81018e10e421b826b0271005674780e5002a10fc7468e3d1cda17bc02082810fc61fb43fa87f123ca211491580df1d0e12dc46540159c7a17bc7068015059639b442e87f5108a3a3c47c843b1d11005607280cf002a0c42067ce3d00f609ac3f187f124561fd442287ed23ca03942f780411d1a26a474784b701ba033c74340e5810e18ac26d813881bf033c06ec5b9078a1b1432a40cf801a269c74485a7087a11c470684470852536c74240cb815e0a1471e40c98bc65214ab48e0c818f10e421b8435084e38347468e890bc23a1205dc5e710ca230400940af862202dc05d8139087202bc88940bb81620a2421f9015086e444c2f78e8b1e4255a43fa87b70856447c04a89f2816f00340b340b18232003416340af887e44ac2f3843d22520efc8968ac7016248b405740b1887a10b421f9129223e525c89540afa9a24052044c46d0112029e3158097810e0ce2048c0dd1829021e32d86a50d46008c333895480f306c426085db012d01563f182472e9e00e4798402f86120c3422183908033006c0b283e8802f035c0a48d550615004e00686508023004474f8e2709763a5a008c4b91c5d003e966803a801b00342ea8090801b01540678a2d001a02c4235805506fe31e41b9802f0022029c5ec8bc112d22d12006c00d00260154008808700f2156c058846b06fe31e43cc80230ede0dcc007800d06421b9400c8163293a57fc17a83051252013c00b8fd51eb202ea03cc087016201541b98363002201e43bd802f001e00340538ac3128e2d0c23080cf168e531c482867b26b6226c0fd83310da62d0400c949d065657fc00b826712f202ea053c00d0025021e01780b1001a021c0098b52810f003404380138532003402a82a107be097497b909b0025021e1b1808700aa0dcc1bf801100f21dec01780b1001e11ac0068983028a2f2c372818d014e00640b195ff293a0bac17a830520e624a402782a31faa3d6416240a795ce142c0bc8e4d0a2a47f40bf87d6810f00bc00880b1001e11acada883b0a16153c0438e4d093e56845f840878a1611ac00682a1053203a41188fdc80f300bc0088055016211ac236801d047631e403c808706c60dcc05380b7015e2cf47308c60816f11b456985df26b502be236876f0ab61e6462340879962015203cc01108da015411d80b108d631e464f8b81032a1e6463685ff00a900be00880550162003423693f5005e01e464f8b1b17024d2444f889b103a209c04380af18da0dcc15483592b020bac17982510636313a057c7432c8e3de43249460810f4fd4011846d065e1b9400c8163293a5f0c175941918d901e6057802f002211b49fa88e9016211ac63c8055001a01e42d1883b1136209c04340af805e01549fa80b108d6003423694bb26321d9c34796a502d655da043d3f5004611b419783350dca00645698b3d02c65274be182eb162101e60178011016211b4063802f27ea11b4058805508d60dbcaad94bb00224d6c043402f8c360b7c008846d27ea23a402a800f001a00bc58e8461019e320ca6389050a3e25d444f866907a21f443248c9327ce1b8c628801901be5272017c02f05be015406780b100224fd42358c7908c20034a6380af0192192445c846d11d2168c44f87ff10aa1f4432680b70196039403c8b0881cb02c423593f518f201541b8801080f34fd403c954720fe147c4ba9369080e0f3c105947907720a54625825123e1032e058846b18f2168c44f8855001a2b2428f96ff00f24dac203815b1b32130c73f402f85be01549fa80110162003423080cf298e00bc057cb7d0ab6155c5648b7704163ecc4ba83d116f500be02a80cf08c20b7c008846d27ea23a4058846b18f2168c44d80c90c921a4c01780551172209c00694c7002211b49fa88e904d602c400792f705460aac6f080af0642591c0fd9571062e2da2057d3c5015d032672c89ef0eaa19dc98793192d91031e19a8fc715a5021e2368ad3167a1dbc58d401180aa08ec230808708d6004464e8775163202c45bf80c917aa003463f867b0196192430d80790d36231c4628855104e24b464780e50d3a031c73d40e5a80248747a68c6a819711ac00889f701920154007800d01961a74372801902c60ca417a892901bf02ec00b40cb88d6004458c80c917aa032c00680791cf9032e043846b002231fc33d8b19193a02c45bf80c917aa31e402a800d01ea033c45c94c70c360de463580cb04a25e241ef82788197063403c8c7f01ca1f7c417886d01961c1c1e7944508a2100c70480df2711039641593112675032e3ef87d50e0e41fc64483b9191d004623580c90022032c5fa4011819202c423580cb169e00440c48831104e20d440e883706d60e4c064846b01ce2b8c0588b4f18f201540728bbb02ba04141758b611b562f1c0c681ef005e4cca082cae3063650641288735178d0396064846b12f602c45a78055001a1b9400c81632f8652746d58343178d0046064846b019625ec02a800f001a1a74372801902c6527417a8929002e00440178fd481970b7c04340c980aa00344d6829901920804106806517ce34fa064c00d05320974009c055001a0a841ef89ad0c4618a4058800f08d6) (ReplayFast.packedGroup 6 0x499c003c0b5000e021c02b886b0c7a018a02bc007010e01fc03d829b268202e437d8057077628a40ed82a104c641da05cc07b0542023c37d40b5816a021c05f82450d1e06ca05ac07b000f008403f80b5000e408c03e96628143068cb598212800f02d405086f10de618dc0f7879d000e408c15e81a0816b55ec050829b04be09740f8893100fe0eec8118239057a0a840b483108143021c37d81b30be2028412593a28143028404381b32bf602d412e8fcd25ba0af401240b58532028604380b8812f06cc076828c80ff021c7bf81b280cb02dc1884063a5ba06ca01ac8af0e2e3eda017c4270e9606ca010c03500c6047c00f811900f6008481e826f0df655ec493801d005e0c2418882eb026a000c093816f1faa3a5449f82a3055a0aa403281711f62518c40c81210b8209843c593ad049a01fc79e853080ff1c147bb8097002a04fc0b980f901a100be0318021124e007401a811f003e01ec81e826f2af624c41b18373071205c404b81bf031a01fc16b82a32676591c41587df0e0e205c6fb802e80ff018c00e807b01de13c43c58969005d00d6031811f003e01ec010903d04de1becabd89310eb609e416a82d90212007415180db041a03bc0b88efb072a1c1401283630712025c0df813f2c8e05749d6852517750096184807f06210086031807b004200940018127060a00d474a967b058500d60108025060a01ec03182ab055201fc0db82051f61009603d802508ee01ecbae8021004a4b7421c80a100c600d2050c0630f161cb40508527102e125479340a18d6a57ec0af82d4806b05ac03d402fad82042a012c06300f65d74188838b04de0d8c20586d900420bac0df801f006a1824b3c82c512320a8c0dc8025014202d416e8c6d0e0a0d0441587df17025d740c68707020204dc4b4802e816b058c087870506820cd49e440a180c60b8416f80e5028a591ca0c818d005e20ac09b87df0e0e205a012c07b2eba06fc031801d004a025a01ac07b08165d740df811900c60c441c5826f06c61b640108e51003a025c01282a3058a5af416a402580f65d740318171031a1c1400f82eb068220ac41387df1062591c3838817004a05fc08588db0a4e07d4113402580f65d74031801d05c62f5429381f528c615aa010c30d00f6172c012830904f60e2408c843900065d74031801f006a008400d8129029a408440b8155087a3a848278075044d00d696e800300c63a5405a8156804b01ec36c80032eba018c06482c52b3e00d415182ab055a002c2f992d503d257ec35a8dd9004a25bc30480a104723eda012c135003605340aa80248193000c09a85f12d7a27f45c8896f02320b5472881df029a0a8c0124035823201ec16282a32b3e1b6400181352eba018c01a93a31ca200940a6896f016b0734afd403580f60b14155959f0db2000cbae85910069025e0c082e3168900d645d970b123200d4431849b012e068c29392bb09c6072c4868281044e26a47fb409791765c2c304806301a63aac04b80c904fd025e2cb84d5063d018e03d80870f1225dc26d80970c4a04f434f8a0d016a1bc41e1859703f2018c0f681f305561c6cbe7959f061a000c2c88275019907ce04382c500f5002e005879b0d05065e7db80e1052505661668924820f0564083418383e6065c0c1402f84ca0844bd5400d801a08a2011c023005d0a7e0068dba8147008c051405b801a016a09dc00d0275034600680d0821b008c08640bf804602fa041c02301050a5600684208387008c0e141a180460682047c00d011d014600680508523003482e424580460912060c00d018105c60068170804b0034012419f801a067a147c00d06a906b600681ac851b0034181428b801a2c2a11fc023047d08b6011822c851300342fe427f801a138213ec00d1d6109ee006951e83a700340e94277804615d213ac00d075109ce01185b680e700340394271801a29aa0ebc02303ad06fe00681be84df003456040f1801a03c2136c02320c1099e0068d8484cb003455f4263801a233a130c02305b5095600689e284a3008c4dd424d801a23b2121c00d0a6908ee0119048846f008c4ca42358046363a115c00d1dfd089e0068640844b0034145422380460d82110c02314b9087e00687c4843b00349cd4211801a2e320cdc0230335082e0118cf08413003454641fd801a54620fdc023199907e60118d5883ef0034a4c401f801a007a0f8c02312f107be011896683db008c4b241e9804625620efc02312ad076e00696e481c3008c07041cd801a405a0e4c00d241106d601186568117003404540d9801a03620d9c00d08e1068e0068236832b00345234189801a293a015c023005506060068a5282ff00345344177801a2a1a0b3c00d147905960068a7a82c7003454e415b801a29e20a2c00d153104e60068a9e825b0034520412b801a2912088c00d14a1043e0068aa6821700345384107801a2aca082c00d150103d60068a4c81d3003452440e7801a28fa072c00d14b5037e0068a3881bb003452140cf801a292a065c4c7031503262b2895e817718fc0bb40af804625648368292808300349dc401581763a0400a84371d19005600a80af0bba02ec74080411c1a1a5c71e92110fe248ac91a84271d09031e34b8652817738f400a80cb077e01047068015015e03243fa87f7108a448c0638e890876)))) (q (q (ReplayFast.packedGroup 6 0x6c00196852656055c2ca80a301760b3406b8031044a1a845cc8ea100ea01bc41182e3014e15740d740d79f463ebc09880dd1732413c12482270fda5da440088132275026e03a820880370a6412e956b04d60c347a384951db62b5420780a3058a076c04d8031003633f40ba8170805740ec21f842b0532097431181f10c52270c13580d72cc60b44185802b061a3d1c24a8ad5041600c406c40d784d6068407e86b9057a0e2406c82250062035c35080fb1a6103667d7813101b203760ed820900ea27b206ccb99142e3bdc39140d7844a00c425e86a1094e3caa018c22502020b8c319402b8006055c09288768037063400d8299054200c401540cf800e15b410240bf8432085c00f40b582020b8c5bc40ab817e190c0f68a7c814b07140b9409f8f3a09ca045d1491d3a456c7d3873b22bd0186024970501b2027c14a80570116446c3c695fb01661ad4323823e803f02d4067801f032a035c030847308ea03a422e86e30a4a0294107406181ae0334088814501ba01840df812b016a033c0b380df031e0dac0a9929b0c9222343f0882d037a02ac45c82130259035e0a280bd01ea001c03081bf0256037c091964902221e64096401f803e03d400380e70222051403081bf02ce037cb2480d6803f05140b38577189a149c101801f0df6174c09e4145aeba059a095c0b5019e018406f854f0aaa03d4066811081cf26c40b340b582ce02d408880cd000e1c340a240b5836e03d422e85670f16008405a85250b62240c1008203124a26ac2de8629288a0a7205ac1b701ea499c06e83930f1605f422e812b0cf6159c3ba80e920760f440ee81d50c2e484c07386db016a078c382955b025902d60b086db07a2220c436932109ea11342858473081202d42d841d582fa06dc07a845d025619ec3ba81d50d3507760be867b0a56018406f88cd118a21b4413844d0812343497e933b025907560db80f508ba04ac1e8856700c2037c0ea855d0e4e065462681ff0406121c492862922f907560db80f508ba04ac1e8926701ba0e4c2b391770c4618a40f681d5032a31340ff8203090e24920eac3d102fa19ec3ba850f22de165c8bd81850e3e583c07393210db60c920dbc0610456037caad80d792d204b2030c1d500c2059c088838901ae58cc0ca81dd096206da0eec167000e55aa0eac38502cd06de38e8167036e03a43c5845d02560f4406b857f045e126c1c489e726fa517c06787f908ea44520dbc0dd06ce059c096934302ce035c1b181dc82a705f43ba80dd02a6037c4ee8191025a3f8405e415386d6063c4ee414b83aa0c2209ec6291249046601d90d30986442a082cf551e660fec70c40cd8afa04840668673019a1cdc038813c819b04143c2837d0cda11740a580cd0cda04143c2810d0a4a0882066d2cb019a04140eb81191ca206da0a5c38b04fa4cac4d240cd83ae052c3c287410e1e28543c2837d021a4afc2d780cc82971e141228201041a16c4b7e8153257e54bc385870f0cda09b40a58d3505ad091637283290f0a1d041a98105142a589c0eb92cb0cda1ec40c6422987b61372113d7e122890416082813684431d0435e87b0813b3554bcf403d8e4e00f41b485b91d45026604e80c3013212ba109d419208227d2108d2dd02e508162228177883605ca053c17705c6044203fc0a700fd020e0538082827f029c09f402f814e00ba08fc0a7023d07e6053829e8203029c080413b814e04ea00ec0a7003901460538050805b029c01641f7814e0a4205ec0a70179030605380c083eb029c14741ad814e06b204bc0a7012d041e053810683e7029c14541db814e09a20e6c0a7051106e605384a8836f029c13841b3814e31520d7c0a71725066605389fc831b029c40b401f814e007a0c4c0a703b5060605381cc82ff029c316417d814e06220bbc0a7167904e60538c6f02720b8c63d4173814e06ca0b8ce311c923adc22c8ec682df07b42a1842f044105ae08186fa814f029c010416982ee056c1b3816481c7126c55b80e31a02130c558416388524322044c08916c60a7a058c0b102c600e403ecb591ff22fac14b906304d601f44b590c68163058c01c90d102d2434c7fc82852dde02c401d944f2acd05a67fc80210536434414296ef087e10ec2158f07219e432447d81b103ee00ea0b1c15f0071034639380d082bf002c006403982be39bc6a88e3b1cfe058c70580390c92057c7378435084e31d4a3e8e7282c7057c21c8e6e81a31304068415f82be39f421d8e3b1cfe5a3473c415f9c7651e40af8e79097a39fa0afc43d077e382c71d80211cde179c13595c113521fb43fa87f123ca21149158e7f11f212dc73c81130852169c0098e7282ab188c37086fc81074c0c0cc8573083609fc2a083bb010505163c095ce827f3f94080413d8f0215f4122874082470e2c09041038242048c24d813d00425374081413d82420e2c0384123804204841c58383000e075c56d858303b504860108781166e02fca91411f8a4a06ca043c087129900d61b9803480cf28d4033410f810e125a085c0571ec1006e00d81ae8213021c51b410584a22612023c0471d99040e39e827681db05d4143404b809605f2072c04720a9036e022812281a741ec03d40d18bd24b5c25a9300819330dc70e40b998320b8c08240b583fe150203fc103182d018e24a8b0680af) (ReplayFast.packedGroup 6 0x1144f980fb000a024c000901f034e2cfc37f810b04ea3b6a022c07d1da5002630480210f4e276c3f8922b0fda4794013804f0b4e10a40b9800902661b040658031846e18a40cb401da1a63e9c799817513e600140a340138f4e276c01b87f124561fd43db8027054200740f38013215a00c44738085018e3e92018c03122b5004e3d389db0fe248ac3f691e5008a169c214915b002644f201bc7a700f6009c74e87f124561fb48f285a7085200da045c0271352588c1fe8d192bba020c884408782f659da041c6c1019501f679a803d1e5d01ee0138e0f1d3a389c74f80d11d3101662e8864f0986461a025cd290c9e130c8d140098b4e05cc22387a7004e016401b8079009605d4004849b136a288c8a088d9226d01e6783801321910166013915f21a63e9c7998e9d227e05d404a841311b214ac7c3914880ab009c4d4849b01c6096402c8ab6808f009c4d4849b1c5a3fac27b8ab12b2a3402022c03100aa1fc491587ed23ca011c0228f070852169c51190c8808b009c02a87ed23ca1fc49158031008e17dc02785a702e6011402cc1330d823e1c7f5823701c213dc7cc4045804e23bc02a87ed23ca1fc49158429006e01144da8a2322823e7439d9136808f23bc24d84c70aee0114783801302c501164778027085205cc22380370096002607680090236105489b40379c1e004c7494031804e2ff48af90d31f4e3ccc74e808b02ea13dc09986c11bd201e47f580cf0ace455a017c1a30b29009e01380310082017402c807105b1009e018804100ba0e3c0108017006e057c02080590392090c02286290f161cb401786b7004e57ec35a823f00f6218c24c8b1321ee257a01bc031008201740fc4031806200dc0064031808e00c401b820f1bee3fac9338f27028641ac03689a915e2305c5ff83310161011e018803704860c441868373008d01ee2b385ab034a267a035c30d008f55ec3c58143103100c601b816b006e00c40368021071e484c108805b2eb6011c0b9405b805a093405e81f303ee030428f91bd2a8e226c198882706220a8c1b195e50722302c0b980832626306a023c0f30d1e0724734836d057216fc3c680af0b2500c601b8267006e1bec2858037000e003416282cb06e60e3c167805d20d60674121802106c60a8cacf963b02160c3449882eb04b60b341ee844b0ee6013402384450f6205dc4d48101006242b2023c00720d601b42a48429039a16241e78547030e016c2028401289e26a402384c32ed23f1202dcc7910a2214c42b88270fb6228419f85a102722dcc09d8707161d0136067852302da0282025ced300263e7201bc0890016117401b8fb503e900de01080890e5a0c343c5824300161254793947900fa01342d3804305ee01bc01080890f16090c005830d0e5a1254793947900fa01342d3804324ce0bdc10486ab02020a5c205804b006e399c171808522b23cd40d88b7880871bc41888243052e002c0f786370c7e111402181d307ae4c6a026c78b2bf61ad42e987e9263601ba025c04308ee3fc201ac29703f100be3c581550ba602cc7db81f106e600d415782c903fe10f44af401984d60082005c00b003200a614c80208033013401793410be618240359783040e05bc02d8019062200bc9a0806b23fa17ccbc1838900d25a2430495fb127e08c439689a30f1a1b8c0da83c90052162402584170136076a035c05b00320c3409986c1263617cc12d819880b700bc9a086e3288a17cc0cc860900320c3418895fb134606d43c6825b204603ccaf2843928c6078421a8eac805f17cc0cc8019086a10dc0eb804d00b60c34188802f0f22506caf4895f040612ba02dc04d086e17cc0cc843900b60b12033c01f283e1b94114813e80b700bca0f86df02b1013621b85f3033210d40eb84390c1200641a5830d058a0d2405582cf0b2d00662f9804d00320662026d2d500ce57ec775804d029a016a033c1b300160a6200cceeb0be65ccc120804d25aa002c30486b52bf604340339445003201dc7c08069201a5e0c4d186e30e5a12040e792dd05665564103820104621e342768cf5043e283c0644067a5aa57ec033804d024e016e02d81ac80cf17cc96a86b52e6608e40f7806700b605ca033c41d0e95016e2f997331dd611740338241189a080402682030016053403d805b130e01ac12e817e80f73bac2f98241189a080c0ff8427087202a496a878b056e08fa02dc2351dd5008e11b845a802f005c038807b0006021c011805b01e209f4aac81490385008e04386f30045021e00b80b700f5016e00b809d017a01ec00192d500b6077c07780eb2d0a010411a818901ee413c03a821f1d41016e038807b095e0b640438445045a49b2011c01700e201ec00180230292077c0ec81c301a61994306402380b6005c119801709aa218c001965b0bea0274038807b0b4e040c1168022813b005c03d800300c2499cb829605016e5a1496a86f32abe0eac1008203011e13542c48e1f0c4618a40bb823a811f001c222926d0421005ebae8021011e0a640018017011e008415092d50532000c13a801b000e05cc04e80f31c81027612e8003029a027411a408f811e55ac02080db00ba4e8c0c0407f80ea087a037c12f00fd00aea2389310c15006e06692670f16149429385af0b4e0a8401586f10c4618a481d89c304d655ac14c87a704ba)) (q (ReplayFast.packedGroup 6 0x7c032806d001a01741b98045006201040238a29268213dc00395dd007a006200dd75d003600dc0058011004a00d4024802e804b006c00895fb1f9a012c14c825d0049012e00382cb002206ac21695fb00a1006e01b800b000600d4024801b005d01263968076806b1e2c01b862900160a5c22e893b03de07a411f960f026e1cb42858017000a040410482e318923214af88c7c80070e240d1803504220a6412e838905760b341558049000608d472040498532002c0278edb061900de0328363001e0dcc1c482a1048600340e4805d04ce01040238007058a0a8cabd82cd10720c340fd86fb05d600dc285804d020e040410480b505c641cc63240478542003c02e8041048601aa022c01f02260fe405840398072071c011403d8d2e0402007c29b00410006000800e806f0004583403380024992018c00119bd00be00092ba804f00047fd402380023fe200fc001200900760008ffe8033000480340158002391a004c001201100160008063061900060108001087e0012000c00100120c24000830d000a02640fe400980020c2400280d5004e0a8414c8609003e000415d9023003210b431495fb0d6a191c7db85d3047205cc0948022800b002400e801f0be2001c3c5823f0c76174c01382990c12499c00594d504d6091c3f68801019a00041848109000a07c435b801507220cf41274009804e0a640048069003a007c00594d504d6091c3f691e5000a0004a228309061a111c12b81d9002a3a7470794db08523a4a00ac001061a000c002826b004e0052004c00924ce033400c801d0016009c00f82990c12000418480030382138c017825d0c521e2c35b819b047e0e4415a8222805f007400580030f4e009c14c82c52ad60b3401785ab0aee3902017c01d0016007c001802729aa09ac12387f311861fd44228005015a0f140e88e9f13263a5a004c173003200041848009000601c404b80f3207e070c0cf85948013009c0b980190532042c16280032ad61d2c22b802f1aa900160048005000e0334000801d061217c408490228013007c002801d2bf6001c3c586b50fd2174c01382990c12015c00581cb03e200a2002c009004e0a840058019002e0014000819320460c240a582bb0439002600480270542002c002829900d2095c019826b048e1fd43db8019002e10a408280fb144e44fc1fd918c8013009c150800b0032005c0e08005803e00240028019026a00040138031003a0a6403b80692046511490e83090546095488b803724ce5814b82836d014a01cc11e8549017e24e4575807502b500de019826b2bea1fc491587ed23ca17a401b83fb0052044a01bc02908ba01e2018c01f00120014019826b2bea1fb48e980190002009c27181cb0062096c014926700c20734bad836d011d00c601b83fb07e255340189078806f412c1fa9075218e429c0298031862a094a004c00900020c22004c38906fe0064002803304d657d43fa88450bd2009c00f803100920aec14c90230396096c12e80c3087a08d405680dd078a0022018c01f07120dfc00c8005004e0a6400182c50062096c12e82cf059a3f340e782350b2a068c0138299003211742d59445015a072c07d82088063000c0138299006609acafa87f311861fd442285e900020b3c0e7812909420f1479a943d1e05007e00b801980020c3200ac9a90936530c6764009806646ec3f6880104f610b48468ea30e4e4504409909480030084000800580160072000c021000a0004013829904be0024314801880130004bad80270532096ca3180011f620c4400f8011004e04842e980151df2283c0b48f3d00ea3cdc0048e96802b009c00a8c3b005301fc05e401f824e000400880032bf6073a00ec0270541006617d8fb7030a0ad45da935480270474372827302a1004600b83108013009c76097691d69000618280110002004c00489a9087a06ea009c0270022004c0108019017a369c9d081a88033004401380130042000415d837313864b74a31843d02e607ac0334013810e00e474b81791c4d0046010801300020044002843d0032499c6cd8172803301c412d822d28c6360c3d88188802700840008477004e4b7400d81728023009c0144009804e0a0c1408038800300040048007004e008415082990c121ad4afd85d30f161cb43f48dc500ee072c02b800703e22f3410d40098002002400c87a7004e060c8dd80210fea0a643db8845004e013ca688011037607ac25c8301018a0fc42148133131227cc8b0808d1a4d002600c800106c61e9c013818323761fd43e48009010e007c79680fb01fe3fdc07c81051da6342478384bb007a03b40a08115022e1a02004c7a7004e060c8dd87f50f6e00e47078e9d1c4e01ec74b842902f2208c4c68e928003000400380cd004e0014087801b0041001601382a10041000600c800128f2001400483f10f4e276c3fa83fd097e126c013804f0026008414c801d010a00ec25580311f82020467e4031810a12ac2148031131201640418faa80633b640418ed4803b1edc3d6802703065654256801d011627cc07d817528a9007669883bb1e9d004e2fb80548013126c01381190096125427b8d932b2a0392002d4790936009c02780471c5a008409986c10316125414c811f0c1200c2000c0130f4e276c3fa87b7006e00743d68027009e008414c8009088a) (q (ReplayFast.packedGroup 4 0xa84002809f05ad0026121808900061e346bc82148007000c01040018002446a003c001207d0016000807080070004002802d017a000c08985170a3e07dc39680b88007000403888390182000c05e8623000a02cc10f8331000e174c3968001005a40ec60c85172be2305496e92930e95001e000800300e220e405e8029000a07dc28f80890029001600080050006005c285800b0c4618a437886f3017a01c48388007045a06d40f680c102ba0024396852703121244aee4009800207cc05e81f7139205940b495b4800b000400180170a16002c30b802d0c4618a437886f3017a01c48388007045a06d40f68b83043e0f4c0608029029e0b8c3ba815d1816306c0c8800503ee1cb429384911e4e0622002c001005a46f499b889b079e079481f809080071bec0018009053609743c5820f00560a840af80308007002490980171bee083c00182a102be0012004c2a10002484c0b58017053601b402d8210800f583c009400380de0006010801b000e002c0118001002e044c01c83ed0082017c01340018036001c00580230002044c01c83ed052e009c9d195928003001c005975d003600441b98001006601dc29280028003002c01180090bd60c3400086f3007600fc14b83c51086230c5af86cd003a1aac24284c70085001e00d800f0542) (ReplayFast.packedGroup 1 0x493380028003000cbad800306da001400180010f1a1bec4d18077000e06e2002c0031146080c00b80210012000c00b830d0f1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35463 : (runProg 6 (evenMask 217) (s35463,get4 s35463 0) p35463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h87 h88 h90 h92 h100 h102 h104 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s35463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R Z7233 u82 82) u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4622,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5346 u22 22),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u49 Z2610 49),(R Z6711 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3721,(R Z7397 u122 122),(R Z188 u76 76)⟩,⟨(R u24 Z981 24),(R Z4793 u22 22),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2110,Z5729,Z2110,Z2110⟩,⟨(R u127 Z2837 127),Z6829,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3980,(R Z7682 u92 92),(R Z375 u40 40)⟩,⟨Z1274,(R Z4984 u76 76),Z1274,Z1274⟩,⟨Z2236,(R Z6036 u82 82),Z2236,Z2236⟩,⟨Z3124,Z6944,Z3124,Z3124⟩⟩,⟨⟨Z589,Z4244,Z7803,Z589⟩,⟨(R u90 Z1538 90),Z5145,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2390,Z6312,Z2390,Z2390⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7067 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7252 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4674,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),(R Z5372 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7572 u92 92),(R u65 Z232 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4852,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2139,Z5817,Z2139,Z2139⟩,⟨Z2896,Z6848,Z2896,Z2896⟩⟩,⟨⟨Z429,Z4048,Z7723,Z429⟩,⟨Z1381,(R Z5030 u76 76),Z1381,Z1381⟩,⟨Z2269,(R Z6099 u122 122),Z2269,Z2269⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),(R Z4290 u22 22),(R Z7841 u122 122),(R u79 Z659 79)⟩,⟨(R u24 Z1624 24),(R Z5197 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2477,Z6535,Z2477,Z2477⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7271 u82 82) u122 122),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),(R Z5416 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3817,(R Z7634 u92 92),(R u102 Z282 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4902,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2155,Z5851,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6877 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4108 u76 76),(R Z7747 u122 122),(R Z482 u26 26)⟩,⟨Z1469,Z5060,Z1469,Z1469⟩,⟨Z2343,Z6163,Z2343,Z2343⟩,⟨(R Z3224 u122 122),Z7010,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z697,Z4442,Z697,Z697⟩,⟨(R u36 Z1726 36),Z5247,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2527 113),Z6584,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R Z7331 u122 122),(R u65 Z126 65)⟩,⟨Z951,Z4767,Z951,Z951⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5651,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2788,Z6791,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R Z7658 u92 92),(R u15 Z318 15)⟩,⟨(R u24 Z1201 24),(R Z4931 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2187 u122 122),Z5991,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6900 u122 122),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,Z7771,(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R Z5083 u22 22),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2370 u38 38),(R Z6215 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),(R Z7035 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,Z4496,Z720,Z720⟩,⟨Z1808,Z5294,Z1808,Z1808⟩,⟨(R u49 Z2544 49),Z6660,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7180 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R (R (R Z7237 u82 82) u92 92) u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4630,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5351 u22 22),Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6715,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3735,(R Z7429 u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z985,Z4826,Z985,Z985⟩,⟨Z2119,Z5734,Z2119,Z2119⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6835,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z390,Z3998,(R (R Z7686 u92 92) u122 122),Z390⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R Z4991 u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2241,Z6061,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6973 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4264 u22 22),Z7808,(R u15 Z619 15)⟩,⟨(R u90 Z1543 90),Z5174,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2397,(R Z6456 u92 92),Z2397,Z2397⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7108 u92 92),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7256 u82 82) u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4690,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5398 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u124 Z2688 124),Z6739,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨Z244,Z3765,Z7592,Z244⟩,⟨(R u87 Z1051 87),Z4858,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2143,Z5828,Z2143,Z2143⟩,⟨(R Z2907 u88 88),Z6853,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4058 u22 22) u76 76),Z7727,(R u65 Z441 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5038 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6120,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3195,Z6993,Z3195,Z3195⟩⟩,⟨⟨Z676,(R Z4298 u22 22),(R Z7848 u122 122),Z676⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5203 u22 22),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u104 Z2494 104),Z6547,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3341,(R Z7136 u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7281 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4745 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1989,Z5601,Z1989,Z1989⟩,⟨Z2753,(R Z6760 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3829,(R Z7644 u92 92),(R u102 Z286 102)⟩,⟨(R Z1127 u82 82),(R Z4910 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2164,Z5859,Z2164,Z2164⟩,⟨(R (R Z2987 u26 26) u60 60),Z6881,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z491 90),Z4124,Z7757,(R u90 Z491 90)⟩,⟨Z1478,Z5066,Z1478,Z1478⟩,⟨Z2348,(R Z6171 u82 82),Z2348,Z2348⟩,⟨(R Z3228 u122 122),Z7022,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z705,Z4452,Z705,Z705⟩,⟨(R u102 Z1756 102),Z5255,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2531 113),(R Z6599 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z7163,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R Z7338 u92 92),(R u65 Z130 65)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5658,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2793 102),Z6813,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z7663 u92 92),(R u79 Z335 79)⟩,⟨(R u24 (R (R Z1205 u22 22) u23 23) 24),(R (R Z4939 u22 22) u76 76),(R u24 (R (R Z1205 u22 22) u23 23) 24),(R u24 (R (R Z1205 u22 22) u23 23) 24)⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z6907 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4188,Z7783,(R u79 Z556 79)⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨Z2377,(R Z6223 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4510,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),Z5300,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),(R Z6672 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7186 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z7243 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4648,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z5360 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),Z6722,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3745,Z7449,(R u1 Z199 1)⟩,⟨(R u24 Z989 24),Z4833,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2130,Z5740,Z2130,Z2130⟩,⟨Z2859,Z6839,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z4018,Z7693,(R Z400 u88 88)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z4999 u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2246,Z6071,Z2246,Z2246⟩,⟨(R u127 Z3162 127),(R Z6978 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4271 u22 22),Z7812,(R u15 Z634 15)⟩,⟨Z1550,Z5183,Z1550,Z1550⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7113 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7261 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),Z4712,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1956 102),(R Z5404 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2706 49),Z6744,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3773,(R Z7611 u122 122),(R (R Z270 u22 22) u38 38)⟩,⟨Z1059,Z4884,Z1059,Z1059⟩,⟨Z2147,Z5838,Z2147,Z2147⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4076 u76 76),Z7738,(R u65 Z450 65)⟩,⟨Z1400,(R Z5044 u76 76),Z1400,Z1400⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨Z3200,Z6998,Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4303 u22 22),(R Z7852 u122 122),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5235,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2503,Z6555,Z2503,Z2503⟩,⟨Z3373,Z7142,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7285 u82 82),Z88⟩,⟨Z917,(R Z4750 u76 76),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5607,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6767 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z290,Z3845,(R Z7649 u92 92),Z290⟩,⟨(R u87 Z1174 87),(R Z4917 u76 76),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2171,Z5870,Z2171,Z2171⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6889 u92 92),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z503,Z4140,Z7761,Z503⟩,⟨Z1483,Z5070,Z1483,Z1483⟩,⟨Z2354,(R (R Z6188 u82 82) u92 92),Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z7027,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,Z4468,Z710,Z710⟩,⟨(R u36 Z1770 36),Z5262,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7168,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3697,(R (R Z7342 u92 92) u122 122),(R u36 Z156 36)⟩,⟨Z973,Z4780,Z973,Z973⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5689,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2798 102),(R Z6820 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7674 u92 92),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R (R Z4945 u22 22) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,Z6016,Z2212,Z2212⟩,⟨(R u124 Z3105 124),(R Z6913 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z569,Z4208,Z7788,Z569⟩,⟨Z1530,Z5131,Z1530,Z1530⟩,⟨(R u102 Z2382 102),(R (R Z6232 u82 82) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7047 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4530,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),Z5306,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2568 113),(R Z6687 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z7198 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R (R Z7247 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4660,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R Z5367 u22 22),Z1897,Z1897⟩,⟨(R u36 Z2653 36),Z6729,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7459,(R u65 Z221 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4838,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2135,Z5746,Z2135,Z2135⟩,⟨(R u24 Z2874 24),Z6844,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,Z7702,(R u1 Z414 1)⟩,⟨Z1349,(R Z5008 u76 76),Z1349,Z1349⟩,⟨(R u36 Z2253 36),Z6088,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3166 127),Z6982,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4285 u22 22),Z7833,(R u79 Z648 79)⟩,⟨Z1606,Z5189,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6492 u92 92) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7117 u92 92) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7266 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5409 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6748 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z275,Z3811,(R Z7629 u122 122),Z275⟩,⟨Z1074,Z4890,Z1074,Z1074⟩,⟨Z2151,Z5844,Z2151,Z2151⟩,⟨(R u113 Z2952 113),(R Z6873 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z466,(R Z4096 u76 76),Z7743,Z466⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5051 u76 76),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2338,Z6152,Z2338,Z2338⟩,⟨Z3213,Z7005,Z3213,Z3213⟩⟩,⟨⟨Z693,Z4422,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5241,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6567 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z7148,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R (R Z7289 u82 82) u122 122),(R u65 Z115 65)⟩,⟨(R Z943 u23 23),Z4756,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 Z2009 104),Z5635,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2781,Z6777,Z2781,Z2781⟩⟩,⟨⟨Z294,Z3852,(R Z7654 u92 92),Z294⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4925 u76 76),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2180,(R Z5964 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3036 63),Z6895,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4162,(R Z7765 u122 122),Z512⟩,⟨(R Z1494 u95 95),(R Z5077 u22 22),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2361,(R Z6200 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3244 63),Z7031,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,Z4486,Z716,Z716⟩,⟨(R u36 Z1774 36),Z5267,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2540 113),Z6624,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z7172 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3710,Z7365,(R u36 Z161 36)⟩,⟨(R u24 Z977 24),(R Z4787 u22 22),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2105,Z5704,Z2105,Z2105⟩,⟨(R u63 Z2811 63),(R Z6825 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3886,(R Z7678 u92 92),(R u24 Z359 24)⟩,⟨(R u90 Z1267 90),(R (R Z4949 u22 22) u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2218,(R Z6028 u122 122),Z2218,Z2218⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R Z6920 u92 92),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨Z581,Z4236,Z7792,Z581⟩,⟨Z1534,Z5141,Z1534,Z1534⟩,⟨Z2386,Z6280,Z2386,Z2386⟩,⟨(R u63 Z3268 63),(R (R Z7052 u82 82) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4540,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1832 36),(R Z5340 u22 22),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2594,(R Z6699 u122 122),Z2594,Z2594⟩,⟨Z3498,(R (R Z7228 u82 82) u92 92),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R (R Z7234 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5347 u22 22),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u113 Z2621 113),(R Z6712 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3722,(R Z7422 u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z982 24),(R Z4795 u22 22),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2112,Z5731,Z2112,Z2112⟩,⟨(R u127 Z2840 127),Z6830,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z3984,(R Z7683 u92 92),Z380⟩,⟨Z1287,(R Z4987 u76 76),Z1287,Z1287⟩,⟨Z2237,Z6043,Z2237,Z2237⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4250,Z7804,Z590⟩,⟨(R u90 Z1539 90),Z5147,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2391 102),Z6412,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3292 127),Z7072,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7253 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4680,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1907 102),(R Z5393 u22 22),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u124 Z2682 124),(R Z6736 u92 92),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7573 u92 92),(R u65 Z237 65)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨Z2140,Z5819,Z2140,Z2140⟩,⟨(R u104 Z2897 104),Z6850,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u76 76),Z7724,(R u65 Z434 65)⟩,⟨Z1382,(R Z5031 u76 76),Z1382,Z1382⟩,⟨(R u124 Z2271 124),(R Z6100 u122 122),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3186,Z6990,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),(R Z4292 u22 22),(R Z7842 u122 122),(R u79 Z660 79)⟩,⟨Z1629,(R Z5200 u22 22),Z1629,Z1629⟩,⟨(R Z2478 u40 40),Z6536,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7278 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z5587,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2744 113),(R Z6756 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3823,(R Z7638 u92 92),(R u102 Z283 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2156,Z5853,Z2156,Z2156⟩,⟨(R Z2961 u122 122),Z6878,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4112 u76 76),Z7754,(R Z483 u26 26)⟩,⟨Z1470,Z5061,Z1470,Z1470⟩,⟨Z2344,Z6164,Z2344,Z2344⟩,⟨(R Z3225 u122 122),Z7012,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z702,Z4444,Z702,Z702⟩,⟨(R u36 Z1727 36),Z5251,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2528 113),Z6587,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3403,Z7160,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R Z7333 u92 92),(R u65 Z127 65)⟩,⟨Z952,(R Z4768 u22 22),Z952,Z952⟩,⟨(R u104 Z2064 104),Z5655,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2789 102),(R Z6806 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R (R Z7659 u92 92) u122 122),(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),(R Z4933 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2188 u122 122),Z5992,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6901 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,Z7772,(R u79 Z550 79)⟩,⟨Z1500,(R Z5084 u22 22),Z1500,Z1500⟩,⟨(R Z2372 u38 38),(R Z6216 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7036 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,Z4500,Z721,Z721⟩,⟨(R Z1812 u100 100),Z5295,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),Z6667,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7183 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R Z7238 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),Z4634,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z5352 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6719 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3739,Z7442,(R (R Z193 u76 76) u100 100)⟩,⟨Z986,Z4827,Z986,Z986⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6836,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4000,(R (R Z7687 u92 92) u122 122),(R u104 Z392 104)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z4994 u76 76),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2242,Z6063,Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R Z6974 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4268 u22 22),Z7809,(R u15 Z620 15)⟩,⟨(R u90 Z1544 90),Z5175,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6460 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7109 u92 92),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7257 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4692,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5399 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u124 Z2691 124),Z6740,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z247,Z3767,(R Z7596 u122 122),Z247⟩,⟨(R u87 Z1052 87),Z4879,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2144,Z5831,Z2144,Z2144⟩,⟨Z2912,Z6854,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4059 u22 22) u76 76),Z7730,(R u65 Z446 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5039 u76 76),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2295,(R Z6124 u92 92),Z2295,Z2295⟩,⟨Z3196,Z6995,Z3196,Z3196⟩⟩,⟨⟨Z679,(R Z4300 u22 22),Z7849,Z679⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),(R Z5204 u22 22),(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u104 Z2495 104),Z6548,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3352,Z7137,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R Z7282 u82 82) u122 122),(R u65 Z68 65)⟩,⟨(R Z887 u22 22),(R Z4746 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1990,Z5602,Z1990,Z1990⟩,⟨Z2755,(R Z6761 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z287,Z3830,(R Z7646 u92 92),Z287⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4914 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2166,Z5863,Z2166,Z2166⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6882 u122 122),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z492,(R Z4126 u22 22),(R Z7758 u122 122),Z492⟩,⟨Z1480,Z5067,Z1480,Z1480⟩,⟨Z2349,(R Z6172 u82 82),Z2349,Z2349⟩,⟨(R Z3229 u122 122),Z7023,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z707,Z4456,Z707,Z707⟩,⟨(R u102 Z1757 102),Z5257,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2532 113),(R Z6600 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7165,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7339 u92 92),Z139⟩,⟨Z970,Z4777,Z970,Z970⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5659,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2795 102),(R Z6817 u122 122),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3878,(R Z7665 u92 92),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1235,(R (R Z4940 u22 22) u76 76),Z1235,Z1235⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R Z6908 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4191 u22 22),Z7785,(R u79 Z557 79)⟩,⟨Z1516,Z5120,Z1516,Z1516⟩,⟨Z2378,(R Z6227 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z7043 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5302,Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6675,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R Z7187 u82 82) u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7244 u82 82),(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4650,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1893 u38 38),(R Z5362 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),Z6726,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z7451,(R u1 Z200 1)⟩,⟨Z990,Z4834,Z990,Z990⟩,⟨Z2131,Z5742,Z2131,Z2131⟩,⟨(R u24 Z2863 24),Z6840,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z406,Z4020,Z7694,Z406⟩,⟨Z1341,(R Z5001 u76 76),Z1341,Z1341⟩,⟨(R u36 Z2247 36),Z6079,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3163 127),(R Z6979 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4272 u22 22),Z7813,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6476 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7114 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7262 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1958 102),(R Z5405 u22 22),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2707 49),Z6745,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3774,Z7620,(R (R Z271 u22 22) u38 38)⟩,⟨(R u87 Z1063 87),Z4885,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2148,Z5839,Z2148,Z2148⟩,⟨(R u49 Z2921 49),(R Z6862 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4080 u76 76),Z7739,(R u65 Z452 65)⟩,⟨Z1402,(R Z5046 u76 76),Z1402,Z1402⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4304 u22 22),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6556,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R (R Z7286 u82 82) u122 122),(R u1 Z91 1)⟩,⟨(R Z938 u23 23),Z4751,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 Z2004 104),Z5628,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6768,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3847,(R Z7650 u92 92),(R u102 Z291 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4918 u76 76),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2173,Z5955,Z2173,Z2173⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z504 90),Z4142,(R Z7762 u122 122),(R u90 Z504 90)⟩,⟨Z1490,Z5072,Z1490,Z1490⟩,⟨Z2355,(R Z6195 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7028,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z711,Z4472,Z711,Z711⟩,⟨(R u36 Z1771 36),Z5263,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2536 113),Z6616,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3436,(R Z7169 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7351,Z158⟩,⟨Z974,Z4781,Z974,Z974⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨(R u102 Z2799 102),(R Z6821 u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3882,(R Z7675 u92 92),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u90 Z1262 90),(R (R Z4946 u22 22) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2214,Z6023,Z2214,Z2214⟩,⟨(R u124 Z3114 124),(R Z6914 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z577,Z4224,Z7789,Z577⟩,⟨(R u90 Z1531 90),Z5134,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2383 102),Z6256,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z7049 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4532,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1826 36),Z5307,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2570 113),Z6691,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R (R Z7201 u82 82) u122 122),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7248 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4662,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),(R Z5368 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2666 36),(R Z6730 u122 122),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7486,(R u65 Z225 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4845,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨(R Z2880 u40 40),Z6845,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4036,Z7703,(R u1 Z415 1)⟩,⟨Z1362,(R Z5009 u76 76),Z1362,Z1362⟩,⟨Z2255,Z6091,Z2255,Z2255⟩,⟨Z3175,Z6986,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4286 u22 22),(R Z7836 u122 122),(R u79 Z656 79)⟩,⟨(R u24 Z1617 24),Z5191,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2454,Z6496,Z2454,Z2454⟩,⟨Z3322,Z7128,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7267 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5411 u22 22),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2732 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z276,Z3813,(R Z7631 u122 122),Z276⟩,⟨Z1110,Z4894,Z1110,Z1110⟩,⟨Z2152,Z5846,Z2152,Z2152⟩,⟨(R u113 Z2953 113),Z6874,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,(R Z4098 u76 76),Z7744,Z470⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z5053 u76 76),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨Z3217,Z7006,Z3217,Z3217⟩⟩,⟨⟨Z694,Z4424,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5243,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6568 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7150,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7290 u82 82),(R u65 Z116 65)⟩,⟨(R u87 Z948 87),Z4757,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2029,Z5637,Z2029,Z2029⟩,⟨(R u102 Z2782 102),(R Z6781 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z300,Z3854,(R Z7655 u92 92),Z300⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4926 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2183 u122 122),Z5972,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3037 63),Z6896,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4164,Z7766,(R u15 Z513 15)⟩,⟨(R Z1495 u95 95),(R Z5080 u22 22),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2364,(R Z6203 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7032,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,Z4490,Z717,Z717⟩,⟨Z1782,Z5288,Z1782,Z1782⟩,⟨Z2541,(R Z6627 u122 122),Z2541,Z2541⟩,⟨Z3452,(R Z7175 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R Z7376 u122 122),Z162⟩,⟨Z978,(R Z4788 u22 22),Z978,Z978⟩,⟨Z2107,Z5706,Z2107,Z2107⟩,⟨(R u63 Z2814 63),(R Z6826 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3930,(R Z7679 u92 92),(R u24 Z365 24)⟩,⟨(R u90 Z1268 90),(R (R Z4951 u22 22) u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2219,Z6031,Z2219,Z2219⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6927,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z585,Z4238,(R Z7793 u122 122),Z585⟩,⟨Z1535,Z5142,Z1535,Z1535⟩,⟨Z2387,Z6287,Z2387,Z2387⟩,⟨(R u63 Z3272 63),(R Z7056 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4544,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1833 36),(R Z5341 u22 22),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2597 49),(R Z6700 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R (R Z7229 u82 82) u92 92),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R (R Z7235 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),Z4626,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5348 u22 22),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2622 113),Z6713,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3724,(R Z7424 u92 92),(R Z190 u100 100)⟩,⟨(R u24 Z983 24),(R Z4796 u22 22),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2113,Z5732,Z2113,Z2113⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6831,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3986 u22 22),(R (R Z7684 u92 92) u122 122),(R u104 Z383 104)⟩,⟨(R u90 Z1320 90),(R Z4988 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2238,(R Z6055 u92 92),Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z6970 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4252,Z7806,Z591⟩,⟨Z1540,Z5168,Z1540,Z1540⟩,⟨(R u102 Z2392 102),(R Z6448 u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3293 127),Z7101,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R Z7254 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4682,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z5394 u22 22),Z1923,Z1923⟩,⟨(R u124 Z2684 124),Z6737,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R Z7587 u122 122),(R u65 Z238 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z4855,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2141,Z5820,Z2141,Z2141⟩,⟨(R u104 Z2899 104),Z6851,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4056 u76 76),Z7725,(R u65 Z437 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5032 u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u124 Z2274 124),(R Z6103 u82 82),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3189,(R Z6991 u122 122),Z3189,Z3189⟩⟩,⟨⟨Z669,(R Z4294 u22 22),Z7844,Z669⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R Z5201 u22 22),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R Z2479 u40 40),Z6539,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3328,Z7134,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7279 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),Z5591,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2745 113),(R Z6758 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3826,(R Z7640 u92 92),Z284⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4905 u22 22) u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2158,Z5856,Z2158,Z2158⟩,⟨Z2971,Z6879,Z2971,Z2971⟩⟩,⟨⟨(R Z484 u26 26),(R Z4120 u76 76),Z7755,(R Z484 u26 26)⟩,⟨Z1471,Z5062,Z1471,Z1471⟩,⟨Z2345,(R Z6168 u122 122),Z2345,Z2345⟩,⟨(R Z3226 u122 122),Z7014,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z703,Z4448,Z703,Z703⟩,⟨(R Z1737 u38 38),Z5253,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2529 113),Z6588,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R Z7334 u92 92),(R u65 Z128 65)⟩,⟨(R u87 Z960 87),Z4771,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u104 Z2065 104),Z5656,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2790,Z6808,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R Z7661 u92 92),(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1203 u22 22) u23 23) 24),(R Z4934 u76 76),(R u24 (R (R Z1203 u22 22) u23 23) 24),(R u24 (R (R Z1203 u22 22) u23 23) 24)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6905 u82 82) u92 92),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4180,(R Z7775 u122 122),(R u79 Z551 79)⟩,⟨Z1503,(R Z5085 u22 22),Z1503,Z1503⟩,⟨Z2375,(R Z6219 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R Z7037 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,Z4502,Z722,Z722⟩,⟨(R Z1813 u100 100),Z5297,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),Z6668,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z7184 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7240 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4636,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R Z5356 u22 22),Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6720,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3741,Z7445,Z194⟩,⟨(R u24 Z987 24),Z4831,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2122,Z5737,Z2122,Z2122⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6837,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4004,Z7688,(R u104 Z394 104)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R Z4995 u76 76),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2243,Z6064,Z2243,Z2243⟩,⟨(R u127 Z3153 127),(R Z6976 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4269 u22 22),Z7810,(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),Z5177,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6463 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7110 u92 92),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7259 u82 82),Z35⟩,⟨(R u79 Z787 79),Z4698,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5400 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2696 u100 100),Z6742,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z249,Z3769,Z7600,Z249⟩,⟨(R u87 Z1053 87),Z4882,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2145,Z5834,Z2145,Z2145⟩,⟨(R u49 Z2914 49),(R Z6855 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4060 u22 22) u76 76),(R Z7731 u122 122),(R u65 Z447 65)⟩,⟨(R Z1393 u95 95),(R Z5041 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3197,Z6996,Z3197,Z3197⟩⟩,⟨⟨Z680,(R Z4301 u22 22),(R Z7850 u122 122),Z680⟩,⟨Z1659,(R Z5205 u22 22),Z1659,Z1659⟩,⟨(R u104 Z2497 104),Z6551,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3357,Z7140,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7283 u82 82),(R u65 Z70 65)⟩,⟨(R Z888 u26 26),(R Z4747 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1998 u40 40),Z5604,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2764,(R Z6762 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z288 102),Z3831,(R Z7647 u92 92),(R u102 Z288 102)⟩,⟨(R u87 Z1167 87),(R Z4915 u76 76),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2167,Z5865,Z2167,Z2167⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6883 u122 122),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4128 u22 22),Z7759,(R u90 Z495 90)⟩,⟨Z1481,Z5068,Z1481,Z1481⟩,⟨Z2351,(R Z6176 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7025,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,Z4458,Z708,Z708⟩,⟨(R Z1762 u100 100),Z5260,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2533 113),Z6607,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z7166 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7340 u92 92),Z141⟩,⟨(R u24 Z971 24),Z4778,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5660,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2796 102),(R Z6818 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R (R Z7666 u92 92) u122 122),(R u79 Z341 79)⟩,⟨Z1248,(R (R Z4941 u22 22) u76 76),Z1248,Z1248⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u127 Z3062 127),(R Z6911 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4192 u22 22),(R Z7786 u122 122),(R Z562 u76 76)⟩,⟨(R u90 Z1527 90),Z5124,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2379 102),(R Z6228 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3258 127),(R Z7044 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4524,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1820 36),Z5303,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2550 49),Z6676,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z7192 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7245 u82 82),(R u65 Z22 65)⟩,⟨Z758,Z4652,Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z5365 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,Z6727,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3747,(R Z7452 u122 122),(R u1 Z201 1)⟩,⟨Z994,Z4835,Z994,Z994⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨(R u24 Z2866 24),Z6842,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4026,Z7699,(R u1 Z408 1)⟩,⟨Z1343,(R Z5005 u76 76),Z1343,Z1343⟩,⟨Z2249,Z6083,Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z6980 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4282 u22 22),(R Z7816 u122 122),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6487 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7115 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7263 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z794 79),Z4726,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5407 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2719 49),Z6746,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3794,(R Z7622 u122 122),(R (R Z272 u22 22) u38 38)⟩,⟨(R u87 Z1064 87),Z4886,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2149,Z5840,Z2149,Z2149⟩,⟨(R u49 Z2926 49),Z6869,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z459,(R Z4092 u76 76),(R Z7740 u122 122),Z459⟩,⟨Z1411,(R Z5047 u76 76),Z1411,Z1411⟩,⟨Z2328,Z6140,Z2328,Z2328⟩,⟨Z3211,(R Z7000 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z691,(R Z4310 u22 22),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5239,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6563,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,(R Z7144 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R Z7287 u82 82),(R u1 Z92 1)⟩,⟨(R Z940 u23 23),(R Z4752 u22 22),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u104 Z2006 104),Z5632,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6774,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3848,(R (R Z7651 u92 92) u122 122),(R u102 Z292 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z4920 u76 76),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨(R u63 Z3031 63),Z6892,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4148,Z7763,(R u90 Z505 90)⟩,⟨Z1491,(R Z5075 u22 22),Z1491,Z1491⟩,⟨Z2358,(R Z6196 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7029,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,Z4482,Z714,Z714⟩,⟨(R u36 Z1772 36),Z5264,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z7170,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3703,Z7353,(R u36 Z159 36)⟩,⟨(R u24 Z975 24),Z4783,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2084,Z5692,Z2084,Z2084⟩,⟨Z2801,(R Z6823 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z353,Z3883,(R Z7676 u92 92),Z353⟩,⟨(R u90 Z1264 90),(R (R Z4947 u22 22) u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2215,Z6024,Z2215,Z2215⟩,⟨(R u124 (R Z3118 u122 122) 124),(R Z6915 u82 82),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨Z579,Z4228,(R Z7790 u122 122),Z579⟩,⟨(R u90 Z1532 90),Z5135,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7050 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4536,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1827 36),Z5309,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2573 113),Z6695,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R (R Z7226 u82 82) u122 122),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7249 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4664,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),(R Z5369 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2669 u60 60),(R Z6731 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7488 u122 122),(R u65 Z226 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4846,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2137,Z5749,Z2137,Z2137⟩,⟨Z2886,Z6846,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z421 1),Z4038,Z7707,(R u1 Z421 1)⟩,⟨Z1364,(R Z5011 u76 76),Z1364,Z1364⟩,⟨(R u36 Z2257 36),Z6095,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3177,Z6987,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R Z4287 u22 22),Z7838,(R u79 Z657 79)⟩,⟨(R u24 Z1621 24),(R Z5195 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2475 u40 40),Z6512,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3323,Z7129,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7268 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4735 u22 22) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5412 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2733 113),(R Z6753 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3814,(R Z7632 u122 122),(R u102 Z277 102)⟩,⟨Z1111,Z4897,Z1111,Z1111⟩,⟨Z2153,Z5847,Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6875,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,(R Z4100 u76 76),Z7745,Z472⟩,⟨Z1447,(R Z5055 u76 76),Z1447,Z1447⟩,⟨Z2341,Z6156,Z2341,Z2341⟩,⟨Z3218,Z7007,Z3218,Z3218⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6571,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7151 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R (R Z7291 u82 82) u122 122),(R u65 Z117 65)⟩,⟨(R u87 Z949 87),Z4761,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5640,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2783,Z6783,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R Z7656 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R Z4929 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2185 u122 122),Z5980,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3042 u60 60),Z6897,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z518 15),Z4166,(R Z7767 u122 122),(R u15 Z518 15)⟩,⟨(R Z1496 u95 95),(R Z5081 u22 22),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2367,(R Z6204 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7033 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,Z4492,Z718,Z718⟩,⟨Z1783,Z5289,Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R Z6628 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R (R Z7176 u82 82) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z3718,Z7386,Z173⟩,⟨Z979,(R Z4791 u22 22),Z979,Z979⟩,⟨Z2108,Z5725,Z2108,Z2108⟩,⟨(R u63 Z2823 63),(R Z6827 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u24 Z367 24),Z3951,(R Z7680 u92 92),(R u24 Z367 24)⟩,⟨(R u90 Z1271 90),(R Z4979 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2224,Z6032,Z2224,Z2224⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6928,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z587,Z4240,(R Z7795 u122 122),Z587⟩,⟨Z1536,Z5143,Z1536,Z1536⟩,⟨(R u102 Z2388 102),(R Z6291 u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3273 63),Z7064,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4550,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),(R Z5344 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2598 49),Z6703,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7230 u82 82) u92 92),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7236 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5349 u22 22),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u113 Z2623 113),(R Z6714 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3733,(R Z7425 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z984,(R Z4798 u22 22),Z984,Z984⟩,⟨Z2115,Z5733,Z2115,Z2115⟩,⟨(R u127 Z2846 127),Z6834,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z3988 u22 22),(R Z7685 u92 92),(R u104 Z386 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4990 u76 76),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2240,Z6059,Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z6972 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4262 u22 22),(R Z7807 u122 122),Z618⟩,⟨Z1541,Z5173,Z1541,Z1541⟩,⟨(R u102 Z2394 102),(R Z6455 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3294 127),(R Z7106 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7255 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4684,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5397 u22 22),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2686,Z6738,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7588,(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z4856,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2142,Z5824,Z2142,Z2142⟩,⟨(R u104 Z2902 104),Z6852,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4057 u22 22) u76 76),(R Z7726 u122 122),(R u65 Z440 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5035 u76 76),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u124 Z2280 124),Z6108,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3194,Z6992,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4296 u22 22),(R Z7845 u122 122),Z671⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),(R Z5202 u22 22),(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R (R Z1654 u88 88) u92 92) u95 95)⟩,⟨(R u104 Z2491 104),Z6540,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3333,Z7135,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7280 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4744 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1977,Z5595,Z1977,Z1977⟩,⟨Z2750,(R Z6759 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z285,Z3828,(R Z7643 u92 92),Z285⟩,⟨(R Z1126 u88 88),(R Z4909 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2163,Z5857,Z2163,Z2163⟩,⟨(R Z2986 u60 60),(R Z6880 u122 122),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z485 u26 26),Z4122,Z7756,(R Z485 u26 26)⟩,⟨Z1473,Z5065,Z1473,Z1473⟩,⟨Z2347,(R Z6169 u82 82),Z2347,Z2347⟩,⟨Z3227,(R Z7015 u122 122),Z3227,Z3227⟩⟩,⟨⟨Z704,Z4450,Z704,Z704⟩,⟨(R u102 Z1755 102),Z5254,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2530 113),Z6595,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7162 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7335 u92 92),(R u65 Z129 65)⟩,⟨(R u87 Z961 87),Z4772,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 Z2066 104),Z5657,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2791 102),Z6809,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3875,(R Z7662 u92 92),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 (R (R Z1204 u22 22) u23 23) 24),(R Z4936 u76 76),(R u24 (R (R Z1204 u22 22) u23 23) 24),(R u24 (R (R Z1204 u22 22) u23 23) 24)⟩,⟨Z2191,Z5999,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6906 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,Z7782,(R u79 Z555 79)⟩,⟨Z1504,(R Z5087 u22 22),Z1504,Z1504⟩,⟨(R u102 Z2376 102),(R Z6220 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),(R Z7038 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,Z4504,Z723,Z723⟩,⟨(R Z1814 u100 100),Z5299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6671 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R Z7185 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z7242 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4640,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1891,(R Z5359 u22 22),Z1891,Z1891⟩,⟨(R u113 Z2634 113),Z6721,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3742,Z7448,(R u1 Z195 1)⟩,⟨(R u24 Z988 24),Z4832,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2125,Z5739,Z2125,Z2125⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6838 u122 122),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4008,Z7692,(R u104 Z397 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z4998 u76 76),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u36 Z2244 36),Z6067,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3154 127),(R Z6977 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4270 u22 22),(R Z7811 u122 122),(R u15 Z622 15)⟩,⟨Z1546,Z5179,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6464 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7112 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7260 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),Z4700,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1955 102),(R Z5402 u22 22),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,Z6743,Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3771,(R Z7604 u122 122),(R Z269 u38 38)⟩,⟨Z1058,Z4883,Z1058,Z1058⟩,⟨Z2146,Z5836,Z2146,Z2146⟩,⟨(R u49 Z2917 49),Z6858,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4072 u76 76),Z7736,(R u65 Z449 65)⟩,⟨Z1399,(R Z5043 u76 76),Z1399,Z1399⟩,⟨Z2318,Z6132,Z2318,Z2318⟩,⟨Z3198,Z6997,Z3198,Z3198⟩⟩,⟨⟨Z688,(R Z4302 u22 22),(R Z7851 u122 122),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5207 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2498 104),Z6552,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3372,Z7141,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3651,(R Z7284 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4748 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2001 u40 40),Z5605,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z6763 u82 82) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z289 102),Z3842,(R Z7648 u92 92),(R u102 Z289 102)⟩,⟨(R u87 Z1168 87),(R Z4916 u76 76),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2169,Z5867,Z2169,Z2169⟩,⟨(R Z2990 u26 26),(R Z6884 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4138,Z7760,(R u90 Z502 90)⟩,⟨Z1482,Z5069,Z1482,Z1482⟩,⟨Z2352,(R Z6184 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7026 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z709,Z4460,Z709,Z709⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z6611,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,Z7167,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3688,(R Z7341 u92 92),(R u36 Z154 36)⟩,⟨Z972,Z4779,Z972,Z972⟩,⟨(R u104 Z2076 104),Z5662,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2797,(R Z6819 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3880,(R Z7673 u92 92),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1259 u26 26),(R (R Z4944 u22 22) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2211,Z6015,Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z6912 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z568,Z4204,Z7787,Z568⟩,⟨Z1528,Z5127,Z1528,Z1528⟩,⟨Z2380,(R (R Z6231 u82 82) u122 122),Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z7045 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4528,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),Z5304,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2551 49),Z6683,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7194 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7246 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4656,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z5366 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z6728,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3749,Z7457,(R u1 Z213 1)⟩,⟨Z1006,Z4837,Z1006,Z1006⟩,⟨Z2134,Z5744,Z2134,Z2134⟩,⟨(R u24 Z2872 24),Z6843,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z411 1),Z4028,Z7700,(R u1 Z411 1)⟩,⟨Z1345,(R Z5006 u76 76),Z1345,Z1345⟩,⟨(R u36 Z2251 36),Z6087,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3165 127),(R (R Z6981 u92 92) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4284 u22 22),(R Z7817 u122 122),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5187,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6488 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7116 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7264 u82 82) u122 122),(R u1 Z40 1)⟩,⟨(R Z810 u76 76),Z4728,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2727 113),(R Z6747 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3810,(R Z7626 u122 122),(R (R Z273 u22 22) u38 38)⟩,⟨(R u87 Z1065 87),Z4888,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2150,Z5843,Z2150,Z2150⟩,⟨(R u49 Z2932 49),Z6870,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,(R Z4095 u76 76),Z7742,Z463⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z5050 u76 76),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2331,Z6148,Z2331,Z2331⟩,⟨Z3212,Z7004,Z3212,Z3212⟩⟩,⟨⟨Z692,(R Z4312 u22 22),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5240,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6564,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7288 u82 82),(R u1 Z104 1)⟩,⟨Z941,Z4755,Z941,Z941⟩,⟨(R u104 Z2007 104),Z5634,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6776,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3849,(R Z7652 u92 92),(R u102 Z293 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z4921 u22 22) u76 76),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2177,(R Z5963 u82 82),Z2177,Z2177⟩,⟨(R u63 Z3035 63),Z6893,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4158,Z7764,(R Z507 u76 76)⟩,⟨Z1493,(R Z5076 u22 22),Z1493,Z1493⟩,⟨Z2360,(R Z6199 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R Z7030 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4484,Z715,Z715⟩,⟨(R u36 Z1773 36),Z5265,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2538 113),Z6623,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R Z7171 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3704,Z7357,(R u36 Z160 36)⟩,⟨(R u24 Z976 24),(R Z4786 u22 22),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2104,Z5702,Z2104,Z2104⟩,⟨Z2806,(R Z6824 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),Z3885,(R (R Z7677 u92 92) u122 122),(R u24 Z356 24)⟩,⟨(R u90 Z1265 90),(R (R Z4948 u22 22) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,(R Z6027 u122 122),Z2217,Z2217⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R (R Z6916 u82 82) u122 122),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨Z580,Z4232,Z7791,Z580⟩,⟨(R u90 Z1533 90),Z5140,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2385 102),Z6263,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3267 63),(R Z7051 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4538,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),Z5311,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6696,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3496,(R (R Z7227 u82 82) u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7251 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4672,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),(R Z5370 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u124 Z2678 124),Z6733,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7568 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4848,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2138,Z5751,Z2138,Z2138⟩,⟨(R u104 Z2891 104),(R Z6847 u122 122),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,Z7709,(R u1 Z426 1)⟩,⟨Z1366,(R Z5029 u76 76),Z1366,Z1366⟩,⟨(R u36 Z2260 36),Z6096,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3182,Z6988,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R Z4288 u22 22),(R Z7839 u122 122),(R u79 Z658 79)⟩,⟨(R u24 Z1623 24),(R Z5196 u22 22),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2476 u40 40),Z6519,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7270 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5414 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6754 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z281,Z3816,(R Z7633 u92 92),Z281⟩,⟨Z1112,Z4898,Z1112,Z1112⟩,⟨Z2154,Z5849,Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6876,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z477,(R Z4104 u76 76),Z7746,Z477⟩,⟨Z1468,(R Z5057 u22 22),Z1468,Z1468⟩,⟨Z2342,Z6161,Z2342,Z2342⟩,⟨Z3219,(R Z7008 u122 122),Z3219,Z3219⟩⟩,⟨⟨Z696,Z4440,Z696,Z696⟩,⟨Z1712,Z5246,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6580,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R (R Z7292 u82 82) u122 122),(R u65 Z118 65)⟩,⟨(R u87 Z950 87),Z4763,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5647,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2787 102),Z6789,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,(R Z7657 u92 92),(R u15 Z315 15)⟩,⟨(R u24 Z1200 24),(R Z4930 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2186 u122 122),(R Z5984 u92 92),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6899,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R Z7768 u122 122),(R u15 Z519 15)⟩,⟨(R Z1497 u95 95),(R Z5082 u22 22),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2369 u38 38),(R Z6212 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),Z7034,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z4494,Z719,Z719⟩,⟨Z1791,Z5292,Z1791,Z1791⟩,⟨(R u49 Z2543 49),Z6659,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7178 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z179,Z3719,(R Z7394 u122 122),Z179⟩,⟨Z980,(R Z4792 u22 22),Z980,Z980⟩,⟨Z2109,Z5728,Z2109,Z2109⟩,⟨(R u127 Z2834 127),(R (R Z6828 u92 92) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z370 24),(R Z3976 u76 76),(R (R Z7681 u92 92) u122 122),(R u24 Z370 24)⟩,⟨Z1273,(R Z4980 u76 76),Z1273,Z1273⟩,⟨Z2230,(R Z6035 u82 82),Z2230,Z2230⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),Z6930,(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨Z588,Z4241,(R Z7796 u122 122),Z588⟩,⟨(R u90 Z1537 90),Z5144,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u102 Z2389 102),(R Z6292 u122 122),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),Z7066,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4552,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1838 36),(R Z5345 u22 22),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2608 49),(R Z6707 u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3510,(R (R Z7232 u82 82) u92 92),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35463 ok35463)
