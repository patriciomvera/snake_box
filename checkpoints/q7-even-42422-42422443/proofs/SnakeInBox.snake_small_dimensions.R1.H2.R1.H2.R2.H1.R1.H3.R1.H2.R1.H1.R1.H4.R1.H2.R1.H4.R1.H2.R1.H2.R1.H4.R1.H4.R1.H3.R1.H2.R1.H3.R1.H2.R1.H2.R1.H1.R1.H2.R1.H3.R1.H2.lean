import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 9003056034351061729318) (lf 57349)) (node (lf 31338833174537) (lf 1135024766928781398) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174932169) (lf 9298059828740921819182) (lf 16174932169) (lf 16174932169)) (node (lf 7584194661) (lf 990866690986704904) (lf 7584194661) (lf 7584194661))) (node (node (lf 13490004103) (lf 3195235) (lf 8117459212916736180292) (lf 13490004103)) (node (lf 1466419) (lf 8855337954478412857360) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1135030259721961536) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315731) (lf 107763548586026) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220741) (lf 89620667170844) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295962) (lf 13154115652) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980598971) (lf 738671706776043540) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 100066497396790) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1117005965339246632) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845)) (node (lf 17249050849) (lf 1044925280483246116) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3547567) (lf 101160975827000) (lf 1597575)) (node (lf 129204361732267) (lf 702640709391581200) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 9150512902146787754038) (lf 6107619411) (lf 6107619411)) (node (lf 1135037413930598572) (lf 8707809033486695284744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973575) (lf 3539313) (lf 8560280149878373056580) (lf 1140973575)) (node (lf 16443138213) (lf 1008892084880736284) (lf 16443138213) (lf 16443138213)) (node (lf 12691900407449987498056) (lf 9150593976835685220424) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 107213926793256) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860077) (lf 819749693805658152) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 15570108479) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792886373586534460) (lf 7453367392674450538516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830097) (lf 1080966176089964602) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 783720897457799212) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 97865662087176) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 8117513238520078680100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 1044936275599753272) (lf 11074183301)) (node (lf 59927477723173) (lf 900799095143464976) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852466259) (lf 9150548933142830039098) (lf 7852466259) (lf 7852466259)) (node (lf 16040714415) (lf 9932832788) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 3539325) (lf 990907372917162066) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 783712101364776988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 9127583752) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077753) (lf 120959433146436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 131954482479144) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1116988373152940072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 105014366797860) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 1062930883168370708) (lf 1056879) (lf 1056879))) (node (node (lf 1351843) (lf 131952334995520) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 927836086473326636) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820840) (lf 8559955857719852957704) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 8560090982201348735014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 1044943972181000252) (lf 11208351879)) (node (lf 16040452267) (lf 819734301314039824) (lf 16040452267) (lf 16040452267)) (node (lf 7852498965) (lf 981897974504865856) (lf 7852498965) (lf 7852498965)) (node (lf 17248952557) (lf 129753378816036) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161191059) (lf 900827137522073616) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9150422815860589019164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1098983321566609416) (lf 6241869853) (lf 6241869853)) (node (lf 141303956185273) (lf 134153975529546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164998020239958036) (lf 1116987276527599660) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1026930679425286276) (lf 113254932676648) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 105015708975160) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 9002758795676143108132) (lf 1958111) (lf 1958111))) (node (node (lf 30239724216359) (lf 963883583041880142) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495254456089526340) (lf 9298122878036193493036) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7315742795) (lf 8117315064743311228936) (lf 7315742795) (lf 7315742795)) (node (lf 3522857) (lf 8117450189224807006246) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 90119) (lf 3211577) (lf 1044928579018129450) (lf 90119)) (node (lf 57728185999397) (lf 1080983770423492698) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174932113) (lf 837769590544482358) (lf 16174932113) (lf 16174932113)) (node (lf 8389500973) (lf 882780299661443080) (lf 8389500973) (lf 8389500973))) (node (node (lf 900799099506311300) (lf 3211625) (lf 7748542345840383574084) (lf 900799099506311300)) (node (lf 11289920815357025861650) (lf 9298086833846011674640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 8265069196502723313736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 127554758180906) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 927831143905607708) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 9150548916650155622428) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 13557555274) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 8117306064141126238228) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 981884785264377910) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 1080981565829988392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1062972121162809418) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281824) (lf 7748515306650433257508) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1335443) (lf 3342663) (lf 7305793459875714990136) (lf 1335443)) (node (lf 102816082649227) (lf 702640711002193936) (lf 102816082649227) (lf 102816082649227)) (node (lf 7718199315) (lf 900822184887844922) (lf 7718199315) (lf 7718199315)) (node (lf 7584211047) (lf 1062924286098604040) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3424633) (lf 9003074065242245660740) (lf 9731956875)) (node (lf 16443187349) (lf 6420241642551826022428) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357961290) (lf 9298276015816687157320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130803) (lf 13288128572) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302433935496) (lf 4295295011) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311901) (lf 927836086473162792) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 15838576735) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719085) (lf 8560172037099036901396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830161) (lf 1135014320964337722) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098123534344) (lf 819749694476828716) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 1062939679261392932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3440975) (lf 9003056044246666379320) (lf 1105927)) (node (lf 130303739125925) (lf 1116971880478474256) (lf 130303739125925) (lf 130303739125925)) (node (lf 6241804309) (lf 9150593969139103825978) (lf 6241804309) (lf 6241804309)) (node (lf 13577380161132323242088) (lf 134150351650836) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149535729000456) (lf 3441023) (lf 9003002015344788996178) (lf 149535729000456)) (node (lf 101717107957911) (lf 6863008536317934354460) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 860280996443275272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 111063962566726) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 783720904101576748) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 900819985864507432) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1062954526426628132) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 8707908119275567382548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1351717) (lf 136347495456832) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 1116987273641459756) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803303) (lf 7231862342004387381256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 990907372917112892) (lf 13356032135)) (node (lf 96218744414351) (lf 8264979093723850162192) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711205908) (lf 1135020364117164096) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2105585) (lf 101166210285606) (lf 2105585) (lf 2105585))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 963856087936139292) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 12819136548) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933496) (lf 129756465823826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990879889489084564) (lf 95668450885678) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 131948912050216) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 1044940129259290680) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 8560054952304818077732) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120682653817520134) (lf 1008919579315667022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 9150666019036560490540) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 765686709349597192) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 8560181054193896308774) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 8707854088174666743850) (lf 1106053)) (node (lf 10920940896786378440712) (lf 1080987066810892384) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16175079569) (lf 927841584031465526) (lf 16175079569) (lf 16175079569)) (node (lf 139104127639725) (lf 9002893888271801679880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3342701) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 12550824083) (lf 9298239956233342550032) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 8265105225299742343240) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028083) (lf 127555295051826) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 9298140883638609985564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778327) (lf 14093639762) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 7748380189865518874644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 102265520652346) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 1080983764853276712) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1044956072647655516) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 8707745998485074772004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3539273) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 8633913991695816810658) (lf 8264843985735028801552) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 1080966172667019322) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3539321) (lf 8707809067571555745862) (lf 11745222795)) (node (lf 134152768077972) (lf 7379472334386467536924) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733439179) (lf 9150666042126304673878) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 14764703804) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402568) (lf 109962102112296) (lf 101165808402568) (lf 101165808402568)) (node (lf 516151) (lf 1080958476085461032) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 860285395295158292) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 8560181044298291658772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813469) (lf 117658683621440) (lf 15100813469) (lf 15100813469)) (node (lf 15638012103) (lf 9297978762848117375020) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 120955406614536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 8707908128071660404772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 107758045659196) (lf 4764803079)) (node (lf 25841409253391) (lf 774698305040252944) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241853509) (lf 9298276008120105762874) (lf 6241853509) (lf 6241853509)) (node (lf 1657395039200706664) (lf 11006345252) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187977) (lf 89619861667856) (lf 1044956066809086040) (lf 1187977)) (node (lf 100617327796375) (lf 8043600157037493141532) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 882810539452432392) (lf 6510321755) (lf 6510321755)) (node (lf 113643749955258445145505848) (lf 127556637229126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 107213926957100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1135007169977434152) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 6567788577942053109796) (lf 2105567) (lf 2105567))) (node (node (lf 10773348923201055662114) (lf 138551552344128) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 981897982089117834) (lf 8043681230626878980140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803273) (lf 8560027915313891016712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 891803990382575654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 127550328864828) (lf 22541129293829)) (node (lf 16174669969) (lf 927820693310537744) (lf 16174669969) (lf 16174669969)) (node (lf 48934106488855) (lf 1117010363385823296) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332403) (lf 111061815083046) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946329107) (lf 1135014318145765392) (lf 1946329107) (lf 1946329107)) (node (lf 1515703) (lf 1116978477548437532) (lf 1515703) (lf 1515703)) (node (lf 1024093) (lf 11409285162) (lf 1024093) (lf 1024093)) (node (lf 8389615707) (lf 15838576728) (lf 8389615707) (lf 8389615707))) (node (node (lf 120957017759892) (lf 981880387217866798) (lf 120957017759892) (lf 120957017759892)) (node (lf 98531217785703672605851654) (lf 963880277192015912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 127556167467068) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 828752497295687716) (lf 8658034801) (lf 8658034801))) (node (node (lf 819750800901554310) (lf 1117005970372755534) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 963865983540789294) (lf 13893198023) (lf 13893198023)) (node (lf 16040943819) (lf 7305739390291907379208) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 8560235097389424853030) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 882803389405626418) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1135030262339436640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406352) (lf 1135007169977516086) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135039063399416036) (lf 7748542312855034740744) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3441009) (lf 990899676335767620) (lf 13624500363)) (node (lf 12416606373) (lf 85766202261532) (lf 12416606373) (lf 12416606373)) (node (lf 6510288969) (lf 8855419050058031251528) (lf 6510288969) (lf 6510288969)) (node (lf 16980582645) (lf 111063023042616) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429905047) (lf 1116982328255512604) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 9150666010240467468316) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 1826904) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 945837291111677972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 1135030259721961512) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 81372987424776) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 8560181053094384680996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 8117513249515194957880) (lf 4630814725)) (node (lf 1417261) (lf 774698303698042896) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 8265042167208377647162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040943823) (lf 9932603412) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3391869) (lf 8560280150977884684358) (lf 13892968591)) (node (lf 31339772796967) (lf 8264916049926136627228) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 9150666047623862812768) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 108864805060676) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 119857706909736) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 900815587817930792) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1099000914557960212) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 8707809040083765051412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 123151745286179) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 8855274919476792344620) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642281) (lf 666607515668217864) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 7231889380094826070054) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 1098986069003108412) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 8264916043329066860560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973254165) (lf 1080973869248479296) (lf 5973254165) (lf 5973254165)) (node (lf 16175194345) (lf 115459727441956) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 79169132453904) (lf 1099005860212703320) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 837755296893321244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761947) (lf 105012487979016) (lf 761947) (lf 761947)) (node (lf 136905775456441) (lf 13556711498) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875818004) (lf 963864889196724268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 598085) (lf 1080966172666970152) (lf 598085) (lf 598085)) (node (lf 1990819) (lf 891817741525762098) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 747687704002871332) (lf 2056383) (lf 2056383))) (node (node (lf 11611185285) (lf 1008916280780783688) (lf 11611185285) (lf 11611185285)) (node (lf 6241738821) (lf 9298059827641410191404) (lf 6241738821) (lf 6241738821)) (node (lf 1117020816129425608) (lf 747672308961034248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375401) (lf 1044926379994873894) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1098999263142838332) (lf 9740205152082650513412)) (node (lf 131953073684624) (lf 1080943082922835984) (lf 131953073684624) (lf 131953073684624)) (node (lf 103367511432038939215052822) (lf 1117012562409111616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220755) (lf 819744752848519196) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 8043681221830785957916) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 12348809272) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 134155183489116) (lf 8255135803) (lf 8255135803))) (node (node (lf 516129) (lf 1080959579020197934) (lf 516129) (lf 516129)) (node (lf 113812943986823) (lf 1117002666804314152) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241445) (lf 1004418178778546244) (lf 15638241445) (lf 15638241445)) (node (lf 8657969217) (lf 882795691481989156) (lf 8657969217) (lf 8657969217))) (node (node (lf 8486322024707295297670) (lf 1008923975214694486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 1135002771931004974) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 9002839845076273135624) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 1044926379995103270) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7231952432688632627242) (lf 90117)) (node (lf 57728185999399) (lf 1008926174237950042) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181585) (lf 9150512897748741242926) (lf 13893181585) (lf 13893181585)) (node (lf 8389533805) (lf 1044909887320457224) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731907717) (lf 3309923) (lf 8560181070686570725444) (lf 9731907717)) (node (lf 32439284424723) (lf 9150485859658302554128) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 1117024657037197376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315699) (lf 108863060230186) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 107212853215260) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155868) (lf 14966882372) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846315739) (lf 7231862348601457147924) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 107214598045750) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 1135020364117164072) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 1044943978019749958) (lf 16443547813) (lf 16443547813)) (node (lf 17249018097) (lf 1098968476816998436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3162439) (lf 990893079265771576) (lf 1204363)) (node (lf 102815948431499) (lf 6346382602065745772560) (lf 102815948431499) (lf 102815948431499)) (node (lf 7718232147) (lf 9150548930943806783542) (lf 7718232147) (lf 7718232147)) (node (lf 1135039063399366828) (lf 9002956938666584981512) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3154255887) (lf 3252619) (lf 9003002007648207601732) (lf 3154255887)) (node (lf 16443138197) (lf 1080949679992406044) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 9298167929425630068808) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 129754720993336) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 95668450738216) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860061) (lf 837764092583575592) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 15570821224) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067245805) (lf 7748515297854340235284) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346525) (lf 1116994973108994106) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 7379481350381815316524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 9002956954059747770404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 1062950674377670712) (lf 13221666949)) (node (lf 1351139265865949226) (lf 927820693310341136) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5973368853) (lf 8265123232001670463546) (lf 5973368853) (lf 5973368853)) (node (lf 8855513644349823500462) (lf 120956211920916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 149534722342920) (lf 3359103) (lf 1044950569250914386) (lf 149534722342920)) (node (lf 93696104730989123407757334) (lf 7600842270470639566876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 14966390792) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528305946681) (lf 127556503011396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 136350381572136) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1135002771930857512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 882810541331480612) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 1098959680724205588) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 131954482479168) (lf 1368227) (lf 1368227)) (node (lf 6107521035) (lf 963864884029161516) (lf 6107521035) (lf 6107521035)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 828753594928267302) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3293529) (lf 945866977925742652) (lf 13355835527)) (node (lf 11745419407) (lf 8264961079325340647440) (lf 11745419407) (lf 11745419407)) (node (lf 7852302357) (lf 1008919572671742016) (lf 7852302357) (lf 7852302357)) (node (lf 17248952557) (lf 134151425392676) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 927831143100301328) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 14093582418) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 1135001675037114412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 117653516058664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 882810542673657912) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 765702100633337892) (lf 1958079) (lf 1958079))) (node (node (lf 56628540153895) (lf 981897979403911246) (lf 56628540153895) (lf 56628540153895)) (node (lf 182525104832580) (lf 8855446056262632734764) (lf 182525104832580) (lf 182525104832580)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 8560172046994641551398) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 882798991359115306) (lf 155655)) (node (lf 57727112224777) (lf 1117012567442522202) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079625) (lf 8264979114614571089974) (lf 16175079625) (lf 16175079625)) (node (lf 110016824881924623630630956) (lf 8117450172732132589576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3309929) (lf 909834882774548548) (lf 1138699)) (node (lf 12550856883) (lf 9298122862643030704144) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 8855365006862502707272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131123) (lf 129753781469226) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237127) (lf 927848736091652124) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 8265123215508996046876) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553499295900) (lf 13556768842) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846119099) (lf 8560027921910960783380) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 1008906383028650038) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 1117010363385823272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 1044950575089516626) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 882795692824231972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7748515317645549535288) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 7600761199080276983824) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 927843783054721082) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211023) (lf 1098953083654438920) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3449251) (lf 8707773038774536716358) (lf 9731956871)) (node (lf 16443023509) (lf 6715389547731715719196) (lf 16443023509) (lf 16443023509)) (node (lf 104575551798932480008470554) (lf 9298239990318203011150) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 13556596796) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970997764232) (lf 10939269160) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723570745373) (lf 963864884028997672) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 15839518828) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719069) (lf 8707745989688981749780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 109964249595968) (lf 6510092321) (lf 6510092321)) (node (lf 12101532535098123517960) (lf 7379517379178834346028) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642343) (lf 111059801817096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 1098968476817227812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 891820483057057852) (lf 1006706695)) (node (lf 15906218149) (lf 1134986279256391696) (lf 15906218149) (lf 15906218149)) (node (lf 7852417093) (lf 9298167921729048674362) (lf 7852417093) (lf 7852417093)) (node (lf 1657386792662171752) (lf 91270471270436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956873) (lf 3473791) (lf 8707908153360427843666) (lf 9731956873)) (node (lf 101717107859607) (lf 819740898383806492) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 860285394489851912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 115462009143366) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 819749701120606252) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 963870381587218472) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1098983323445657636) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 9003056024455457079316) (lf 2105595) (lf 2105595))) (node (node (lf 24741763391493) (lf 136352529055808) (lf 24741763391493) (lf 24741763391493)) (node (lf 129206509461643) (lf 1135001672419377196) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835915977) (lf 7305649318299359805448) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 8707691956389057855526) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1044950569250865212) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 9150422809263519252496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262711091220) (lf 981902372551442496) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1990771) (lf 11140562982) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 981870486714056732) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 11006631972) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410315186360) (lf 134154512400466) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489084564) (lf 107214061174830) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 136347495432232) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 1062954527768805432) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 801730897652367396) (lf 8658067569) (lf 8658067569))) (node (node (lf 100617059360903) (lf 1080977171206242382) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 9298276000423524368428) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 801715506368626696) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 8707755006783841157158) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 882803388063383602) (lf 1138821)) (node (lf 10920940896786378424328) (lf 1080987068958376032) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131956429406408) (lf 1008906378532094006) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104396091621) (lf 7453376393276635529224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 3285391) (lf 8560235113882099269700) (lf 13624270987)) (node (lf 16308986035) (lf 774704900767809564) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114419) (lf 12348522552) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 8855446047466539712540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 14966997074) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 747678907909849108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 107214866481210) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 1117012562409111592) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1062970471157170268) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 9002893903664964468772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 8855139796094808195088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970954113218) (lf 1116994970222854202) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194343) (lf 90169885884436) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3187075) (lf 990900775847395398) (lf 13892706443)) (node (lf 1098979476094877844) (lf 7600833263271384809500) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 138003542139091) (lf 9298276023513268551766) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 15570108476) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165808386184) (lf 109964249595944) (lf 101165808386184) (lf 101165808386184)) (node (lf 516143) (lf 1116987273641295912) (lf 516143) (lf 516143)) (node (lf 17248821409) (lf 882810540257738772) (lf 17248821409) (lf 17248821409)) (node (lf 1153060609606975724) (lf 945837291514511380) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319057) (lf 117660831105088) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 837764092986343468) (lf 13490512009) (lf 13490512009)) (node (lf 62129454227497) (lf 127552476479496) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293461) (lf 9003056033251550101540) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 990899676335603772) (lf 2617368583)) (node (lf 61026049810471) (lf 7379472327789397770256) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852499033) (lf 927851479636181056) (lf 7852499033) (lf 7852499033)) (node (lf 132507192107241) (lf 107763145932836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319057) (lf 774708755769425936) (lf 1062970465587003480) (lf 1319057)) (node (lf 135801968418983) (lf 8264961085922410414108) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 891817738707189768) (lf 6510321755) (lf 6510321755)) (node (lf 113643749955257345633878072) (lf 129755660517446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 900814494413422636) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 102258876825640) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1044940128319766570) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 6789149506826970382372) (lf 2105535) (lf 2105535))) (node (node (lf 88255274378863047984037892) (lf 927851487487967304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 8265042159511796252716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 8707601867903835865096) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 945847186716327974) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 129749620555836) (lf 40134926016521)) (node (lf 16174653585) (lf 963849490866372624) (lf 16174653585) (lf 16174653585)) (node (lf 103367511432038939215151174) (lf 1135024762163740736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7718199347) (lf 115459861659686) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329093) (lf 89620666974236) (lf 1946329093) (lf 1946329093)) (node (lf 16711622839) (lf 1134992876326354972) (lf 16711622839) (lf 16711622839)) (node (lf 761885) (lf 12819251250) (lf 761885) (lf 761885)) (node (lf 8389615675) (lf 16375513176) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 981891932828155950) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 981894675969933352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 8560118002699601379364) (lf 8658034785) (lf 8658034785))) (node (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 1008901980485582894) (lf 16040714443) (lf 16040714443)) (node (lf 16040943787) (lf 828737104132898824) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 8707809049979369701414) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1044932977064869938) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 1135030264486920288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069697294480) (lf 8855337975369133785142) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 9298240007368016167084) (lf 909801897425715208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 909820593553129611) (lf 3457393) (lf 1044942872669519940) (lf 909820593553129611)) (node (lf 12416606357) (lf 900805692213231644) (lf 12416606357) (lf 12416606357)) (node (lf 8120967257) (lf 9150566955237920948296) (lf 8120967257) (lf 8120967257)) (node (lf 16712114405) (lf 115461069619256) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659209) (lf 1134996726765027356) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 14765514844) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 81369766526996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826967) (lf 981886984287633466) (lf 1826967) (lf 1826967)) (node (lf 48933166964745) (lf 1117024657037197352) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 909817290588504100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8560235107285029503032) (lf 10000343173)) (node (lf 33538124898341) (lf 819734300642836496) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 8855337977568157040698) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 9003056051943247773766) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 8855211860285916020764) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139035) (lf 9298276029010826690656) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 111063828348996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 123156241842216) (lf 3959644179) (lf 3959644179)) (node (lf 70922862567457) (lf 927837185984806952) (lf 70922862567457) (lf 70922862567457)) (node (lf 942183) (lf 860280998322323492) (lf 942183) (lf 942183)) (node (lf 1153060609204256988) (lf 9002956945263654748180) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 319523) (lf 123156241842240) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 9150422824656682041388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129453998121) (lf 7231790284410349322248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 765703202024013862) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 945864778902454332) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 9150359758868735950864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852466197) (lf 1117002666804314176) (lf 7852466197) (lf 7852466197)) (node (lf 1974511) (lf 11006574628) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 89619861864464) (lf 1099008059235991640) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7379535384781250838556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 990896930509520904) (lf 8389369947) (lf 8389369947)) (node (lf 141303956283625) (lf 120959835799626) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 981879287706239020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907571875973) (lf 1116994970222805032) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1044940128856637490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 8117315080136474017828) (lf 2023663) (lf 2023663))) (node (node (lf 15369347237) (lf 1080973874818842696) (lf 15369347237) (lf 15369347237)) (node (lf 7315480645) (lf 8265069181109560524844) (lf 7315480645) (lf 7315480645)) (node (lf 1117024664621465800) (lf 7231871349203642138632) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424553) (lf 7305793449980110340134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 1099008059235991612) (lf 9740205152083120300038)) (node (lf 131953073684624) (lf 1116971880478670864) (lf 131953073684624) (lf 131953073684624)) (node (lf 103367511432038389123694614) (lf 1135026961187029056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 837759151358033948) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 8265042150715703230492) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 1564732) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 129757942218856) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 1116988376039227438) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 1135017065582231592) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 122608700555332) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 945846087204700196) (lf 8657838145) (lf 8657838145))) (node (node (lf 31338833174565) (lf 1008923977362178134) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714383) (lf 8265042160611307880494) (lf 16040714383) (lf 16040714383)) (node (lf 9224444023324234301610) (lf 882780298319200264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 1098969576328855590) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 828755795830571050) (lf 155653)) (node (lf 57727112241161) (lf 1008926176385433690) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079631) (lf 9298086850338686091310) (lf 16175079631) (lf 16175079631)) (node (lf 68727060930605) (lf 7453367386077380771848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004101) (lf 3342691) (lf 8707755023276515573828) (lf 13490004101)) (node (lf 63225878470707) (lf 9298059812248247402512) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 1135039055815114816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 11409227818) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 900809546141335580) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 9150512887853136592924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520860) (lf 13289119814) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 927841589735833654) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 981902372551442472) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 1044946177043005514) (lf 15369543845) (lf 15369543845)) (node (lf 17249018081) (lf 7305793448880598712356) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1044936275599523896) (lf 1335435)) (node (lf 129205167038635) (lf 6715317483540607893520) (lf 129205167038635) (lf 129205167038635)) (node (lf 7718264915) (lf 9150593966940080570422) (lf 7718264915) (lf 7718264915)) (node (lf 1957999) (lf 990866690986934280) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3375481) (lf 8707908145663846449220) (lf 5301739535)) (node (lf 12416491669) (lf 1116978477548240924) (lf 12416491669) (lf 12416491669)) (node (lf 67626206978123) (lf 9150666034429723279432) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 134152767569976) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 100066497314856) (lf 12416360585) (lf 12416360585)) (node (lf 35738221912093) (lf 94562295316520) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695256) (lf 15570108511) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067245789) (lf 882786896731209748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 1116999922454822970) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 8264925065921484406828) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 9127297032) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 990882084149723172) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1098979471933505592) (lf 13221798021)) (node (lf 11611234469) (lf 1008885487810969616) (lf 11611234469) (lf 11611234469)) (node (lf 6241804357) (lf 9150566947541339553850) (lf 6241804357) (lf 6241804357)) (node (lf 1974385) (lf 127553281785876) (lf 1974385) (lf 1974385))) (node (node (lf 149535729000462) (lf 3383707) (lf 1062964968028831826) (lf 149535729000462)) (node (lf 93696104730988573316399126) (lf 8264925057125391384604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 860268901815189512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621024345) (lf 129755526299716) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14698127515) (lf 136352529055784) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 837769590141796392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 909832139095752740) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 8560280123490093989908) (lf 1007727) (lf 1007727))) (node (node (lf 1400995) (lf 136347495432227) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1008900880973955116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 6789140484234552836104) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 7231952430489609371686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 990902974870536252) (lf 11208417415)) (node (lf 16040452263) (lf 9150404794865009737744) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711205956) (lf 1080977167783411776) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1974509) (lf 93469628776486) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 927848735286345744) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 900805692213428252) (lf 35737953558569) (lf 35737953558569)) (node (lf 794717) (lf 9932890132) (lf 794717) (lf 794717)) (node (lf 9445854497302812360888) (lf 120960372670546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 819750800632234030) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 119852807749672) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 891817741928415288) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 7231889378995314442276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88859811120685952419553314) (lf 981897981551394894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 182526178721866) (lf 9150593961442522431532) (lf 182526178721866) (lf 182526178721866)) (node (lf 8255266891) (lf 8707610875103090622472) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 9002893904764476096550) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8560172049193664806954) (lf 155659)) (node (lf 57728185999369) (lf 1135026963804553306) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101141137) (lf 9297996782744185028662) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091627) (lf 8560172030501967134728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885902347) (lf 3342697) (lf 8560199085085080240196) (lf 2885902347)) (node (lf 12282388627) (lf 9150593946049359642640) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 9150512912042392404040) (lf 6510288983) (lf 6510288983)) (node (lf 8389566579) (lf 134151828045866) (lf 8389566579) (lf 8389566579))) (node (node (lf 1499287) (lf 963877533110681628) (lf 1499287) (lf 1499287)) (node (lf 138001260044443) (lf 8855419025868775440412) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 14966931530) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 9002749779680795328532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 1080963977066709046) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 1135024762163740712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1062964973599031378) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 8117450188125295378468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3457353) (lf 882806687940509752) (lf 1089541)) (node (lf 129204361715851) (lf 7895909104260166680592) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 963872580610555962) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584210991) (lf 8560280116893024223240) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3473785) (lf 945864779305205830) (lf 11745239183)) (node (lf 101167016476820) (lf 6862963500321660567580) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 14093533244) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 4496818216) (lf 101165808402580) (lf 101165808402580)) (node (lf 532543) (lf 981879282806915112) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 16376127604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224653533) (lf 9002893894868871446548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319069) (lf 113260637044800) (lf 1319069) (lf 1319069)) (node (lf 13490512069) (lf 8264961094718503436332) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 115457848393736) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490065) (lf 8560280132286187012132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 909834881834975292) (lf 1543577607)) (node (lf 129753983303844) (lf 6420241635954756255760) (lf 129753983303844) (lf 129753983303844)) (node (lf 5570600981) (lf 9150666026733141884986) (lf 5570600981) (lf 5570600981)) (node (lf 1657395039200723052) (lf 93469494558756) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956873) (lf 3506559) (lf 9003056058540317540434) (lf 9731956873)) (node (lf 135802102669479) (lf 7379517370382741323804) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 860288693024784392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 13288276038) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 837764099630121004) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1008906378532012072) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 860285396771553322) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 9003074038853966594068) (lf 2105591) (lf 2105591))) (node (node (lf 55528357437477) (lf 138546787123235) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768011) (lf 7600959372857044434988) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803301) (lf 738665111585325064) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 9002839861568947552294) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1098993765584617532) (lf 1122313)) (node (lf 11745468561) (lf 9297996761853464100880) (lf 11745468561) (lf 11745468561)) (node (lf 1761367) (lf 1008923970718318656) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262908968) (lf 1008892084880932892) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6510321693) (lf 12819152934) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410180968632) (lf 14764703832) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120957017759898) (lf 900815593925050414) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217821735768226848834) (lf 138546787123240) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 1098983324787834936) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 828752495416639524) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875364007) (lf 1080977173353726030) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 9297996778346138517550) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726091) (lf 828737102253850632) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 909818390100131878) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 945853783786094642) (lf 1204357)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 123159128375440) (lf 1080963973643763766) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104396091565) (lf 891787498916200456) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 3375473) (lf 8707809066472044118084) (lf 11476885643)) (node (lf 133602945163411) (lf 819740897712603164) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 9150548940839411433544) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549875) (lf 107764488110136) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 9150593952646429409308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 1564760) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 900827140340645946) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1080987063388209192) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1062977068226936936) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 7748524313849688014884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 891813887195267128) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 9150287701274697891856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981902380672499858) (lf 1135009369000771642) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194319) (lf 91269397528596) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3219847) (lf 1044943972181147718) (lf 11745222791)) (node (lf 134152365310100) (lf 7895981168451274506268) (lf 134152365310100) (lf 134152365310100)) (node (lf 121510733439131) (lf 9298167939321234718810) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 15838576700) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 117658683621416) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1135001672419213352) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 1004410478975811604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1843361) (lf 119857706909760) (lf 1843361) (lf 1843361)) (node (lf 15638012101) (lf 7379535393577343860780) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 129751499767816) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326229) (lf 9003074047650059616292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 1044942872669356092) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 7600833256674315042832) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241853461) (lf 963880277192015936) (lf 6241853461) (lf 6241853461)) (node (lf 16175194349) (lf 108862657576996) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 1098999263142838360) (lf 3422724115)) (node (lf 135801968418967) (lf 9150404801462079504412) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 909832137216704520) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554793) (lf 134153707094086) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 900827139401121836) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 900822184887795752) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 860288695843356722) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 747687702123823140) (lf 2056439) (lf 2056439))) (node (node (lf 10773348921001831055364) (lf 963880284506996808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 8855337969871575646252) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621465828) (lf 9002749773083725561864) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 91265371176998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 134148203937852) (lf 9740205138888510980100)) (node (lf 11678351504) (lf 981863889644290064) (lf 11678351504) (lf 11678351504)) (node (lf 103366625961301253300994070) (lf 1008926169741606976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 11140792358) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243008891726479364) (lf 774708756574732316) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 7600959364060951412764) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 11946156082) (lf 8389369885) (lf 8389369885)) (node (lf 8255332443) (lf 127558113624156) (lf 8255332443) (lf 8255332443))) (node (node (lf 270359) (lf 1008901984982138926) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 1008916274136809512) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 909834889686761540) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 8707691955289546227748) (lf 8658034753) (lf 8658034753))) (node (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197967) (lf 1080959575597252654) (lf 13893197967) (lf 13893197967)) (node (lf 16846250187) (lf 8560117987306438590472) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 9002956955159259398182) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 882806686598266936) (lf 1204359)) (node (lf 102816082665643) (lf 1135039058432458864) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429357200) (lf 9150485880549023481910) (lf 131956429357200) (lf 131956429357200)) (node (lf 1080994218402152620) (lf 945830694444744712) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 3482023) (lf 1062957271447437380) (lf 1171471)) (node (lf 16443187379) (lf 927827290380107804) (lf 16443187379) (lf 16443187379)) (node (lf 8120901705) (lf 9298140907827865796680) (lf 8120901705) (lf 8120901705)) (node (lf 16980549861) (lf 12348751928) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416376981) (lf 1135014318951071772) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 14764728412) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 1044916484390223892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 1008908582051905594) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 1135039055815114792) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 8707773020082839044132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 9002956965054864048184) (lf 11074084997)) (node (lf 59926403964965) (lf 837748699420753936) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241853523) (lf 9150485882748046737466) (lf 6241853523) (lf 6241853523)) (node (lf 16040911055) (lf 111060607123476) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3473789) (lf 945866978328461386) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 9150359765465805717532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 9298276037806919712880) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 123158389325864) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 963865983540641832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 860285396368900132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 990873288056700948) (lf 1056891) (lf 1056891))) (node (node (lf 352291) (lf 123151745310784) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9297996777246626889772) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7748299118475156291592) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 8560054953404329705510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 108857557303356) (lf 11208302727)) (node (lf 11745452199) (lf 9297933711458680799248) (lf 11745452199) (lf 11745452199)) (node (lf 7852499013) (lf 1135017065582231616) (lf 7852499013) (lf 7852499013)) (node (lf 16175177961) (lf 120957285662756) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 79169334018064) (lf 9003056064037875679324) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1044940126038065160) (lf 6241869853) (lf 6241869853)) (node (lf 141303956283577) (lf 127556905664586) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164998020239958042) (lf 1008900885470511148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125357748953282) (lf 1135009369000722472) (lf 125357748953282) (lf 125357748953282)) (node (lf 1876069) (lf 1062954527366152242) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 8560036937906308562980) (lf 2023647) (lf 2023647))) (node (node (lf 1026915284114751620) (lf 1117002671837872200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315628107) (lf 8265105209906579554348) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621449416) (lf 7453232278088559411208) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457321) (lf 7748515307749944885286) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083120300036) (lf 3539297) (lf 7453376426261984362564) (lf 9740205152083120300036)) (node (lf 16107552912) (lf 1134986279256588304) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1080987063388209216) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 878304192388087836) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 8855337961075482624028) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 778300) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 134155988795496) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 1008919572671741992) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1044942878508122180) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 90165859549220) (lf 17249050873) (lf 17249050873))) (node (node (lf 22542605918217) (lf 1080981571400237142) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 8855337970971087274030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 945830694041911304) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 8560280133385698639910) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 8560118005998136262698) (lf 286725)) (node (lf 31338833158153) (lf 1080983768276009050) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101190289) (lf 9150548926545760272430) (lf 15101190289) (lf 15101190289)) (node (lf 7584194605) (lf 7748515291257270468616) (lf 7584194605) (lf 7584194605))) (node (node (lf 13490069641) (lf 3178857) (lf 9002902928456405270596) (lf 13490069641)) (node (lf 11289920813158002606098) (lf 8043708236831480463376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951382) (lf 1135043453861691456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 120957688315946) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 900827138327379996) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 8265105201110486532124) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 13288333382) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 738671708655091732) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 963877534855512118) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1008923970718318632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041038983332) (lf 1062960575552520266) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952545) (lf 7453367401470543560740) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1098979471933276216) (lf 1597579)) (node (lf 129204227498123) (lf 6862891436130552741904) (lf 129204227498123) (lf 129204227498123)) (node (lf 6107586579) (lf 9298276005921082507318) (lf 6107586579) (lf 6107586579)) (node (lf 7584211051) (lf 1044909887320686600) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3408249) (lf 9003056050843736145988) (lf 5301985295)) (node (lf 16443187365) (lf 1134992876326158364) (lf 16443187365) (lf 16443187365)) (node (lf 51133398212635) (lf 9298239987019668127816) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 13153894460) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 102265520603176) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311917) (lf 900814488306286632) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600517664) (lf 15839256684) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067180253) (lf 8117450179329202356244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346513) (lf 1135009371618508858) (lf 4362346513) (lf 4362346513)) (node (lf 12101460469257547055112) (lf 6863008545114027376684) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 107761266884616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 1044925280483475492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882795696851320965) (lf 3408207) (lf 8707908139066776682552) (lf 882795696851320965)) (node (lf 15906218155) (lf 1080943082922639376) (lf 15906218155) (lf 15906218155)) (node (lf 7852499027) (lf 8855446063959214129210) (lf 7852499027) (lf 7852499027)) (node (lf 13577380161132323242088) (lf 129752305074196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 3408255) (lf 1098993765584666706) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 860277697908342792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66527500640313) (lf 134153572876356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 138549404860456) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 100059853537320) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1044940127917113380) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 9003001981259928535060) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 136350381572160) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 1080958476085624876) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205353373736) (lf 738665109706276872) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522847) (lf 828753596807315494) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 115454627168316) (lf 13355901063)) (node (lf 16040452239) (lf 837748699823554576) (lf 16040452239) (lf 16040452239)) (node (lf 12544200349672228290580) (lf 1117005965339246656) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1974505) (lf 97867675353126) (lf 1974505) (lf 1974505))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 14966489108) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410315284664) (lf 127557442535506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87971467575444) (lf 837765199141748782) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 123151745286184) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 909832140437930040) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 8117333094534983532580) (lf 2105473) (lf 2105473))) (node (node (lf 88859811084653856798556166) (lf 1008919577168183374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182526178721860) (lf 9298167914032467279916) (lf 182526178721860) (lf 182526178721860)) (node (lf 7181262891) (lf 9002758780282980319240) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 891803991590617126) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707746001783609655338) (lf 77978150488493595035746308)) (node (lf 10920940888539839889416) (lf 1135026965952036954) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16174882961) (lf 900819985864589366) (lf 16174882961) (lf 16174882961)) (node (lf 132507057873069) (lf 8707745983091911983112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033517067) (lf 3244397) (lf 945863679793578052) (lf 5033517067)) (node (lf 16308953267) (lf 9150666003643397701648) (lf 16308953267) (lf 16308953267)) (node (lf 5973401673) (lf 9298086864632337252424) (lf 5973401673) (lf 5973401673)) (node (lf 8389599349) (lf 107764085456946) (lf 8389599349) (lf 8389599349))) (node (node (lf 1761431) (lf 981874339434151964) (lf 1761431) (lf 1761431)) (node (lf 855786745484361882) (lf 9150566931048665137180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778331) (lf 14094426194) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 7231871355800711905300) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1135007172595253302) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 1008926169741606952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 8560172045895129923620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 8043483056850111528976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 1008908577555349562) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 8707908112678497615880) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3506553) (lf 8560235114981610897478) (lf 13892722831)) (node (lf 134152768077988) (lf 774704902110019612) (lf 134152768077988) (lf 134152768077988)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 720956) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165137297544) (lf 13086752808) (lf 101165137297544) (lf 101165137297544)) (node (lf 516155) (lf 1008900880973791272) (lf 516155) (lf 516155)) (node (lf 17248821469) (lf 16375513183) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527069) (lf 891794095985967124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 113262784528448) (lf 10805813393) (lf 10805813393)) (node (lf 110514274869385) (lf 9150404810258172526636) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 9127526408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522833) (lf 8707854084876131860516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 945863679390810172) (lf 2617319431)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 7852417045) (lf 9298239979323086733370) (lf 7852417045) (lf 7852417045)) (node (lf 1657395039200723048) (lf 101166076067876) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187983) (lf 734172510832263184) (lf 9003074072938827055186) (lf 1187983)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 105012487749640) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 120959567364166) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 94568939257900) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1080963973643681832) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 860288695306485802) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 6272640672762163413028) (lf 2105583) (lf 2105583))) (node (node (lf 10773096719422698307588) (lf 138549404860480) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173398212802) (lf 7896107278036934131756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899593) (lf 8117306057544056471560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 882796790993616934) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 120952453791804) (lf 22541129293831)) (node (lf 16174669997) (lf 900799095143661584) (lf 16174669997) (lf 16174669997)) (node (lf 48934106587207) (lf 1080981565829988416) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896947) (lf 108862791794726) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 1405189058732695592) (lf 1080949679992602652) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725987057693) (lf 12819185706) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 15570108504) (lf 2056315) (lf 2056315))) (node (node (lf 120956816408724) (lf 927848737299611694) (lf 120956816408724) (lf 120956816408724)) (node (lf 98530627489893313900199942) (lf 927851479636181032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 107764957872188) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 7231952429390097743908) (lf 8658067521) (lf 8658067521))) (node (node (lf 127005338427527) (lf 1117005968225271886) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339913230) (lf 900815587818078254) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906726059) (lf 7231952413996934955016) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 945847187119161382) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7748515314347014651954) (lf 1335429)) (node (lf 32438747504683) (lf 1117015865977405536) (lf 32438747504683) (lf 32438747504683)) (node (lf 131955221397648) (lf 1116992771199598646) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104127590573) (lf 8117459179931387346952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624369291) (lf 3408241) (lf 9002956971651933814852) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 837755296490520604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 8265123239698251857992) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028069) (lf 108863999754296) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 9298167905236374257692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 778328) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 882786895388966932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 927843788759089210) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 1117015860944044072) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1099005865245966440) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 891802892078989348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 945857082723811384) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 9297861653864642740240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 7896107285733515526202) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194287) (lf 101165002326036) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3375485) (lf 1062958370959065158) (lf 13892706439)) (node (lf 134152767963284) (lf 8043555121041219354652) (lf 134152767963284) (lf 134152767963284)) (node (lf 138003542139083) (lf 9298276025712291807322) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 16375513148) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 117660831105064) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 95661806960680) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 8560235087493820203028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15100813457) (lf 119859854393408) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 8264979109117012951084) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642313) (lf 134149546344456) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 765703200144965670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 1062957271447273532) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 8043555114444149587984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852466245) (lf 1008916274136809536) (lf 7852466245) (lf 7852466245)) (node (lf 16175194345) (lf 111061680865316) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 1062977062656868440) (lf 5570207763)) (node (lf 135801968320663) (lf 9297978754052024352796) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 945860934235734024) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554745) (lf 115462277578826) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478020867438799962132) (lf 927836092177694764) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613893) (lf 1008908577555300392) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 7231871364596804927524) (lf 2056431) (lf 2056431))) (node (node (lf 10773348923200854310916) (lf 981894683016511560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 9150485875051465343020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461640) (lf 6789149491433807593480) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309863) (lf 990883183661121574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 1044956066809086012) (lf 79791760605864921497911300)) (node (lf 16107552940) (lf 1008885487811166224) (lf 16107552940) (lf 16107552940)) (node (lf 103367511432038939215151126) (lf 1080983764853276736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846332147) (lf 127554489745446) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 7896107269240841109532) (lf 2039993) (lf 2039993)) (node (lf 8389369885) (lf 12819300408) (lf 8389369885) (lf 8389369885)) (node (lf 8255266907) (lf 129757136912476) (lf 8255266907) (lf 8255266907))) (node (node (lf 270351) (lf 1008913530592428078) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 1080973869248479272) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 945863686705791044) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 9002839860469435924516) (lf 8657969249) (lf 8657969249))) (node (node (lf 1035927981061849222) (lf 981902379597906006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1116988373153087534) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 8707691939896383438856) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 990883183661350950) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 891813885987225656) (lf 1335431)) (node (lf 96218878664843) (lf 1135043458626453624) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 9298059833138968330294) (lf 1728595) (lf 1728595)) (node (lf 1135039063399415980) (lf 8560235080896750436360) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1140973579) (lf 3506545) (lf 1098986069003272260) (lf 1140973579)) (node (lf 12013838485) (lf 963856087935942684) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769417) (lf 8855446071655795523656) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135043461982863588) (lf 120958627840056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416376969) (lf 94568939094056) (lf 12416376969) (lf 12416376969)) (node (lf 33539064438813) (lf 783720896249823272) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313305) (lf 14967079004) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852565098911132447113276) (lf 1098959680723976212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 1008913531397734458) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 1135043453861691432) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 93467615510536) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 945846087607533604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 990893079266000952) (lf 13221568645)) (node (lf 59927477723179) (lf 79169132494864) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973368901) (lf 9298059835337991585850) (lf 5973368901) (lf 5973368901)) (node (lf 16040911023) (lf 115458653700116) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3506557) (lf 8707809069770579001418) (lf 1224996691971784712)) (node (lf 93696104730989123407855654) (lf 9297933718055750565916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 12818907144) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077785) (lf 13154058308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 131952334995496) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1008901980485435432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 860288694903832612) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 1044916484390453268) (lf 1056887) (lf 1056887))) (node (node (lf 417827) (lf 123158389325888) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 900814488306450476) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820872) (lf 666607517547266056) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 7231925408891845099558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 990900775847247932) (lf 13355786375)) (node (lf 11745452175) (lf 783705504295010320) (lf 11745452175) (lf 11745452175)) (node (lf 6241689621) (lf 963883575726948416) (lf 6241689621) (lf 6241689621)) (node (lf 16175177961) (lf 127554355527716) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 107212047908880) (lf 9003074085033454960744) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8855274910680699322396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1062954524547579912) (lf 8389369947) (lf 8389369947)) (node (lf 136905641238713) (lf 129755928952906) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020038606868) (lf 1080958479508570156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 109964384813188) (lf 109955995140136) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315726437) (lf 1098983324385181746) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 8707610890496253411364) (lf 2023615) (lf 2023615))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 7315628101) (lf 9150548925446248644652) (lf 7315628101) (lf 7315628101)) (node (lf 1925227) (lf 747672310840082440) (lf 1925227) (lf 1925227)) (node (lf 3506473) (lf 882796792335859750) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 891820484265033796) (lf 9731907719)) (node (lf 16107536528) (lf 8265042144118633463824) (lf 16107536528) (lf 16107536528)) (node (lf 118211661586583) (lf 1117015860944044096) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 11408998442) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286293) (lf 85766202220572) (lf 1286293) (lf 1286293)) (node (lf 67623924949035) (lf 9150485866255372320796) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 13154902084) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 134156257230956) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 837769597188259894) (lf 221199) (lf 221199)) (node (lf 127007083520135) (lf 1080977167783411752) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676901) (lf 1098986074036666436) (lf 15906676901) (lf 15906676901)) (node (lf 17249050865) (lf 990882084149493796) (lf 17249050865) (lf 17249050865))) (node (node (lf 57727112241189) (lf 1117010368419266646) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101190345) (lf 9150485876150976970798) (lf 15101190345) (lf 15101190345)) (node (lf 7584194667) (lf 74772696760328) (lf 7584194667) (lf 7584194667)) (node (lf 3277107) (lf 8707908129171172032550) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p37936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1834309855aa4570534891522980ba01a41dd522780d216941c75225838e1c0437d8296a44702d4058802aa44300642a281dca43f1534010916aa43b0cdc357810d05b9486e286877b0a513cce799844108b6115c7914fdf8636485a799cf33089e112c7924f339e66118c847443786aa10da787cf0f1fbe118c7894f0f88b6115c7875219864a485e27491dca3cb043c8f2521583460c6c909c13702b5483e2279090a127118c227909281530534054819c90b31dcc28892090842219443388c5117621c442c920f2325484609b8511241210844328867118a22ec3db885902b6483e0ba8476a41b15cc2ec520b834a21f40ad87bf90421efa8eec1ab23b9482609e86f9084212b27c6c70106213c267848f891e0611247c6520789361244636452d8a1a14b2902c49b09222e1a1b1c03f06c5480e84d8f3f08be4342900c6330c62156a8ffc337021a0b628fec50d0ee6464c36491fb90ea22a645588a8a3f314340d284e90a5147de637842118ed47d62cd85d4a3e715fc12581dca3e30f6c77051998b0a46628f7cf2d213e110c84b51ed9c92110c77951eb9e8e428c22690c8886f1a1421b4bbb97762bc45708319157947a60a08166a3cf1dfc30a8732a3cb146435a837b0911478e0da812c886f03ac21b51e189e6139458a51df98e20c6c62051dd8a1a1dec2949155068512ae09c8421095526964e5831b134946fe1a985f90ab52eee8df8bc906362eea8edc515036a1e0429a4313866a0c4a8ecc185031e04a28ebc1b50a691fae40987ea86cb01141b251d5835a063c0b551d381c210e28e8d1c72395473e14b802b045247360a58314a39701740fb51c98a2e146421951c78b46167c3b251c5843a0c42143c1bf050d470e221844d1c1147060d68128a37f0c7c1928c32a37b0d5407084369f431c041894f099f423c142228f089f43117c2268fa0a3770d5421b50f18b1a01442e2807911161e8643787a08ebb1d7c3ae90f0a373043416f47ff8386166c0f947f18ffe1fc28dbc0a304b10c5619a8314a36b0cd43808314a367050c0b651b18bf2026411a51af89fe10728d6c5630b8946ae31f863b0ab546a61dd83f7071d41fe8d4909b073a41fa8d4c3a3072e42d276dcedb23523b041ed8ef6a3533b6c8d483d91d8946a61ee8edb9dbe3b6c1ef8ebaa34f1d543a586eaa34b1dac38d51a3821e121a8d0c185031e04aa8cfc3350cee19ec188519d837a023c10d519b830a063c09847b390de1eca3dac8130f69466602281dca32f0f7c6da51958a92152c38650fb8b4a43ea0f7c7590eae07bc1355193893614a28c8c1a901461e6a8c7c62d0666028c12b518d8ed61bc430184df0e3a462e32688b91176225a8c4c76f0681461e28687770a5546168b7877d0ec91b8636c86e10ec9460e135809301720f4a8c0c08f04311fee45987fa826704cc2b7856b215104ce7c885671f2504be0978187026510ee075843a85830cc41605151865a45428bfc35100c602e41c741f5838601a413281f4a2fb0b1c87d42958056441414a82dca2f720548bcc8c50fe145de286852b02b245d643987b991761ee28b9c10f026145c63ff8844a2df1bf437d855aa2db17c4321516b838607d287dc1c321f545a62fa83d3079e0094381855aa2cf15d436f85d4a2cb05fc0625163827212ba8b0c62d0c9d457e31681e104b1457627e8738a2b715cc8acc5ed0c39455e28681ab22a214ac8aac81d10f321ec43c515386620b948a8c1ab0689453e37c813d0601453619a87090c621d921b0c517066a1c2c3b2417180860d820b7c16f030a05c28a5c56503a945262c9805706e5451e0d98130a28b07f40e9914380ee45063e5879f916a1e7a89fc24103ad44f60288078a27706e43e481d4a273199420b5137817a09e2376c7010ec91ba6376874d0dd144d610581d2a26708fc8105131837208ec0eb48a3835a04b2447c8a3111d44be35c811905b944b60688088a257006c0098088a253048408d819ca24f1ae408c8486a24b1b5436d8764a2471bfc264511d86a64472890c59b059601940fb511f824604740ce511d8bf202641e951178e120c427b3c55b0c8619dc3b240db81ba036c0ce47d5a22e1f52419c51b0c820ff239dc23f1ecd0d7e1a7835e8e731ce43a5873a904f04341788128904721bc41347ff918a22523c6c8b31065001e3c68822800b001c00287fea2370d3c2c28364a233208c88bc8b3110d20fe44e883e8fc722cc3f151158afa0d92001c0070006178c10c5113821e0672444c58d06e11e463c888888fff0bec33682888f271e4c3ff48258f222092888c57903b9443e1a78362a21b0d3c1b2510b869e16041b248358cce175a3cbc797106907760e081dc8ffb22cc3ea47e58ffa228c3f251098192441e43b87ab913a1eaa311c113022e00aa30fc6230a82187a882c115022200aa881c10b021200aa880c6ff028a132287fc0a3018d43f630483e4a1f701a40fb4343865a0d0a3cdc8770f361eac06250f98122097c11b50f7a1ee10f4228902aa1ef40b42229036a1eb06b40868130a1e705040a283d48ea31d4c3a890f182c605940ce50ef831206440b650ed9d6a0f7c75850eb872a0e8c1cf8e1483a706e40e950e980c201940ce50e7887e114479a4d99a1ca36640188e329b333664872c02f006a366a871cef107be3bb2870c1ab0681) (ReplayFast.packedGroup 6 0x4b2e2f78230a227146488952c98ede4b1e1a1871d258b224c40b52a1834e4a8207bc0fd01ee00aa961c85b08f148460d59210a4bf497c326529f8ef24a7a960c17f25414afe883852ca57b45e43d252bb8df20efc25752b9844217ea95bd10505bd4ad605383eea567068c2779210a5631c2c26652af89260da4956c6a72557041c23c52a9826e13bc0d29270a54f1ee40ae52a5821a0b72936c62b24d94a8e05192a1868649d4062529fa4f24a76930864ca4ff180c3b584f702721bc41df871d24fe12ba94dc71d0f7f1efc4605245a48a031294cc13d095d4a5e0c4819702554a5602e916aa47f48fc1b952938b3645aa948c57d06b94a3e93a8342a51b1dbc1a1528b828a132a944c62b07d94a1e03980c6a50b16941c652838272138c940c6f1095d49fe41788bea4fb029431580c70416193a93dc14f0e16132a328c75b0911192e32887410c9549e60d192778ef20d0a93ac7ad103949ce3bd8342a4e345d40ae526f90f21fda908c77b242149b605283eca4d71eac06352698aea1762933c89b0c9d499609b815ca4c705748ba8372a4c3207c450525fa4a214b292ed1d10111496e04e80c6a4b304e43789257884212b292ac62b0c9d494e1b9925190f2227a927c8450f4949363178258a497166c8e55249818e460c327524782ba0324922c7ab0f75490e37884aca483065c098523f8e3a48f64498872a467441c06352118686482640e887906e547f63f587c6a3df06a4884d10906e5474602c805b0339473e3ca87c4a38b16648dcc5730ba945968b2815ca36f03bc0945193a21248e2442c18311094626062864d23071ebc450518186ea12228bbc6f1113945a605280c6a2c7226c3265157838e473a89dc56d2275454e26e9210852b0cdc14a4f1583863c5242cc6a310b1452e24d91fca28b0cdc8dc50f1873a43c2898c1c323a143fe0d29176a1c30d4c8c148cd80624512465cf3323dd12ae28784aa91931dcc8c948c7865a455a05fc1a1017d231619a92328153145c05448bb8a1e482245cc333236d22d619c91c491670cb48c448ab8bce460244ec50f22c522261a4888890f715bc898486f8372452a435c77b22a520861a99168839f06e40e74345865a0d1212bc33304ad086e0de821a843306f410c43c586960f12295c1a721fd0dce286852a86db0d241b642c386920dca0f4c331058506ee0dd81e883cb06ec0f241e78376079a12cc33304b10b1619882c4857f0cc415f42bd86620af212dc33304b50956199825483ab06e40ea41d1837207420ebc1b903ad0a260df828888570cb48704341865a0d0219fc32d067d0cf6196833c86df0d241b7437186920dc21a6c34d085512be28784ae87db144c1f644a98a1e12a23e0c8210f81207e410881e8ff320843fc47e190421f823d7c8210f5d060e43d81828f7b21ec3de484190f62102426c87b109920be43d886a8f5b21ec3d6481390f620ba007c813001d1f4e40987d28f47204c3d1479590de1e52431c86f10c5226e44e889a90972274425482d913a20b23fac89d0fe91fbe44e87ee8fbb22743ee48559156215242dc8ab10b5224e45d88b890cf22ec43348539176214a41dc8bb1075203e45d880e910323144404799918a1e62432c8c510c9215e4628856908b2314422480d918a2032401c8c51005202e449880a901322d4404487f916621fa3c5c8b30f15214645988508e93232c3a448c3918e1d22442c8cd0e91220e46487489103230c3a4453d910214f243fc87f0a791f1e442853c8f8b220c29e41838f8a060a3e1c7c303051f063e381828f331f040c1400f8f32003a3cac795001d1e3e3c7800e8f171e2c007513f8372159c89f523b80864432182c32f06090c06197830086070cbc18144ad8a1e12b2239c51108e511de288847688f7144423d44758a2211d223cc51108f10fbe28983ee8a53143429445258a1a1492293c50d0a4d439e22c90e6a22b0d3c88a522b8a2e48aa90dc1ab24353e3619a8f8c86c70d3c1b151238a2e448a8ebc51523ad472e0e191ca86cb0d3c1b251a38a32468a8dfc1c5237d3e8619a8fa0a3a70d548e9517d8b4a45f291cc1a9230d45463bd9150a33b179c8ce41ef816a07ba21dc6850875453e197914ea2930d248a44171869e05c288bc335222d440627e910084d70ce413543fd8a360ff2117c1c5045d08ce0e282328463071411844c58a2e13121aec34f06b90f5e1a983d687a30d4c1e843cf86a60f3a16dc33705b50b7e19b82de85c30cdc170443386aa10ca18bc335062d0c4619a8310861f0cd418741f7838607da0f9c1c303e507e60e181f8846b071411a50f9838a43e221ac355086907c60e181f0871b0d441c6448b8a32122a244c5190911121e28c848685b30cdc16c42dd866e0b7214bc1c7052d08de0e28236871f0d441c7438b86a20e2a1c3c351070d0e261a8838887a70d4c1e943d586a60f5221cc3550871120e28c8482890b146424245358a2a14d2266c5170999132628b84c8898f145c26344cb8a2e132a879c35321e5489e1a89226a43b0bd490e51c986aa47228d8c1c52361449e28c9126a25f0cdc89751218386448291bc043221548d6030916a9e2b43ec0fb859b077507d62d281f49e1f3c3c78a8ffb08b23f923edc8ab0fb5217e43d885e900b22ac4025233843a0c3a918c14302cd48be0da8130a45b)) (q (ReplayFast.packedGroup 6 0x4e3a1e0d3dd06720f046b98d7d1a8616349d38cd100a20e74105803103aa1f443e587a10f2201dc98985c2998f4ba42e043c199aa34f4a038d23198e35241e08cd69a6f1f2c3c893b687830e542c6866d037e0d1c028820b27fe001c43f837108ba112c1f483c11b2636346c384b127ad331e69183950b1a19b40df8347066a0cdc19c8d37274e331c02881f103e6006c2a482371a76178c1ed87c51a8a3566411940507a534de3368335066e0ce469b820b03e207cc9d39411003615242f18237199134f669e8d4d1ab534f669e8d4d866a0cdc19c8d5903e134de01c81b9072a16341a381d522761f2c3c893b70b861a2c2ff887e99ab0cd419b833919aa34dc69e8d4d1ab3007414b854b03e5353619b833903e134f69ee83370672355c6ac8d3d1aba07c4a09854900720cd419c801b00ba08dc6658d4d04164fa411e81d2a8270cdc19c81f2a81350246b9940b873a337aa04d3dd072a0e8ca054d379afa365c6ad93c70546362c2268d3699ab3354691540587d20dc266ad40519aa337e9d38cd099ab335466bd3a719bd33561ed8cd527fa335c2f1940899af0f6c66a94110ce6335a66ad3a719a9335e19b833903e207cc9d3801b0a92335c1ea84b107be336aa08c3db068e50340df853d104a503e9ee8337067207c40f993a70092006c2a48cd319aa0f4c1ca83e9111150369ee8337067216242c681f900ba334aa05d3a719a550269d38cc8a80b50141058ce8a80b5014a03d3dd1a095016a008ce8a80715240fc53e980660e7402893e8a80300c41ce805127d221ba9ffc031073a01443ce8078a7fb0cd419c93fb8bf2026411b53f9a7f2026468453f9866a0ce411b85f91a114fde3d18078a7eb4fa40e953e199da0cdc19c93e127e714fc0f953f1806221ba9f7d2e90b854fb62a483d2a7c34f8467653eb8aca4bac43753e9a28201e29f3c31b24214f963bd84d3118d4f8e8a081d2a1e3158435f90f0a7c30cdc19c910d27bf00440f853dd866e0ce42d2806903f14f6e19b83390ffd4f662e886e2a7af0cdc19c83cf07a24f562a4801b03f14f4e07f8502a7a30fc488e436d8b1a0db29e7c05f07194f361da835ca79719e434f53c98aee0d729e3c335066e4f160758685052d4f0e2f68618911f223c30553c18b0607729dfc231045e4ef62a0801303b94b2e19a833925954eee1ce858d00a20b0a9dcc58106c54ede1ca858d23594ed62c093b3807e44329d8c57724754c4e05e9312a75f199c13e53ad8cf2474a9d5c199031604aa9d4c7530ebe1b8a9d3c33706724e9602e81f0a74718b432653a1865e1bcc440539f900620529cec77925414e6e218848aa5df1a0c97753998de61c729cbc1a102b94e560da810f0a6a1d3424453938d46125c36452f38bde186242ec0a725e5215e087812a9097029442e8857109621c41f7874126f94e4601882070ade4e3e03c914103a94e360a7870b099148f63b6923ca7171e143735389828204fc041807f005502fe05f9387a4ea0d129c2c1370de60c029c1c76d09aa0dca9c0c1b10a694dfe0d49314a6fb06a4296537b8d4e041c0f4537989ee4a6a9bbc7d30f8d4a6e191929aa6eb4414015828d05b94dce315864ca4e349c429453718e8a191a9b7c6a503d14db62db8b94a6d7055472053698b6e2e7a92ac5b924a94d9e08c848aa6cb1a8c3665363827e059a9b0c0e901ca06729afc6070c062faa9aec3fd0825438e8719098a6b70edc99753598772176a8d2c6f109b646929a2c33502860672982c14306294a660839344901f203c40b52738bde08ca3f7c1ab24e51fb637c92988487085c18c82430fda1fbc8bc881b04ae1d041a152d182863e828d9c4ff036246ca8b1c4f70c061dac0d292d122c648fa96cc1a10ed64b622eec8812609176e2ed853f0bb945960d087ad0f7a45929abc1a10f364b429aac14326214d4e10e83148f871f0c06253518eae13229a7c1a525a14d364258876a69704642445349821e122291ec529247a1c6a601c0a50146300a91fc76d247d4d1e1aa8353098d4d1635382c0a5874b0c42453438f82213a9a0d24f018d4cfe3df815ca67b1ef4408529b826e1bcc94d815ca2c721dc3a29162a677043c8c053398e8a1c7299bc709266b089418a52f1866a4bc2999c03b23a200aa998d0751e36118c828532f807e0d7a996c5a1071909568bc8254a65704340965329828a13ec0b65327829e0c4a992c85b10e94b5696a83eca647085418a53219136192a98fc1ad02d94c764338872a6370d0c98cc15d262f1ef440e5315814a0312989c64504f94b6630192d88cff19fc35d5311843a46d2181c13706054c3e316915f0fe21932986c13f028200aa181c32306054c2e33c91bca6130674168826a8f871eac3e1530790ce211a982c8950c994c0e0a191b4a6031d343aa8736a5ff08dc12652fd8ede0c9c95052fb8f021c0439b52f9908a0fb297bc6b10ec94bd61df92f38c5e0fb2978c70506264bbe33f8764a5db18bc12b52eb8b8a4ba63c887caa5cf207443c852ca5cb17dc11b52e38e120c52970c755090d4b7e37f84f90e6d4b762fe8736a5b71f240eb52d9814618b48c452d7826e0c6c0ae528d86524a3296ad24f01894aa619192a8a5a7028c06252d189de1db41b952cf90ee226c3d5887122f2028c31691611172081406352cd86524aca181c6f30605) (q (ReplayFast.packedGroup 6 0x23248fd86cca35b1e0c37546ed8efe1bb289dd3612375365e17c82349b2b015c0f34d938dfe13126c8c5ef0c39362e12e92729b0f199430e4d858bda0f4a6c1c2330a9245aa6bfc5f907a935f697481d29adf010c2c08d6f089e47b26bbc501028a142a6bac145099935ce0d681669adf39242208e409adb16341ce805106e135ae2c6839d0b89359e28490d09acb0e6c6d94d63821e12126b0c7550e9a357e34e87329abb025c04c83149ab71ae49b34d598a8214fc1f8838b00360f4a6abc03903ad35460188da69a87088c0a5830e9a3703641448d5103ad14de01a82fb01aa086c3f387e30f261f24144853703ad343e6798cfb0552350c01c857103ae1f243f187fb1a3633bc9fe81c5111a1ff40fc87590ea6064c3af8cf7057207ec6ab82870cd619cc687835523a6132c1ed8d270af617bc3978d3b0ab618642e486ea9aaf07140fc800b01b206ec68785890b1e0d5433c8d230aea156c1ed85ef1a4d346e17d919d1a123454228843f1a36343c33c8d558962474a6a9c775068234cc3664d518ff61f226a7c3db1a4d35360d1931a99c733fc67184591a29350e11c823b048233bc9658d269a7b00341444d378fa21ecc07a4d33903e22c2698c7750d9a22c440f83449a0b1dd41a24bbd86522ef2676c5410aa21a7a66fc2e3055d336e3fe81e699a7152c2a185d899a309cc2eb4ccf8c064622662d3c719fe33141518ccd9a1e112c6964cc599c633fc9e3844d1a1d07463e981d0997f0e7489e488da7f233ba400c58d0b85170633c91ba83f333b49ed81f8868f154411b41f9a7c233b40fc888d274e0d1c6688ccd054a0a9c662846319c10d1e19a8339066e07cc2a481f1003608dc2c480491a9a223466d8239199e17049ee83471ae6358c6ab8d5106920e7415282a7037e34cc6bf8d6f01aa19b417d8cdf051235d46ac8800868f223466d8ccf0b820d1c65f453d90461f121a3c1bf27ba4e9c6698347066a0ce419b81f30a9207c400d82370b12012411c8199031634146b28d4f02520aac6b68d610cda0bec66f8d6707a60fa444488250a7a178c1258d6a9a0b4e9c0cc818b054a04aa66fc5e723fa467265fcd4d111a355415282a71a62118c6af488d999e4e9c9ee8337067233fc0f881f30092162466982e30332062c65f8033041a01e43d1888d235a1b0409482ab1a59336e19b833919b5334e1ca83a319a5333e19b8339199e336e9f98337067207c466cc01103b9333e667824b1b29333e2e08d7d199e354c0de93dd1b064e9c66e839700a20d1c19b83390bc607c40f98d4d003615242c48d5b07b636141e983d507d20dc4412853d0ce60f7c6c584b11b21333e1228ccb866a0cdc19c8cc984624f5411745c18b8235f42b68d97054e17046be856d1b2e4e9c0cc818b055604a22e0d3a70332062c2b185611afe0aac153812883f34f840fc83c1878215942b18d42878335f42b88d4683f34f8467683c119d207e49d393dd1b0635f466e839700a200e419b833903e207cc6a6801b0a9216246ad85c10cca09da2e0c335067208dc6a9823903ae35c43e482fb0fc6001c8ce83711b0a0fa41e941f999da4f8467483c127ba1d4c19b875f0672332c35e8cc90dca15ec34c8ccf19b235cc69e85c1073a1524668805d03f1336666793dd1a6e341266bc5490c31333e104820b274e3332664cced27c2332435e93dd066e0ce49d381f30b12335c667820b19c20aa466c84591989333e01c8cce99af0ce4676833703e614fc9d393e127ba35cc6bf8cd10d32082c1ce8d3c99931af49ee833706724e9c0f98589199235cc668820b073a4bac9f84cc9a7ba00e46648ccf83aa34dc3e58cd30f220e8c8d64ccb99da33a466d8cdf007233240ea87d10f42332c1d1913d280e33b2665cce919924e9c9ee8cd319ae34da664c039068e06e419a83370672082c0f881f3274e3534a06801b0a92332c11b866d1992333c3e4800710fe179ca074ccf866a0ce411b8cc910f6333a66fd3e119da337c67693e11aba361c0ea4d5d99da4f749f08d730b1a1f2c3c88d5d2816170a6aec7cb0f2233b49ee93e11ae616346ae940b0b89352615b8d49055d35763e887a119da4f746b985b7274e3344018913c8b834f746b9858d1aba18643e586450f22170266dcced27c24f74a048cda99bf082c66f4d3d99da4f749f08d730b1a06e42fe8337067235743e487d10f961f8c3d087910b8a170c32287710c32187c2a485ed0bde08e40fc8d751aa2012402e88ab19a218b40188d3d00ed357619b833903aa0744018823919a2188402e940299b733b49f08ce90782336c6ae888d0fa607540e8803904724b2c6a8823b1add336e19b83390412082c0f993a7199a338429f854b19a20aa434f8cc50e5e117c66d4d5d99da4f8467493dd1aba35cc2c685c31b2633440188d769b274e9c6764d7799da4f8467483c11afe15ec3228d8d0d2a1cbc6b78d770c3a08e40e887d10f424f7489e8d729aef4f746b9834903721d6419a8193066e0ce42a485ed0bde07e46ba84cb1aa2012400e805d011e08ec21c829719a207446bb8d5700621f2406c878a9b1b15ec34f85510c31361e0188cde9abb33b49ee8d0519da33a401c81d50fa21e8489e93a7197d352619a83371a8b037c14b4d3da7461fc445c4d3b8af61cbc34f4d37807234dc0ea4cd78d7e336266ac035040e) (ReplayFast.packedGroup 6 0x1872a1cc63d28711b4e29686d310e9542e1498312aa131da434786cc9e733ce421f8f2aaa0f4b0ca82cbcf09222f5a390c4f30ee21a3c30183290e424b141a046d391521b4c3449364aa070a9c3995501890e120c08b838aa9ff071c1aa86850ab553f614782dca9f70b9ca3e46d38d4e041c3ab875b10b6201436954f9821a0bd48a354f7851e4a92a7ac2f30dc953ce37c813d095953c6a788be509262f7aa78c49f092e2f72961c48f093a2f7a94cc0a525851cfe2db85bd16611b4e23b9299083e0a0434346cf8da61cfc36754ef828a10e2a73c76d29cd53b618e86f329d71a3c38d54e9834a28a2a73c4eb0a494afe1df92bea98f1224a638482a9cb4aeca71d30725e9499643987b924c94b0e08392c28f7f1bc409c871b0f7e056a961c3690d4e4b0aa70d43f1fc5537e1948ab8a9bb16f41d554db86b20f9a945c4fd251553663b9852ca9af008c00e80baa9ab0a2c89754d382320b82a68c10708ed533e3a7875b0dc5482e9058372a99b1dcc5cd54758b6e51d2a65c7d71b2953263b684e70a514b0e96183eea90713bc1949482a8e71dc4a3954c7822610e2a62c35909e63b02797cf251e5e0e5479f54c385163e82a60c18f05c11e7e3cf878ea4cb069418f9264a8df132c2628149237548262db81ab28dd10ae3bd9209085552fe3bb852ca97b1ddc29250eb89f2132a5d8caab06522ec283fd07f21d551be24f877728de14b29f1c03127c552ee073819ca9733a8c74a83db1d3152de0a78147087152d60189135073a01448a14887910e1ff46ca54b382320b7aa58cd9f1d060e747444cdb99b61f22447c49d0d1e1b4a3e6c88f0f9936562c98d94a95f200c0f454ad834652ae19488b2a9530efc7f64173a6c210e20b0c161210a0e6c84e4161872e0e8485b415f82be05cc0b054a7806a074a6afc7570e9e357a8bac4ef269e45d40b054a585d23052a51cb6905ce2d3aa50c06503ed527e3b9947ea93b053c18b549b80d245aaa44c065291152661ef8e528fab163ca1087d50b85525e1a094959a661b42a49c6a523d943ae71390eb1c1152065ca948116d1524630383bf1dbd523e7948f451e95208e08691468faf1f5c4119148a9130b2c0fb4dcba912523c6e483931b95523e1cd83a11f0952360d59480a9172064402937aa91337347c583971f2d521e5949487164d51d63b89474a90f0da459554858c062f2aa41d21b22aa10aaa40c77b25ce10aaa3fc49f282b5054296547d8d4a1b42a3dc29b02cd51e68fd852ca8ef019c8ab54758d4a51ce32386d128e322a444c546f90ee226c323546d9d560f6c7534e579ca60f6c72b407780660e8c0279421284601daa35c1af02cd51a659886091739519e02f838aa8cb2db41958a98a8c72cd45498329164951868b59453803608ca68dc6731a3502fe0d380be852b155c14a54298d62514a687ccc51a1d4e9e2689428a3db1da48f652a3834e4a8a42cc49510b144c69d39130a1c30ce487054478b2a511aa1bc1a9286d1bb619a86eca5eb029c97a52bb827a4aeaa2fc1a725a5496626e92588957137425548c98a1a23228afc33322bd51761929278a26b00c489a4d51807235429cdc6b127354e161919384a51b068c946532983624ca2a2dc1b522e522ae0de88aa88571dec2155459807a4442880c5172201515e2f18218a8ab12c41ea54538ab2155c311802b06fa12229a5c6b9269551462ca85970ec947b624d91eca89f1a94160544d843a4b1aa25c373269a0fbaa24c0670711511e2f485730ab551162ce838aa8871d8c3ad8519022e1224a20c06303393d1622e84631e89079e2c781e6a87f0e8c1cb8fe89ad307e40ff81fb1ad1343e6878cfea1d3471c87481f6a87b146c057819c833712540cd5065a87a0f7c1ed9064a87b414c1ee904ca87717e404c84fd07a950e631c855aa86f028c3cd9238918f1dec46354358c0a1dac3265433814a18ac1f75431812e12e41ea542f8efa1b8aa16c62b280550ae17b812c9af3110c22d84591af23602a14c48d11764c74293542783524e0a96bc1a502b947260d180a5248a4b5a0cdc77326c906362c09237033606349d9812a9af347246bc4d97a7de075269bcd3703ad06fe3fd81bf10fe0a242ef8d96a84b0bc48e543658b0a0d92a11c7fd0f394e3e027938ea7c34f8468151938352464a466c04f119950862c7804f040a079a88dc041223544d62b29134a83f15940e9541d81a21052a0dc1ab0ef60d148aa921aa6872bfc26b8ca0a57f4d0c1f64885a57e031a253d3d71af1129625384a511095066928864c9aaf15c46ab48839152220a3e0c7c110fa149aa0bc0570b260dc2a0ad1fb0da1504e2a08234a7ef4fdc3e354118afa48ea1ebc0990bf20f5aa07c5170a360f441e780130a824432a06c74106e54bb605392eca81706949ff8372a813066c0c6812aa80f1de431581a7280b4fcc1a254038eee48e49ffd2510c9d4fe63bc833ea7e7499c40d53f1a58a1c6a9f1d3e300f94fa6008853f221d4f8668c8d13a7c210fc9eb8d12a7c3339c22c8d18a7af146428b93c6a39319e48e453d582ce140a9e3c0e1086910ee1aa843aa76f00f48f953678bda0f3a98dc05f07114c4e3c084ff27014b2e27b92caa5d7021c13f52cb83421dac19492c1a5824c6a963c70b029e0c52942c76f0de24b1a939c069250947b628684e70d1e)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3998d5f0d2a4802afac31b2be958ee7ef8b54ac73528c5cd563796ce2a8418d8b5697c724ec4a1849b127624ac4798fdf124d2f1e5e388c717c558d662c88c7193d5526aa48497093e2e1ab19d20516f158c65bb8607164d553e5bc8b3916be2dbc5aa8b4916e61dd4199954eac5f3e340a8562d9f8e41041028df2ac570ad4b14c3152b69589e5a68b9728ea2e52b12c699285d3c269018f09041607fc6ef562396f2126c5ba5443870e5114a80960b096a510a7dec26504ed3d3e7de820504163d3a7decf6903fa3ef2b10c1e11fc5367e6cf823d1b35587e11e8e64ac3b39842b28efaac37398473c9619809e450ab0bc23d1d0958562af85692135584e3a7875b2b8d450e018914303a9403e7c8900f0476415ab08d1030261583e21f84571c455836b06909d2152110484a560dac1a10fc22b90ceac1b436c22590c4ac175114a80801d08715826028804f1cdd3fae028804f1fd5563e8e9958f0559581e14e8732ac0b1a14ac756038ad204ca8b6d16d15d9400e801823d1edd499663e8aef034a4992b00c69d0b0d2ed65da8ae5177e0c7c61455fd8eae1d3c3998d5f2bf957fe3ab874f0e6d57f634a9438abf7100ca8a55c18eee4ffa9f9c77927e649e28b6cc2f063e2f125d3d1732af25554a8a8131025e042c080923b235256a42ca916c95bb2b74ae0832506362e9c4634add95ba06ac463925f05ce2aaa5d3c2e7174d57e608095a8976b57e4192831b176957e6558831915b557de9038c7eabeb04dc6a65265a4ca320aaf9c7570a06466c266486795de1dc443355d189e62c4a92fc77724bd4996ab7926490cf1894ae88ac115b22bac4338ae8abe31d8c3b095efa6c210d2af6c6a3292d2ee65dc8abb06322b7a92fc60724bd57ae2db864eaa031d6c2ce95012ac957a664186071791579e3b1876102e53cd679a844b1e4d57963ab874f054e1cd2a94c7570eb654a2af1c7790689311e589831b188d578634c82aeabbf1a9415f55dd8ef21932aedd4bd24a3494432555d9a5ce4542aebc3971da157560e39438a4cb2f1c57795cd24ca30c2ae9c77724bd5746480943915cd573e63e8c1328ea315aae6c4ed15dd455639a82a902dd28560d58a038ef614b48aa87ee93f315642198a1513f2244c501849109ba108486055cbab822b7656e8319157119263bc8648ab931d3c3ad86990dc9571e34c86e6ab8b1de432495c3a4c249da5dcc32506362ee2ae0c32506362eda568c4d115a156fe0a8819caa2f3e34a8b8fa0ab7b3a9c22b8eb6ab770d441a783ba9897312c18e832915b9312e625831b162d56e610e9304ab6f1bc409c84e3095956d6a5d8296ab670a5c15a55b18c7e314434a959698a31d5c3a787331abe1a548d54ae198a20c741948ae098a32c7418d8c5083371dcc24a9479033556be5138a7cab5b1d3c29a84f92b4d56ae1cb8ebeab53063c0cb809b2205569e2f883f3079d55ee3b187610be608dcabd80910339498e0d49262ab4b1a3c24d84e72479498e27692628377015c0dd4c09a5523022513ca2714520c8c53355a38c064e62ad0c59d0c85567e34a82b4a64f1d5c3a786950e6a4c9c281557f8eea55fa513c31d0652289aacec5e90c31566e26a8aeaab3306ac29655978bd2565630b855aab27224c38b5233a4660dcaac8c7572ab618546af9200a82b1dcc35184952829563e0758438a38303fc8e0558d81fe0adaac5c6a505ce525aac4c76d2895561e0d4949e9ecf17cc7b34383870601aaac2c60317f1560e766839d1ddd03ee07d8166a57f144c95f5581872a2002abfc769190151ee0a1947b062555f634a828f055d52ee3b1876101c652eaa8ec7570e9e5472abdc0952acd55e62a785550c8555de3ba8340aaeb2bb46178323190155ce18e8adaaae316741c7556f8ee61dd463e48678666219aa4bc775292d02ae055806aaadb01440278fe6961b13b42698b0caad755ac1cf83a51bf555ae82a83a11c0555a68389051074637faab3c5f3046d31d626e8c74aacb16741c35563836e14d2aaac53f2aa955866428aef064630c2aafcaf309ae31eaaaecf971b9a0e747d3555b8d2a479a433c6a310cd5566aad95592aba12544ea555baab6285aaaec49f2ab1550e3ba877919495506aa084912a8546a68d4859d0775556e4ff849313b955664fd849713b1555e24f849518a945d60d29174aaab150432155158a9a5452aa9c5f107a51c860d18720a17342e41cb90a0aaa31dd4aa7c6a510cd31ae5f88c5f25ea31aaaa6c011002602eaaa5c063071555265cb849317151b4e3b981a50da5551e04a819caa8b4944a5e5543891e316aaa0cc71093a3152a9fd3492a7e32c42498ca4aa7f127c24a8c92aa43440ca90802aaa7b0a048a7553b85163e840c782dcaa730e8c6d75537802608caa9ac01b071554ce08182e0a4cb49942945531a8e21b3aa97c5f3046154b63dc8158aa5713b487f55298d2a1a1aa93c95512a6156a9a6c369269a14b2a92c5950bad4d369a692b4aa47007c1c5552181f204a2a7bc2f129ed10b62168686aa3f4b1c28148b383460ca44598d332a11547627f8736aa37152c2a8864290cf144c95d86f910cd4c9e1499326aa330b7416d811522d5545e0a58232aa2b154c321551385160c4aa88c1c3038e0b6a461c7570e9e1cca45bc8b70e35219e43388c2aa1f16542ea550d8bd2) (q (ReplayFast.packedGroup 6 0x374c7de875b0e62367ca3b8d5f06ba400c1d18f73047a401a398c16100ee43c43128add2a3a56846da873106ba3bc41d283a121491cc63ab874f0a861a742c3873106be13e4ac78d6f1de20e948654fad82c201dc2ed8fbd1b85254e8ee8b7482c32b743ab874f216201dc2ed816115ba57fc3ad900d1f7a09dc6e980d3019e18ec31f864121e2547427c895312aa31447d6835d06be150c6b7960b298e579c9618f9e9f5b58048a18dca98a3581cb3149559b3e585c7d6495380ee176c56e965f12a6255462850f184ee190403b8412a11b2efc4638bd2a01b01dc2ed816115ba57fc13b8dd301a61904b2e84f92b5a58c4a97900d16622ccc5968b2906b216dc1df908ca01b367cafc83a50742403411e8f8ea19f2d7c4638b7482c32b743ab874f02c242c634c873282c32b7403b85db2c3e09dc6e980d3019e18ec31f86412bfe104ca8e84f91b6a1894ad085db2bfe05841ae835f0a861a740168d6f2886579c86790cb218a43c4858416182c258048a1d501228653fc7c655a1ab7a5932a97cd5f06b9450ea22801b2b7d2f1e2b2839d00a2450a03bc75b178e01dca978fbd2b42584c6f294772c3b58746d982031b39587610682011ced56865e38fbd15ba54bcaff84cf00ee1034b0995a11bca586e6d18e69040a3a82a97c077178e2b743ad840d2c263ef4a9794771fd7586c7f58d9aac3708041038e4aa8ef51dc8a286072bd32c9459982e7164154beb09952f1b86357ca87552f8eae1d3cad084cf0e6d3fae0fd8d9c80ef2b7403b8df78382488462882769bcb15e4a874dd384c209da490c921123e31426e8cde51eea37446e94de59bee37440fd8de49bef37dc0fe8fca80ef2f1c56e82770c7e093c7de80bd1b6a39847518dd1072201dc1da83b12c26598434e85d480ef0e4403b83ad1fd5374610382011ebd2f1e56e952f15ba1d5c3a7961d15ba540cb32961b081a57fc26782e307221d6cb12965f2ce23ef45e396631ba216e4af488c717c959c656e95032cca3ef4b25565f817a367c7de965eaccb586c2068add2cbb57fc26782e32b4356843038b69118e2e52b0dd61b15ba540c3ab874f2c3a587aa97c2612a5d586e56e87570e9e586cb0ec59522ce1ccab0dcadd2a063ef413b8391017a093c6da8077075a39847f5d61d1fd501de03b96572c35540e3ab874f2a0554be3ab874f2a5d592e7d6960783fa5972a97c5f32a5e581ca8b561f95ba3ef471740779f623d7c03b8f90ac2f07f4b0f55f9ac2e396aad0cb25118e2cba717d5a11ffe3ec40fe8e2eab4356846e981ff1bc9568610595a095bb1d3c2f48add2ce206dcad695632a1a101c397853f0a8a151c2bf8643056e0984afc9146ab970fdc20954b19bda3f0c102902495bb1d6c56e96492c4a17a43a79671036e558ca869665080e572c27c853f0a86190ca218261298e592c83f8dcb258655ac11d94b0ac9759c4a868add080e14fc2f4864304c23ef4ae593132c9217f43ab86252c9659d45da564bacaa592ab38cadd2ce145563ab874f22a959e62ce83f70c85572e2f4857f0c3945b6ae5916cacef0a7415491a11f4159d67c6831505364682ab4d56b2ad159ce5b38aa1064a2cbab38c2770c82104aadecb5f164e0c9454d551facde49daa3aca95154a51d455154bb98fe0ba4609548196ce2d341738b969f8306ac7e05477a28a58e27e0c1a5153137866f09480977336a41ca8db295bb1d5c3a7840d080654342a185450d3a55542be85730afe02b40698fbd04c21cd456e82af2a3e0eec3ad82df296659c256ec7570e9e543434e8735080655541308fbd01a61d6c2b9942f015a15fc2be855d081a0e442fe87630ec251dc14d8f8d05e204740ce80ff099e02f4312875b0a0612d42438add2b7a2eec9028fc12ccd2b767578bbb17721dc456e864d2a8a45b2a3bc7572a1a1a74201955501a615f42b983bb015a15fc2a28543008e0ad4a5d812b05e251dab38c067235159be93095dcacdb110c22a90c8ab6b3b8c77684491c81499622d8dba9fe308ec7324fc19e9e597c7d68d5124ca082c7e08ff11a370bec68d522ba45636126f0cde12ba62a82a8fd5b52606547a6f0d5d3253e2d9a6e7cde11b9e07fc716513b8ec61d8489d566b9cbe07f473b4fcd840e07f47e6566984023d82b30d6610ae215bc7635667acc6366ab32c57d2a19597eb2f8facacc736740ff8db29f5b397c1028e4a9eb73eb41028f5aacc358248a1565f839a4994b2ec20b1ced45068a081ceacb710fc7d14e1f889e387ab2cc56d1f6556867af82051f61437e17582e917513d761dd84032b410b1e15b82c705693d4e01880752282075a6f1c56521bd370e7a98dd71ba2370c1018dc49baf375c10481fb1bc5375e6eb8df49ea73d4c1068201040e3d727a9cfc91ea608147b94fc9841607f47e445698ad2158c7d856578aca15ac2b890a4ac83167c8b54dd783fe375ab0cc58f03fe4faaadfc7630ec2007403395be9fd749947ff8feb2c8101de1028076a4cb07f4b0c4bb9977249926e4cf8f1eae08146e45655acaa380c6e381ff1bb15956b2a8f81040a3d52b2ac1fd04163f62b29c6990bb159460a78fa0ac9f0aa4095564dac62592e5af8b77253e2a6ab24c5952c8f15cc2eb5645927624ac904893eac872d6418d8aa2ac83082c8a14c9189223242b1fcdf31ee207f47e3563d8eae) (ReplayFast.packedGroup 6 0x357e6268eb49923126c6484c999d0208f47294c9384221f6c40c4c6b93fa10845044c4d98d6313263ac5f1079d31ae11f82411c993136728823d1cfd311e02f9444984b0dd49a54bfd8ef62daa586c8cb1e66116421f8f3a95eb41c47ea81ff1ef92b6e01f911495a70174b204ad1812e12fc0a8407781a201da563c23b1fe207fc74449f9a19a11347a5493d9f9e3de40ff90549243429c0ff8fe490cf39ec73181ff1df91b4e7368e5303fe3b0a2cfc57f03b901de32d80768a4357e4778417992aa38ba03bc74f0c4a1d6c03b8179036e09b420395552a3655e4a8a85210b3e1034ad695632c264c4ca92835d099e13e4b0594c7228a04bc8a38101220656a411182451b8624822cfc59f2b2e3d9a290c07702f206dc13684072a3655543ab874f0c4a1d6c171840d05ee0bc4a92835d1eb656b4ab18941099e13e4b05934910ce17f439995032cee2484b2a85210ec21b4caa0831b127a16f42dd8c4c927b27e42dc8c3c8a43546cb05955506ba54543128521127a41fc24e848f161124f61968acd15ea2bfc57c955115b52486aa7907f2ad65504490831b093a2d6a490c49d1549219e433893d158e41fcaa08921093a123c6584ac793f22484aa08c0f18b61a94562c5b928e527e66528c1b19162ff46498c9903c21244a54493d927a41fcaa0849d15aa2b1c58c832d0ef22b740bb930e927b2b3457f8afd15ee1a942dc849128e5219e433893d20fe55040d18add1736125c5c4493d96be2ddc490c1a315b9219e54d8aa5153e125ca3a8a9a8ec336bc36982051ce91b4eb358db28a43219c578417980ee1d5c3a7892104da05e46af87330d32543c290812f0eb60aac1518dc3254a3eb2321d4bb0a470b941758c248a4301dc0bc87570e9e1ccc39b8695036609b4a8182a9049a2504b3b91a110ae033c9fd913b099a140a28fc14f0a0505e603b826d12421d8c3ab87610e9e17a40bc851f080657ec321951b2af2511c12591c71b85147e0bc80770c2e09b449096490496104c6e1921f1f7905e603b86170bfa06cc490875b05c60bdc178950f1eb605e412582472caa572c20980cf26920fcc36984cf1282147c290852318ae31b424b8c7e8a47189428192c7188e068c57d849d16291486312875b118e54fc6f09557034a2bc228fc077124206cc2fe861705ee0bc4a878f5b02f2092cae58413019e1d6c9a483f30da6133cb2a82e30c4a24f483f910f0a46005c993851f0a422b4c62381a3162524f6b1a8ffd15a6315a369c7570e9e1cd48aa8dcf0d2a0aa41ae913b28de3c24aac943913f2126c8f04521ab9e31fa28fc62528363ff44e18c83182a31bc57786d3287105e603b82f11eb6185c17b950f05c617a42fe81b304da24843ab874f0c4a100c321951b23ca3d7429195e50e6a45546e781792caa0aa4b3b80cf22764684264851f2bee57441968c4718161de40bb81a3261e2b1228fc51f0a422c343268add113e21342468c6a8a4706cc3ab872f282246840958197048e092cb15417980ee185c17b950f0bd206cc13684030c864794a8d82f11eb60b8c2fe89210eae1d3c31295e50e6a455449e82a9019e468489d84c902f257445698c7482f3374c0bb81790a4606ac0d295cd15a24c3c5604ad395ba1de432681a311322c5456988a90b7253ea7fec777283252f27adc26d1f59373e6e78f5b041607f47fe4f678eae1d3c39986951abe09b4b208fad00ca3d9a7dec6410eb6070cb208fad28720194a7e4fad8b3e07ca7b3c7630ec21d3c3ad951105ba0b7ca1c82a10b3e3d9c1264c0b95a60c6c6054df78bce47f44554de18eee494c3264c4795ba311a63acc7515d9374eae98b0c927b3e946e7820b21a1248649087570e9e24f43999503174f0aac097494585ce24ca49ec921049601da499cb4506362a52490c077017a1d5c3a7875b124224cc6af87330e6e093434c84cf0be609b4a878ba7025e0a8cb3c835d254a4d2449e894517c72d7c5bc82e7169124f6867954912792e9e03b89331abe1d5c3a787330d32543c136824d0be62484097923b1eb924ce49080770c4a17f42f48617174e5924ae48933082618f41f98be30d2a156c498964512852f8e3ab874f055e563439a94ff2be52e9e490840300ee06cc123826d174d2b76b3795e2927b41047b88df3178e40d2490c0770eae1d3c1718add12421cdc12684cf038a24f4afe8412928b552483f493d925e231c49e492185ee01dc56e84132b96091c30b82e305e224844a0c0ff1ba5248631285fd126624847c693272ba9248631289330eae1d3c49084cf0e6a1a545f19438926724cc4a28941125e482449e49218c4a1d6c867892126925522490c9211f82589a56ec0770eae1d3c56e859522ce1ccc2f4826d0806190a56ec0770eae1d3c56e8d5f0e66093434a81c50be609b4afd855b0b3a0eec88680132cee08da56ec2f700ee09b412386170bd2100c06780d32cf2546c1dd8add2822374e8d0946a95bb17f417187570c4a374c397829d055244347c68013002a554c42b91bb28de56d46f08add118e454440d889b2bba2c3256ecaa115ba2e526f0d20716d5374e3ab9411056a0bc48d0962895bb58dc94f49219bc258dcae9941b16d11cc6b218b6880ef2b746fb807682c316542bc85d680ef01dc0b096130bb63eb413b8add12420584ae4807721e2189456e951d2b42))) (q (ReplayFast.packedGroup 6 0x5b4e04983f507a1174e2a585430ba55b4625b9472ad9f12e40b18502ad9b199c2ed4d599ab20fc4887801100264fb41c556cb8cf25b262588438ab7f1abcadf56c789221b42b62c4e9118d4a3e0d38325251d49d693a80c2ad870a2c90e5279863649e2b60c13706460572b5fc1a509ae461c98e84aca96b55ac83f53cd841652d22bbc57727995af62a1923aa5ef02f413e45198a324bdab5dd2ef052d5ae63b58ccead6f150c30c56b58b36098c8b5478b89020e3a064c03b0f15030e0618177019155e63b88819103622a444d95790da15ace0c78312ab471dbc09c84e31a994d0605293412865542e10082050da10afe382950a857b1dacad1425b83c20af415f81810e8e096aa29c1f303e21524a295251a4a248e2b58c18f02cd5abe332861ea2e345c497a4173817257cc0b956ad82ea0312aa3c22f0122551ab55c6ff0e6d5aa61759150ad4f1a6437456a58d5e1baab51c77727fe568281dc42120755a863ad8ad305bd5a7e2f683d49a1f343c67446218aaa151c310569d838a0704126569bac0a4eb415752858c0a4a12b2cc5632cb13bae21f84571dd54d7e2b996990c312fa69af8be90c1232f2b4cc5490a821752b4bc54d0a8a1752b4ac54f0a8e1752b49c5550a8e1862b48c5530a8a1862a35c0ff28d554be0e2952ead1f4d2c8069034ad1b0ce43c386370ec95a2e35782dc851b0a3416c50c5a61a059a807cc99201d3ce679c8f41213a11348624f399e7211642219094a95f0bc481a547f893e1dcc2de82e903c251f4a3f88a502ea52bab44d5950e65594e34c9652aa7f01048884045808a54fab43c5730cbe186a974c57d278535ae2b2820b226a4ba46b54cdb99b6074a91ec4ef034a48f2b42c3390c7e1d92b41c1af02d949c60d29270ad0319e48d1567f89f2448ab2fc14d2cbd59f604983d2acf7043cb3cc1ad025559de1508312a67f4cfc38d55778f061dfc34f52c58e364b14abb56758af61862b38c2e7116559ae0a792b1086e59aab37c14f2cd71c2c18951818d5a4602b32cd330d95598e2c0835cacc315d434f563586a615ecb1a565f829200aab2ec2f7025d594e3be82f70dcd4c5e98b8340aaeb55d42ad564d8c064b22b24c1910999591637f84cca563053c95856438e061c1c2ad56418b2e1ac42ad56358bda156ab19c6550ec958c6289850f011e179c1e2562b8a921872b14c6ad0dc50db6289851106d91e2e070802a827701441b7408d8fc6023410d813b0f15171e36383a50b8d589e25a8439086a1ac49a4561f80fe451a992d4bf264a11e2b0bc78523ad182e38885670c15511605394449bef06f46fb442b835610aab05c03d00ba0222b03c3370d5e1d926bfc0991afd57e603495f8ac0717342e4855aabfb1ab437255fb9d7e3b341ca8eeeabf316941c553978d6a122299ec5490a821762181c13706064cf49cb55f782724e5aaf9c6810cfa1d92af5c6b10eca1a0424555e78b3607da33bc6770cea1d92af2c1a106560572aecc701062d57561938342a50f069c94355d1834e0c641a1524d814e4932ae6c77b2b99573e0da8781225e449c29a84f92c0957360d595d8ab971aac354855aab2b1844aca538789f6475a916c783245a1aa434886e4a08b069c9c35037a06e4114225902cab9304340da86af243a0bd409682a32715570617b85daab7f0bd48a255bb899e231aadac5d123594e1e9c380c6a2bf172c8af55a18eee4df2acbc3c907f9457e2e7916e8fe316e43b880a322c21fc48af558f87665252abfc77126fa21d443b88a911361b24abcc7470c9d55d601283d4a85f1a44a17407d88fe019c1c6407b8d5a1222000c07d000201eaab7c577221d556e5df82eb17ad55661c395652aa316843b2554fa34205a2aa4c57d221d54fe2c2910eaa631e1429a552f838609aaa91d1b104d554760d3951eaa2b16dca9894f6aa07018c1c45501834e0d0aa7ec0ff02dd53de3b895eaa88b18bc42e944504b152f69c380c493f327e485354bb8a9e548aa59c62b2a3d4a3e94780c8a95318ac94e549b8cf60a5a7b4cf69047e3e0294cc62b253105ae0c8816aa92b017c0445477a92a0d12a3ac04306bd51ce2fa83cea5cf1dd40d59151093e4b9aa38c5cd0b9245baa22c84d0fed4a763bc929d067d510e2b985490bd61b842ea5419848e3642a05c77728154e6e1df862b0ed6180c26f86f10c8e227c417884d095e4c9e0bf83eca02f035c06a9016952f0c7454b4e4d86a23932987cb5515360c6c5af530995ce30ac1918c68a56b2a645b6832316a52c6e18e8b1aa517312caba52538eee1db4642521f9946315c1948afaa41316ec32551fd891e2e2a8e6c1b301fe4e240b351a9a8e21b2242cc4d110b1088e11191cc8ad315c42b451558bfa580a8a1c7732afd44ee3b8956ea1d71bfc87551158df6556a878c6b329f9432e31792b4a1631acca7b50a58dfe4a2a81ac6b9296540362d2949aa00f044c9cd44a58a1e1292801c333261d3ff619c93089f7b56ec8d445958eae1d3c2ca8f5b1f7a1cca64acea11d2e0e5474a4c91992232842468c949fe3550424c85229f8f190431a82769f7b1a74b294c1dab8252fa5f1cbe3183a0ba41758c0e9ef35524b194f67a0823dc40ff8fc6983b30741728c5a9ebb0fdca224f5b8ca65922784cf090412080c7ac4f099f4e07ec7fc4e4d8b3a156a6e9c7730a51) (q (ReplayFast.packedGroup 6 0x42944db89512e3626bc13889c3292215142a9861ca733488449789c312a215142a9834f0a9a0d544e8861b0c0a03447178dd122ce58329c0c6032c1949169228166a493029431585b924914c1e16681f6932b0d4c1aa89952562275a95dc60527314aae9ff8524a5530ce4131948903391c567178dcf0e2a5952922c143052d364e1a983551b2543f6954934e8e9313d42738914865f0cbc31b874887d74a24983889c865f5c6c4d7835306aa1d2419789bf07d6264c95889b7077e421e1a7835106a63b2475d840b13560e4c76c43eb865e26fc3a483eb2702102c4d5834f29890fae19789bf11be5c6c4d78749069e0d441a983551d5627441f581a11206509c20589b713560efc76fc35920fa0da46b189b29d570d3c1a984f9081626dc4d587c1877e0d6475d43eb899e5c6c4d780a507d6240c92296c087d7133cb8d89af284e26dc1df92bb10d220fc87e9726865f237cb8d89af0aae15141a7835106a60d540d4972b099e3aac4db92b113263b7c19789d10eda1bcc1b9887311261f041f592ab13961a7c347871707b6421a955d71b0a3a1d2495585d108294aae3a48edf2e3626bc3e083eb0e8e5cac26788df03520cbc4e8876d06e621cc449887510b60d541a98eab136e4ac44c994f513064aacb8989b2a557123495554f58d5e53d23e0d72b099e237cb8d89af03520cbc4e8876d06e621cc449887106aa0d4c75589b72562264c3a480a50a2656249d086a10f82272cb9189b306d21a9c4d589830ba253d63c194f50c125c9aa7ac6f30e2e1a24a7a57238f825c4c4e547c186a25c8a197c35506a63aac4db92b113260cbc28b972b099e237c0d4971b135e1d24052851306721dfc88086ff12061d9409b87c113961dcc24d92712e4d1f06b0386ad130626cc24681070f813b7eb9584cf11be06a4b8d89af014a0d4c1aa8edf07c65cb43a083ed108a21c4293972f887e3b5ab96c8df2e3626bcb9584cf281b06a4b9083729d575cac26788df03525c6c4d780a5077e3aac2fe83e51dbf20e441f884510ee50341f64eabae3626bc1df8749069e0d4c13789512442395c76f82411d555cae7d78748ae53199476d572784de2542b90c8770f564dfab4bc48513651d263a4892ea84f13ec9a34749ae3626bc46f94270e92270c4e8876b0c064dcc9c3c89f0f5a030a3a4c9c3284e27443b5874911be5c6c4d7862b069e0d441a9835500e626acb9083bb0b525a5c301939b0c9e1e14b0b89b7112e4e1c26792b11126240c4c9972586464e62b90d71b0831509eb8d835306aa509c4db86ff098a13e420c5427ae364abe4d7834f06a60d541df8ed71db210fc75d47499386237cb8d89af014a008400c806d01121d244e892af136e509c4df9313120606841df80c7249e4a22a13d2af136e06a406387ab10ee134491c52af86a60d5437f84c5099e13e48c989be8e93270cb8d89af0c56144c1a8835306aa1daca1389b72562264c19786f32e424abc3a489cb2e471a84351934913655c863b59720a84f270cb8d89af0ed618ac3789427255e5c8644d86030c99509e4e189cb0b724e6a957c76b00da5c6c4d7862b0a260d5495796eb284e26cc17a898306621a9c3a4571b8c825c6aa13c76b06aa5bac4d9851100da0d4c3159427137e14541dc8697234e1bac30196070d424dcc4c1889511360cc49d087492e3f264c378971da56226daa13c0a50352031c3d588772472509c9a784cf136e4d1c48152af86a60d543a5874f0f0a1df4b8d89bf13a226bc0d480a5018e1eac43b9239284e133c26289b690970da4957849310955c6e1a8835301720ff2b8cc18904d55c5e1a883530c6a0ff2b8ac35106aa358ab89c3552dd540461aa8499093a123c50b96eb13f53ebe33297108e77404439d8faea02308ec1209010a7030d449c09713272a2432b89c40b120e0d3c1a8840512160d641b48eb8a7031e1c9c05347828a4d1a840c39d21015c461a783531db54af69bf92bd25d920ce05c8832ae1f0a2cb45570d84163df245bc6f124b21da43478865116d5c2e3018de0a68b06b49a24e579cae3982b11d623093212745cb55a5863a5692b84c49d18fd5c1e39687270ec95c1634d86e8ae070fc46c25701880a519aa41d48315355bfe2d086b9279d51fe352947ea4e304dc276831f24e15bf60d284d724155bee2d086ad279d0e9e1ac83a6adf317a42f58764aac3029c317944a989f1df43754b1baac22b7e58d8adf0652313a58dc31b16355bde0759126adeb3e2c7cf844d1e0d595e33c84389f23024404985fa8d2f1d6c3a786ea8ad3595c2b48f910abe3e3a348c6910d2e156ab79cfa70d823eaa998c18902593c7e99896f31e2e115c78f56f388b2116c82c50db867202c404b819ca067126c2468b8aa05740ac22090329e9b3cb42298f269e83436c7a084571e99436e22c846321b55bc6778843f1dd13b8e7758ee308963bcab77c5a10d5a0e3ab76cf2908b6429a218c6bf1fc9044e1a8837b0226121c218855a9a7b3dcc35f8f76947728fc1738a3a84370bec69e821a9adf0d7c6b7835cadd7043c3568486add3087413556bf82725afab73c1a509ae0dcab72c6072dc713b46f050498d1e4122a6cc1a929b15b8608694a0a9a71ae4a6956df89625812b5ac0612d695b761f89448adb717d425b83d4adb30fc4afc56d78b9a572ab6ad5f30871) (ReplayFast.packedGroup 6 0x270c755904f20263c5c22082a320b13aa61948f19140127c675489b3004e27c4194831b02a60d4c1aa8f19135326a495885089e331a64775c34f06aa287e7758ebd08823b1a4f8c02706520d4c1aa8a1f0f82123c50589dd07fe10844f88ead877e3b5a755c3551d553aa6b8a83551d523a044db8eab938610fc22b90151e320a8c8364e8182a60d4c1aa848d004e0c6c740899e9d53054c267835306aa27ec01389cb06362664740d2b10a05272e013877b1386272c4fb89d182725bf24e5c1a506a60d549588999026e482a4e1c34f06aa110c22c904e937f4224237907c936f0d3c1a88355209e11bc82549b386a20d54754846f1d5926be1df91769357068c09c815a934b1bc43b7871a901f203c9c24195832a1d924c9cee31d7d260e332827e8fcb1abc16d40d981b20bec14487e5233925ae0a1830e92a341741ca9070906f003c41b83c4920706e42b585e126ee075a424cef112a23afa423ceed10923afa2a9c90306aa154c7768ee306a625444238ef092a30f6c76c492f8772175a481c34f1d7d22f64e98415077e509c4eb484987b23b62423c6650e5e5a4230dc28b05b60b643aa96b28aa70d4c1aa83d9088a42f2245c7550e961b9a233c77d2b8d0f863bb95a10c564ffa0ddc593037503067a1844d218d02be3aa8732804f0f844df88471206069430d849908ce03044e8832f12d60d441a984ed0a4e21c44228027136e4bd44d780af1091009e1f0861b004e0e4423380c113a20d441a9848b032201dc1fe82730825009e30d832f12d6009c2a9834f06a60d541198951117a26dc9588993042e23261ac8e80917b0cbc4b588bd135e0f844df88471206069430d849909ae149c438884525e922f61f089bf108e240c0d2861b0932119c197896b0812270c316925e908f03044e88467108e26bc057835106a6212603b83fc908f0d4c06089d1214a26dc23381af07c226fc30d849907220cbc4b580270aa60fa446489930e024c0c0a188bd082608cc42392f523ce212442a892e91930cbc4b583530182274485288c9136d237e26994e4917b050cb41484786b2186e23389ab08060f844df850d08ce03044e8832f12d60ccc1aa89af014e4abc4db91011b26122c48184cf026a06140d2861b0a4e21c443987990f725c544d981071306021c41380ef02b1186e06089d10916063c1f089bf06a20d54246969687c3119c45e80c113a21f044db8467065e25ac20389af077e4bd4423883b11be240c270861b0bfa0d641f048df818227443e089b7065e25ac8d9899311931364a7248bd881a26aa233c32f04fa03044e888df1f5e22f446489af2e2e10040c88189032e26ac233848b86a60d54b224467818227444df8499099e06a4293887510aa0d64497887310760d441aa89b70a06059c4d280ef0eaa119c24584211365269606089d10efe1ccc2fe94da925f133c1a983550d121c9423584cd01de4f52464c8df117a26fc0d48faf099e03044e8877f065e25ac4978615119226dc97a94e5108a264c438870106e61ccc3b986991395232606089d10352133c1a983552562440437f890326fe264c09b80c113a21e9c3d587b910ee4b5c46489a50d32479a497c8df03520cbc4b5835306aa254496992bd0f4a085c422899325ea5c7245ecfaf018227442028eab135d15360d480c4818315342fe9711125e0304481870f0a0206b47ce454d917a270c7d7892f0e1e15342518500a10f06a43cdc79b06e5153649789bf09d622f44e1876d0182240c2a6835306aa26dc9588d75028a264c3aa874b210e0dcc91f88730642224c4a887170d121a3c4e580c112060cbc6b980270aa608dc3328667049a0a943725087833e3e7606089031dbf05146c4c0ff02cd22f638786452d2222f2497c0c11206509c4db8d89080a26bc1df840b125d362638789c32d22180c45ec0c112060d3c1aa860581fe3ce22a6c35306aa1bccb8f42bd89de06943b6848d24b24c7429440c18e1e03043329690818303044df81a50eda13dc0a9870f069e0d4c1aa8edb06e6141c43992b10f725b044c940c1865e25ac1a9835501820c8c4c992b1057a26bc20289c325b2101c46f42bd936e13dc197896b077e538c8bb40c1857a270c197896b080a26bc05384f7069e0d441a983550822102c46f89ab0342421c1df89b72562264cb6083590f763ae475f87ab0736030215ec32f12d64b6446f82bd080e26ba15ec32f12d64b6446f86030c5a1dac27b834f06a60d5493f89b72562264c15e88bf117a213444d90cb0c8e10344d5839507324272197d71b0a9a18144d7890313a236244e1862b0ed60cbc76f899309ee180c8c582bc9dbf18142a689d11b12270c1aa8353256226dc481832f2e3649fc4d7432f865e153430289d112060cac13689509b1309c41974605ae3626bc19786050f8226dc1df840d125f26bc1a7835106a60d5476f89aa8f8313e46c9461b869e0d4cb8884f90f8226da302c54d12065c6c4d7832f137e0694302895109da186c20789c30c56181c6f0461bae360cbc13884128c0b09b4197454d865e09b41978271065e2544a4889d113865c6c4d785450aa6186c0d7835306aa24bc910918d2562050c4db93990c0a15341a983bf273636247ce820925523a8a8c6c95113a2270c3b5862b13260c84a1a918d112e26dc4499347099e4aeaa48c32f06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5384a1f839d1fb526ce3c193d891cb1a9c47249a98c5a45c4aee4885814a2212295d0cb249e14aa4cfcd9f1b69202640487ca93331d5c39a4469884211a24cac6af05bd261e31594f692ef108423b817d248525ce3b9852492df1c048f349378d4a0b9c366491582721384488c3251a99243677f91f11d8d242e37981ab2b4923be18d834291d31dd4afa479f8f3e01e2472c42129a11d267608ee508963be2302ce0b1c2e0e5471645578b7a0ba4ac34545a7e24a32262c28b05590d56317934c86a70b9c973434f909a20bc1df932725010cbe1919212804f564c4394019ae2a006419796170a8a009c1a98a1a804f151400c832f2c2e23bc48a8027069e0d546c98a050842137484884570d3243221a9c019065e585c2a288ef122a009c1aa87491d5626dc21f9068865f009c477801906a60d544748557036a14d48ed840d08160ffc3a59691098a0cba2abc54511ca009a2a2c48d004f23bc48680190aae15141a983550c0a27ec0da8535004e54c43b3874b0f02068c4ff84c514021a7c4fb832909ea1a3cb3687be8c0b23bc4868019069e0d5430284e912162444848845721920aac151899f20d12446477890d09d2242c3028019069e10fc22090a305560a8c4cf9052921700641a78355120f439c7938443212123c60fe8e0691df0064a7e48ed887a3c8a474c48f09222772473c3292b4523861949210917b40ac22b843f2079036633980d88f8306b438fc16706a3063c096401980320d4424697150c0b126c4ff4351804e006438f835101fe0a7c90e848d2e2624dc486898705ca5b121a8c0272e260064267834f06aa1f04586869914024844194831d121a2664010c1ad24610066476802108da22f401085570032238469d8eea80331c7c00c843f08b20d441558eea86a30d5471f401980421c7c0138153003226dc755831b06a218148f988e88c0b1cbc470435186a60d544d44021ae2a239c4ea849d13fe00844868a132e2a3aa2010c9d500420d3c00c835106a6509c30289f7080a10441ac89e1077e41f41cd80891c09239eb8a840d0816239c4fe860507fe270c48648ed8f825c544fd47c18f822382474c77d0e661d54b2947c18e3e00648f9471f869e0d54476871f11c223a43e08491142e23bc3978b0d13663a0407f891491df0d4c1aa96910a1614042e88d7505ee469a3e0c8e90e3e1f02474c48d11d923962488a168f8340444ec471f8f8223b438f840b2d2223861a7835106aa238448589731d7923861a883551dd211bc76947c18e3e1f041ff88ed069e0d5448888e111ca2792470c8ed12220efc2488eeb0d32282a38fc8ed0e3e23bc47885fd121623a44b789db11c2180c4ef48f191da1c7c4778355120e2384b4896f111e123863e089d7077e123c470840713a5241e48888ec91d30d3c1a88907121623a44b9c46f1d7125be1a7835106a60d544df490b87b62442483c35111e20e4c76948f1869e0d441aa909508de4212477c411091e238238fc8ed0e3e11b445e48e9869e0d441aa8ecb07263af238fc8ed1222054c38f834f06aa275c28488e588423bac75e872f07b65bc238fc4a30f82509c4728911091e0684267899513be0c8c37996c11dd627a43de868907b622fc38f48e5891e241a197c32f121627b447289f4865f0cbc47488ef11e20efc30189f0865f0cbc1df891186a20d4c1aa8ec908de3b5a197c911141e0cbc50448edae2a23b2197d2d925960cbc4b948e591ca4b64965832f12dd23b61a7835306aa25dc4fd88ed121a509c4fb8605080a102c4f089d5077e0d64844844301fe3c82302d31314020d3c1aa89fd2d2218124e1c9c313c123b64bb89fb11da0a044e589d5093a27fc4cf8a13939627541ac89e9869e3a9a4e5c40b13fa103447389c307fe27824e1c1a10c560294b5c80c514021e943e0884513ee0efc944497791da0a04267849b13fe25dc48689cb133f009c1948a010d320bdc1574977893627fc476828101fe0bdc15648edae2a270c476890d12ee28044cf8027063a23f44cc499f804e267c4bb8a01099e27a4a1389f70de20efc4f08407080a239c4fe81a72c99267e1a7835306aa267a4f4c1ad12ee35dc6c4499fa0c610fc826497781fe4c4c4fd849b13fe0d3c1aa8699161923f60d68f1691db5c544e188bd06a60d544d988ed091a140450d92b1133e0c7401348ed86a6270cb8a88bd11fa42941a78355202212344ec8a050842009c6358a131d760efc4f4840311da25dc1ed8ebc92ef069c1a990a5140a0efc4f4971b12ee028c316877923113aee1a983551dad31ae1a9835508023ab44f4491d814a49aa47ec48d122922f61a98355117a4c4c3e08911091e108448383ff1d5a242a45ec35306aa22f448e9427091e283c4ef842107fe3ab44fa48bd93660d4c1aa88bd0a124ac4013831d11f922f61a98355284e31ac4eb8ebb082210142478421117a3b5a78bc0ff24613aee6359691069e0d54247860513b5275e24789d698d7509c1a7835508160ffcb488c6b1d762824302c6030c093aee1aa83bf13da10843018ee898d70d4c1aa89f10c0631ac76b49f186a20d4c1aa90bf08de42aa4e1c9f1092227c4b8a89c3093627ea4e1c34f06a60d544e18a010f8227dc24e89d507fe27841df972f1d75270e4e18eab8652009a4f8d71513e227fc4e18ea99d52009a4e1c34f06aa) (ReplayFast.packedGroup 6 0x236a338c1c1038a357a337c13d0a8a23dc71684188abf031c0e381c103860714315943326e64a2493e864f069216a42af85ad040a3d3c7a88df70cde19c44404e2da4221dec2a281c3038a18dc13786650cce09ac04e92a10a8a133c47b801f004a155400b88d111a638b44f68089076e0f4c76d4e2d8382070cb254e17826e498a705c91306362672702cfcb208e07fc7ba46498c9249849fc4d939d1208f472f4a1b91c627bc4a78901063e26424f7c9ef11ea0c6c4a649ef86320c9447d49ed838207144cf49eb814a286a4f1c1a72bc526de99088ac930b253c4e783211321259e4af89c106322682498c2eb0b72272a471c1c7038a0c3c18881910eae54ba15dc4dd117504f62a288f703860714498896704de18dc135809d032204f447188d0827b155401283d3027a007c00b8985057624aa4c2c555004a0f4c0e381c5034e238c48f92fd018a251c3d287ab21d65764422881b1272249c1df95d112f71d041f648e3803e005c15dc40b0112199c66f413d838e070c0e288e312ae26b40d380c5065a4bf43d287ab13e6203440d90eb2bb2278c4cb850f027a1be4ae883190f860c043ba833d057627bc17187e51309259e49885470aaa259c30c93130bfa071c0e285470aaa18647c6897b0f02070c2a789b713d627b466f91670e6a14d43ab971899bf07040e18c6bac96599a4f6c5470aaa18642ac8029002e1cbc27c910d08723b8c0e081c31cda369c0fe8e5293d7151c2aa86190ab200a400b812523b61cbc27c910d087203024dbc5470aaa18640e381c123b61cbc15749ab85ca31aa4bece691c9e07f46d1497b927e234449588f3124e0c6c4bd4967ad3a259a4bcc19704d525c60d394b292cf24c42aa88f7004a0f4c2a3861d12ce25c44be9313135626dc4bc88f4936f23dc0d0897912ae256c31580a5077e4b524d5c8d312f3181c4bc497b834e25ec9ce497d8a8e005c27c910d1db525c62aa85470c3a00941e989eb12be156401481c10a8e071400b910d10923b6c807843f09f2281c21c8eac92cf07040e2896712be2874304897492cf259c4bc897092f70274a8f86252a5d25e60e081c512eb3a2c730823b1d6925c64b388f711a6255c4b180a50ed64dcc44f88a1109a207c94483bf12b6276c4a6894f12d30c74a8049318aaa23dc01283d304e202b413689312a5d259e303860312c524c62aa85470c3a007c0e0854f038a005c20680d11eba443c2eb884912ce24c448f893f201e181c1d08db492cf070472b85590a8e15540e1854f038a38bc4aa895f2a4e16ec6d981fd136d25261378416924717f412648f781721904a9743eb877e0faa13dc66504f51c660e18e6b03fe3aca2a2c7190a8a23562a385551b0d1c6638c81c1038a15146af89488e3315144a4896906320c9c4b38c9712f9151646a88f712d225c44be83290e3225d42a2801f0382070c00b827312465a7432f9655081602224b8c54512db07040e289648e3315140e081c50e3225f44b2c61504991c664b488d511ee068c0e381c5065213bc38c896706221bbc96485fd2d3923562a2896511aa1854278897c91ab151c00b854512e225d44b284cf0816443c4b68555004a10141e9897911aa007c0e081c30cce27b44918e2f00e60f741ef8e0492e32594267854509d6134c4be89710efe1854b55497984e615124b2c97b12ce1c662a2896904e623540d3854512d25a742fe861512fa0c7437992c88a8b071c0e0854512ca1c6447b496592ca325c4b3854512d225e43bc81c70382068c18d82b5055e03bc1718341103a1ef490a84cf12ca15144b48d7509c225d44b88781134b1bfc39a496592fa25a44b288f70652068c2a281c703822694a55881d0f7a0ad40778cdf12ce276c4b884e31355337e4b484f5242926962a281c70382337a4b2c545038e070438cc0ff056915164b4896512fa1514194831d11ee25ec4b3454592f225944be868912d21de42a288f712f6259c30186f30e32230440f93f9038e07041718d4c8a8b25944be868912d215144b88d93134915164b4897912ca25f4344877913b6259c37984f50a89364e460881f2519269627189a492f7071c0e2896a92cb25ec47b897912ca25a40e381c1038a3e344b3892304fa49e4126881b0bfa226c6ba8975081a48244b64d7589da48424bdc27d12f225940e081c30a9e071412689230e5e5a0c068965522ce466a4b2c68912d21de40e381c1038a3e344b3831b11ee1a644bd80ff055a0b8c178896512461a942dc86cb1162207c8a8897509fe05ba6a6c0ff055932d633385d493b7053c4ed4c97838e07147c64c6b92fe49e447c4b0d8c7609aa50dc7752089285e01d949494271dcca3e4a0f80324732505c6412aa52826102820b1eb1281612e82769403328c57d84e3192d27feb7f914493fb18dcb5049fb8b1e15940ff85c491971aac2d340c19e66232c58680c082d706240b549f7807e02224fac76f27e20cfa4f8c48f109127b6044803f2e5127a627788c693cb140c76d49e180321c143849602887b114c228843d212d277e26e84f509d232d24eec1a50346068453b49db838e0714385831693b307040e2827513af199412649d5834a13b491944c7899a131c37f850a93a700640cb80b3016e04c4064812c93971de4a0249c38ae618622a9cea1072a3a5a00cc0190aa526fe27288c6936f)) (q (ReplayFast.packedGroup 6 0x7144eb43e184e60f823fac5470a9e10346684005800a04f41278275082209da002c005027a093c3fa894f12c6247c4a6895d0ede0c743f7881522f21c7413a88eb249a23da475d179027a23ac487d2ed11ef10244ab48eb838e070c09e81e112962574286825327421a8408682e091b71a84a9947f58382151c2aa81c5049a1fd443dc13d049e21b6332827c8feb09cc30c47e7838e070c19f87ef05c6236c49d4793827a070c0f095bf12951c7609e808f849e09da002c13d038e07144ed8311061e238c377813502861c744e78947131e283448d82e503460784002808f0a6f1384257408f827a21a443687f5103e49348a895e313e628642028a1c800b1c744a388e3131e04f40f081c31cd61c744a388e3131e071409e81e10386399438e89cf038e251c471898f027a078417281c30bce023c00287931cce39a473d8537055238d23c9c1c10386392a002c2f9233a1f8c3e487e70f261c744a388e3131e04f40f081c10386392c0e381c310f60014733471d8032071c0e2830f02861c7447588e311ee243c48082e5027a276c0f082f90ab2151c2aa854f2aea071c0e081c3038a392c7338e651ce225ec73485e7011e1f9c3f185370f261f2471a82a91cf6001443d490f827a071c0e2830f02861c7447588e311ee07844ed82f90382070c194894f049a243c72581c7038607147338e651ce225ec2f3808f0fc614dc3e48e351aae5044736497b83860714732919d1ce1243e00c85590a8e15542a7957491ef260419488f891d724ac19488f28e3b04f4475871d03c2243c48f48eb838e0714187814306221bbc47189db038226044a5898911ee23e238ec1c7038a0c3c0a189db11d61c74487c1c7038a0c3c0a183110dde276c0e0892b127223cc47bc1a309c6248c964471d93b6071c0e283110dde0c3c0a181c3038204d42a388f71202243c3b782e5067e207440b882f1126136c4fa871d25021a241ed82b524763f3a4aac1a3259123de27a81c31fae276c0e381c5061e050c28448eb929e256cad188f491c7071c0e181c506220c3c3aa94c091a3248c6f0488592d6246a310c65f1abd157e3108d5e8a8b19946af43e18382151c2aa81c50c32093209ec13d07c226ec471813d07c2070c2a288d104e223ac0d388f713ce029449d86670abe221400f81c1038a005c4aa806d01120edc8b48c990f4a0f6c422897b2541238e09e83e103861514468827111d6069c49d86670cca221447b89e7003e07040128555002e38bc0368089076e45a43d583d31036395c77d8209067923462af8885027a151447b83e113ce071c0e18a110c5624ec468929d05c6236e17291ff131523461f0813d0c0e28422afc32d110a04f42a288f707c2279c289895d04da23ac05281a704de28443bc9277103a205440d87ad109a226c2af893a910b0f8409e854511ee238c4ce89bb06322574136826f08310f862a283e1015a09b4a97888511c6234403b898491a3234418c832700ee269a468c94d063a01dc4b14885910a15141f080ad2a5e1894068826d04e223444af894f0eee1fbc40d889b0c9e16a466f48d191a215141f0826d04e207042a38555038a187429048d1910a0f842a281c3038a0344136827111ee07042a380250aaa153c46889c111b60f4c30e86071c5e37441da9167201e26ae22b890c91b707042a381c30a9e175cb2a48d18a8a0f84056952f01a209b4138854711a254344f648d18a8a0f843f7881b113648443bd8885015a54bc31280d104da09c447b88d10c9e00942aa83d309a613b42758a07122e429450e48d18382151c0e181c50b52081410589552a1a3d7a442c54507c202b4a97862504da09c449f891f1256238c0d5892706321296303951e87c30f8476583e111a206a42528a0312550f8625289ab110a16a43338a15094a151447b88db135a0f844e04885894a26ac0e081c31d56370c171948d11b606a42a288f7135a3aa44e087772b4218ac44288771412499a755c4a51356151447b81c1038601b4784948d11b626b40d488851d521ddc4e04cb59e123d9a50dc2011eb126ae2a288e3196a1294755877b2b3221f440f89ab0c8a286c8a849ab838e07040e1915110d60b8c3f2898d055a03fc4d54eab8a8a32d425288f711b626b475589c12e425682755c54511c6071c0e0826f0cce261434c82af056a049466f4cb5894a151447b8ebb1d563b2c65a84a50382070c0d5877b0a5a21f440f8f0922a13b2e2a288e3027a23dc495892708320c64137891e9d5732d425281c703863aac4958943291a0b8c17391ff124932d62a3854f19693aae252854511ee07040e18eab1b860b8ca468ebb91b626b44e3972129b13ab62dc864e9d57129409e854511ee07040e1806d1e12523446d89ad138e06a4754913b110938b61788d89838e070c8ff4a1b838e07040e182e305ca0ab48ff898d04de03fc50d44a58a8a129409e88f70386071420c863704de09ac50d866f832206246c444a58a1a04f42a288f7038619bc71681a9135a24ac0528eab083627043bb862b1d763ab403683b3249245a44e387a50f5656fc03d884510ee26044d8928924720cc408386a7077a133c3cc8881094a04d437784cb13693aeeb4a83b100f612344d8407b821e01ea756c66f125607040e196549d5719bc754c1c50a8a09bc4a78e818cca07046af4e2d8cde) (q (ReplayFast.packedGroup 6 0x15540028029011e06bc0bb88d5042e13f4aba8017221a395c06881c3038a199c5638dc3129e257417189be842f05bc0b690f31db648dc39c4177811e00a40028273048605dc0bd90a501a2085c4e08a07030609449f28a1084a309cc002802902f6429450381c1038613fc3fa84d91b9d085e01480d1000a05ec85281c1038a09342fe813d0c5a060c10b87f519bd085e56e89bb136a134c6f0417b8032001401485590a8e15542a790f32aea13f4b414177827a023c139817b138218b4121818302ee07040e2824d0bfa071c0e182170eee400c4c094d3021a56fc17089b1138e1a8424a8ac4842f00a410b800482f704f40d582510c5a05ea128c029011e09cc0029313142105ee19d8177048600a400281c1038a09342fe81c71f1a04f4801931302ee04f4aee889522f2095c19d81ab02f60ccc0e381c3133a262c17e810d05c21a842ee42438052023c00281c1038a09342fe8273027a24fc495862d03062b740d593131275085e98989ba83070b8c01481c703823532047c2ff027a093c4ec4029827a093c047827d042e00a40e381c5000a3e3448088eb13dd023e0148901011e085c0c181c7038a00147c687f513dd085e0c1808f042e1fd410b88eb042e5a7409e8029122e18b446781830b5217f448081a72b89060e0148183048607040e180d12caa23ca121c183048623ac10bc029038e07140028f8d11f604f447a82171211090e01488cf0306071c0e280051f1a23ec09e89170c5a24040d39277102a45e48c7821710f623d20c1c0291202023c0c181c7038a00147c680290382070c4f78273122e23cc0688dc3027a151c0e18017081a0bc4886890511f216ec1ac96208307071c0e280051f1a00a409e824f04aa2402014c13d030609ec47580288307060c0148273038a04f40e08243125619c449f4243830600140e381c51f1a249c18d892a830700a404787f501a2337a014c08f0052104438e40298052071c0e280051f1a04f446983e111ad00a612981c7038a00147c681c10c4223ac0148545129900a631088eb0fce0944129808f048604e4287813d0342028c0e381c5000a3e3419980290f32060c3f288150fee20444a59501067a453c3a082b9117100a625181c70386040c014894b05e20b62014c1030ab200a40838959081610e420294bb09091f9e3108251011e23ac002888504861f9c4ad4243834204f405181c1038a31341214885800a071c0e28f8d13361f9e33287188fcb04f40518333038e070c3cc8183102a1fdca80833d0e821dd417182570fca268c10b89608e331e0496f425184a2071c0e280051f1a264409e894f07c3085c4424253817a094c18d831f07c2253a17fc13d04f7093c13e425591ee27ba129c1c7038a00147c6899113de094605e83e0811f023c12882551375023e3f382ff04a6094404781c7038a00147c6813d06660704705850d0e321dec12685fd04f623ec48b82fd0c5a177435086a52ca6246213dc13d063609ec4d047e791d6094217fc2ff13020bc46c489808c4304f412792f685ff18840e2800504a6071c7c6831b1c5a25fa12ac00504aa17f430a82fe8f271fbc8bd82588e3306ac0d289008ce318b412685fd253d094e33882511376244c0e381c5000a3e344ce808f027a07040e18e6b049a094c30a8a1110f649e2338c251000a04f412781c1038a19c44b2827c8ce3094409e827304aa17f417f81ab242213b448b862d2a3d0bfe09e89011382069413d4255ad3a094612a8251038e07140028f8d13de253a128c25512ba23d40d281c7038a00147c6894d026e023c38c81c7038a00147c6894d03823dac17f813d03863d5412882530ce2252c4a7850d027a0ccc0e381c30ef61fbc40e88150306236c44046718ce204f238cc25512ba23d40d2891b027a1c640e381c329a625644a7891f03f607fc3c98961092a57b238cc94b0ce3078448f455f8abe04f212ac08f027a085c12a87e7038e07140028f8d0e3a249c338865f0e311f9e12a81c11ca109560e381c5000a3e3409e821711f60c944c8408f827a07040e2808f04aa24044dd81a511d6270431684ed11a1095604781c5000a07044b2825512120c6c479808f0382071448b8923027a18b448981ab15ba0b94310ce2d11f1023e04781c7038a00147c6813d049e253c4ae827504ee27bc3bd87e7102a45e4487427b8c5a5b8a12ac08f038e07140028f8d129a26740e381c5000a3e3447d83e1038e07140028f8d132204f413989a1124e18b40d284ed230e502c463887104060952047c1c7038a00147c68239011e26444f781c5027a071c0028f8d0472093c493827b04ed023e442808e84f707140e08f6303863edc0ff86212011023e13d8913027a238c11c808e91c708e40e381c5000a3e3409e890113de1fbc40a917925da238a13dc27b110a24024a3c1c51d1524260e28e7e910b071418f8e7e84f708e40e381c5000a3e3409e824f038227bc13d8d5e8abf093c13a4005800a221411c81c1038a157a471c4091211221644280050472071c0e28327065626144b58900910b00140e381c5139e238c18c8325110a269a471c005027a08e40e08555038a251c48d81e1131e238c4d382171ec607fc80496871abd246e0e18e6a90f7206c44d81c1038a248caee43e18382071443d824c800b04f4127800507c223de13e88eb8382) (ReplayFast.packedGroup 6 0x339e0c693608feb06343fa4cdf831a3ff2668c18d25e1330e0c691d0993306348e34bc7831a44c2370c18d0dc11efe0c687be958f06348924ac5831a453250ec18d223d036e0c680da8ecb06343b2419d831a067250cc76929d5284609b86f3267d28360d1831b262e4852503c1ad23aa04b2501c2eb0936506a4fac8d50dcd27ce0c68961071527be3c29628831b063468c49a18cce570228dc66726b1145e0f094448a2b0bac636418d9a26063428b85150a360edca0e418d831a35ea253c54b0a86175a0c6c4a7031a340a400c7cb0f22200228bc9a11a3e145428b93d3281127b612e824c93cf150c2ea44a79af2129c6c08d39087e4f5c6c744a79af2115c22084a71a69276e01893ea93b300c40fe938e939f0bac57049c78062013c0fe80789383008c11a49bba0662e5a4dad22903ed26c62cd85d6935f197c8dc49ada686326a4d4c46f2291269e2db85bb154926364c68b008f27199c8fa40a7814e18bc3c949a38aa2150c30e49a1a7c2268c28a851b1342104c1db8cc2934326844d3941119cd269e077806d2811268e33289a1934234ac1ee8d0c9343503c68183df1a55267624d91f890730d7c1ae80110a7e0e2a257c139077e0f8c41c884510ca0fb43a284ae933713ac46341738c82146c19c8172932f08241038db28c7b1d6c3a7863d0c7226464c286e68abf35a42af498f83f235c40ff8d40931b55cc572498b8d4e53424c4c6632c65261634d86930ab52606275921092ff1dac30193a292f71ab4373496d8eee193a4b5c06d025d25a6276943692cf1ee4af2496587263b424b1c67102552586033944092bf173c2e5855a92bb053c385951292b7053c385938d086e0c4a0b4c7f502d1256604c85f90465255e05281a725420efc4a7c0c50e824be43d2494d835a47640b3494b880a101c13f44a58c5612924a3c0b7005524fe178932a9277051427e931e92730c949084935921208946b0855a925f0c5c0ce8269246924ae0d696b0924f52dc7d04925a36209bc9fd453d8a7a0dc2491c0ab0055247e37f87328ff31fe4458434f89be18ac1a7491b834a5b9248cc48d14291f5e275970a83771f5c0dd49178b36070c2ba86db224a19dc2fb855a9227166c497490f805e01e2348c59d2aa1006600c869092130064aca4905803256c2480c0192dad032600c80c891f70064b4448f98032590a47bc0192c8123ce00c965e91d7006486248e380324c3246fc01922bd236e00c947091af006491648d58032572a469c019256d234600c9610919f0064b1e48c9803256a245cc0192b21223e00c9520910b0064a1c487b8032511a41ac0192711204600c937481ef006407b47f7803246aa3fac01926651f9e00c92008fcb00648ab47bf803246123c5c01922dd1c7600c91048ce3006488146238032188a015c0190055156e00c855a8c9316dc9c946218a8e153c41a455f83f2351c1018d3e8aaf17442aac6ad2359151673481ff1d4106560c9819489c71dbc4b443e189be26ba1aac6a50aad0cee0529286805300a46eb408f8ab2023a199c2f32e1d0bfe3bd959885fb16843c542e18ae2596214ac10b2c3d0a3601e81dc84f71454b46411182220a3212ac2471b15094e354942e84a31dec9294243875a356210bc019049e04f491141839fe232420bdc4e30f7d05de2498354827f1dbca7640fb8ed2223a047c6b3052900a61038fc8804b082c5e3401f827e03ea00bc77529f500160e28005011e3a040bd4005800a247c0bd80250812023c00f81c10386005c333840101125952002c00512da05ea012c17b000a07040e28965000a00a42aa802507a642940bd8177027a255c4ad88df12ba06c427f8665042d05ee17f81770052001409e8333038e07040e181c503061c740bd824d214a17f4129892b127e249449c862d0ef2534c128850f0df224d4121894284a7023c0e18e6b011e0704728871d0382071412685fd0306023c0fd81ff04a60944b4a8eb284a704f44c0898d0c5a1922128c1c32b7d060e09e824f04ee04f404781c30306078473541838382071412685fd011e04f4495893f0c5a060c94e42438d4617720bbc24302ee157a121c1c7038a00147c6817711ae023c09e81c1049a17f430a89a10c5a54744c84177827a071c0e280051f1a05dc4d08991011e00a42a380250aaa005c121899d09fe101c20683d3132e443c85290651352266a121c13d038e07140028f8d02ee26844c8862d005206bc047855503564844a8f84cf0bfa085a0bbc1c7038a00147c6808f005200942aa8411081226741e98991214a266c2699210811f05dc0e381c5000a3e34128894d04a60bec2aa85470486191430e8029011e06bc09e85590a9e005c10b84cf09fa44344ad94e512ae100c464952684a705dc12885550a8e090c322861d038e07140028f8d129a00a404781af027a15642a78017042e133c27e910d12b653944ab84032a4e0d647474251848619140bb81c10a8e155430e8607128e08ec73042438486094449f808f0052071c0e280051f1a00942aa841108120f4c8528927027a0c644dd89ad11be26d2128c24302ee023c01481c7038a00147c6813d004a15544a6895f082210244ae895707a6429446f8938848705dc014808f035e00142aa88d5042e094427f824284a305dc0e381c5000a3e344b34243803207042ac854f0a8e)))) (q (q (ReplayFast.packedGroup 6 0x1bb40a18ff11abd27ce1718d93246227ca11ed00f221e08f40028179008e07c400d8962847b08e407f8c4d1abe08f45da510fa01e364c6cfc8571ef214826c9c2e301fe27ce4f9926a999348046644ccb96a22db41738b9e999308bc29081831ef127ce11e8d9f0746364a11ecdb507463bea117cea31c9e08f473e414b81a619a432d8667019e03441388411081e102411c8cc913e649e4887822f1996052c35d4ccb866a07143b28ac5061a0c242c0819d023a0ad20a5c22f066a444c0a5925293e70b8c11c89f303260cd466592431c5e2ee4a35926a93e70b8c11c925f13e61524119801b029607c40ce91131c5e51244a08bb924d527ce11c925f05c607cc717927d061a1c044f99113177225048ab527d85c61d94a3d926b17721204ab48ecb0e664022717d6551c5e0904b258d9aa4d72d7c5ba96c51535497e11885490bee49ac3b24cc98812103c13880d1019e199c32d866901a6071411c8cc924f2443c117833524021aec56287650b020c24157520181a603448b94cc98472447492f9243066a33242a4869104660c3400d91130711332614a838a8abf370c2af925d19920c348b7422f846208bc2a09200a21f14fc2a4910ea4f315442a1910ea4d708c46ac855124cf043c35d525f9772497a92ecdc30abe497292fcbe32971497664c81f2a4a708cc2a0835ca493165c35d4ae386320c9c571431f864a0cac18f8c34a48708c411785492a6948f691e8c5d064230a291fc77f0e6548f61938319187d326e33b8d030569323634182ae97ff30f45ff8c9b29ca323291ac6b305b948ce35992a4a45b065c99852238086552205ac189032e02d4098812d00760222887d537221d488623e8764a42717ec2ad5007812a08d2089d4290226401a384c7090e0a257a905c5730c3948263b886d0a2ab15b42b891551f693d1e84e8f46911f040444752059b5e56ac76652018026443a8f8c6ad08cd47563ad874f0dcd4746b7b912e9f3316649cb4ac5866a1d945628f98a39b1d7c0cc848891ef17ec47b51ab8eaa46aa8e3c8d50dc546ce277959aa35717ec359519d8e1652728c6c5a70ab5462e1678764a31325841c751859a7e46ea8bbceef0d823bca8b8c961071926ee90289baa2df01940f84d8b9b163b6a8b3c6a52ce144a63598764831b0a2c0c64bb9a2522ee41d195d6a2bf152c8dd51579ef22d7c5bd948316e9453e3be8d1ea29b0bc49525131993207da894ceb91d860e746d3512588be375a88fcdd708c647aa257c4e1095d44162f58f998e0a156a28cc5190d6a156a4eac17f13a925964b28eb907323b0a4b2c39f12c93e167cc8f8507323e3a7ccc39f07263e62881c4631de544061bd85a680f3508c03c50f3ab0636ba874c401244d436e77686c71de943267518e9907ba3a7a216c8f90859431669f90bf99ce46ea855ce9d0d7e3a8271ece3b1c8e0f6c71e50a5963a139c58a50a388c6118484c509d88b2116c22a90a2a12b1a441c546b38d6e1acc2ad5091846a154414b50898bea1d927cbcf4121390e567d38f8b072a3e5a6d4c3a5073236a2842c189032e3c84094507d800a1e2c81e50619aae0ac2240c067090140866f6901d0742408282ac0910175409e7e49026a097418482a8399209541861c9839f20c141ee3c1898520e7235437250699dde54e475f5027a04e409435f9020a0cb40f43aa8c4ea0c7447442450578b464c1a7e4cfc91d6541360ef81f91a060b4c6bd855aa08f131c281503d8d3240ce3be8732a0571d543a586e49fe340547f88ae4a02b0c9c1928b00a0272dac24a8b62a02319e48df5009a8ca0c941938aa6a0070a4401547bf91aa1efa7fec3fd08313fc61958c5c9faf049c08f819c9f97546c43d4fc98d823ada7dbd1ad0dd215ec46a474391c60672239c0df005505f643a887110b6219423984750e8605f425648a38ce2228a264c8f309913d0e9a48f429f5f026c0154f9da71a4fea311c62309093dd63af87530dcd3dae04b80931a313d9e183824c9d073954769823d1d053d8e32c9524898313040ca4f5d861a08d2649cc930689132e47c84ca9eb30c3411b4f518dfe05424f0c33513c21d927a7c2411de13d0ea788bd7179e12545e94f3b89de135457c41478296051c0154f35a5162ed424f8bba890312049964f33812e0f52796c31914293c9e19b810d03393c8e96396049e4303e408082169e3306cc056819c8e0f0f1c383964907f93c2617891c09dd723cc0ce4ee98f0213e429a4ecbac9e04c2755c47d096612d47554ebba65e51d40954eab8eca25847ae4a1989ea2862754d4a305d65292747c1b5021e04b2745c7f71d03085c1354e7f84ba2562735c2ab20f6466482b845720e5019603280610339399e8ff8e65a06a10da705c03d2781375e6eb8e0b1e7611747914e0b888a111c7964dd79e6a3d1a6e8c0950339363e37983232479362e1e983d10bea13226c4c6ad0dd524be1d98488831b06344974961831a258248bc18d122d1a460c6869082d306340b44989831a26226c0c18d21b535ee0c696f89af30634b6a4d71831a4d126b4c18d2e0d35660c695469aaf0634b5d4d4d831a5a126a3c18d2bdd35060c695ea9a7f0634af94677831a19da69cc18d2ab134d60c6925c9a570634a214d1f831a581a68cc18d2251344e0c690e89a1b0634a2846ed831a1bb2681c18d25dd) (q (ReplayFast.packedGroup 6 0x126424d8bd6976f01fc053827302962ef45db8f43029609cc6ec80a717620bac0d58345103a21e480f4bb780fe06cc053814b04e6001450780ff104e2ebcae68be7063a48c45db4bbd80fe029c139814b12323d0c5d8849f081e371a5d8cabd06522faa5d1c31b1779246600281b3141e03fc495812a80ff199c002807f11af0bdc46b449397a62e8c5d58bcd22a207848bd407f8f06029c0a58273081e01fc6e3849312320b8c17286eb0d5e2ec248ccf4303561dec8a8881d10f22462249c14b04e6029c7a1878309262f8435682f70dd501fe03f929ca55f03fc4a640cbab9a2f9a03fc1b3019601fa954ca0f253b03fcb2e528791b648fc68a8ac6a5031c0491f5025ab9a2f9280fc2730296246246bc8d720c940762048bc09e87537c5f34be1956a0ca45f04dd98eea1dbc5f54dc797b20ca45584919a3f2532455f40a7814e09cc0a58411165e103c5938499029609cc0538a151649029e33380d1014e3d0c0a582731232208e4118bae923309cc7a180d11c064664138814b017a37b4812901d040a00cc1d18fc3201a407c02880750f3a001c9dd846d081e104448c4d939b26081c1008f549b27371c0fd8dd8814f199c3c18f4304e209cc0a5840f01a2380c8cc84110812196c94080a71b26347a940d2872969380e940929d1f02081c701529d841208346e35281a04a3db41058dec9fb349fc70182011fb149fe10682031bb1343e6878f6d1eaa080c7c04d0f9a1e08240fd8fd89e8709c4139814b25021024207841101a2034c333927f021a04ac1529655201a0b347a190712e1a37fa5efd34b17b923de3aa88f697bb2f7c5f2849117b92f7e24d848d17bd4a2608080f900554a06138827302961024207841101a2199c9405287a01a59548cc9568a5030bd493fc0a72ad246646af9654814f2efc5d18bab17a6029c5e6517ba2f6493293ec1b304e6052c2088b2f092a127c5958b27010e45ca86fc273029609c486f8b1ea4f3104459750df83be49342048b28975f437c5e482e5175d49167b89041041637ca3e6c7cd03ad313e10381fb1bbd24665df8bd312322f3a46bc8d70d56313a64cc1df03e62f460fc8c9891cf2f645df8ab111ce2f42481c34b12053a1e5bd8b7509de2a6a687cfc303fe409211dc23b1d0d1c760c7809b0e39338e145830e93130ad441ac4370181198e36b927886170c2c07382968c27184c30686630cbe2354839872313111d766878ce282db3abc742823b1cb5020e4798f3280ff001403f8083106a23ac0b6812502361d743754cc7a48a0ad2437ccc710dd49e66bd8984a4bf0784926525d85164532929c4e909ce2a9a474cb67172e2d5c4748aa0a48745cc7bc523d8cee1a7a0a5c6650295480661182e518e135066a093970ab5467601c8e4e806f00dc71946b58d6a169a880c6b522013f167e28f6f03fe40c28c5c20304123d5a2a2c5451c9d029e0f080a6a2af001400c8732a2672a9454a82e7153128065008f3b221f13a45804b1189a22c42821c067021e0e3a810c9bb0a410b2e0c782cb036645ba7a7ce5b1e9e3aba73ece7d047e3a4a571c53f0a961a7a56cc4bb0a090c86338802b01b604b218fc31f15c62b641908af2a00b45447b4cd3314252e9e1208e9282f32d7c50a8b748297199c0a58ba702f139ae5af95cd16e9364e179902b054248725d3c783174d33664cf8c4d1df60e942904ba78d5e0bcc375417982960bdc0bc866701a2052c5d386e89993071408e80db008606740358095005518266268efa830708341038f691df505e60c1866701a209c40bc814b0f061044207852105ee1bac8d386ad24ba157e5b8848d16e9060e069866701a209c4204911d02f2052c3c18411081e08e417b86eb0abe1ba43568b752cc62dc4246884882f3052c207840901a2199c3c182f70dd61ba48d3875f0d5a598c69c8bb88297103c20482710cce052c0bc823901a603440c18cc9104e08e415282ab00820a7c0ee853f2a321d546b08311247a39ac81386091951332641393bf054a010430d81dd0a7e364a0c1c2392332060c08c86b9177257e416f829929a5060e11c919919b22ee20bcc14b01a619a432d866701a21044207840902f2060c1528299054e332266cc387071214fc66c4cc9847246648d0812b10ae2504187944917722ed478f41838472034c0689199038204bc098917300820664a2488c903ba3564664853f0a8603fc35d87650dfe060c79ace9d20fe2f8a0c1cf7919223cd40c190209f4f004c1e94d59879e4ef41e84cc9853e0c448ce947284634014899904282f308e40a5919901a6033c06882710822102488e93bf04620a64152923123420c4c7d0870b02f108c611c93bf223a0cd411c9199025e466c8b9829f01b603fc7d082bf2376131c0bcc5071db5052e0688409081e104413880cf0cce196c33480d3029608c44cf852102f257e4741934b073632420bcc179295e3de2118c3370472332417182311ab23c9c04a830d028608cc3b28d390a820b34717926b1b3f0d745dc4d938a8251826acc33702321ae40ce830d0ec908c619b82311ab217dc8c54cc9a3363c9a4f9cfa7041a373211ece2921ae3ea401290b68297034c32d866701a209c4208840f0812052c664823d1abe05e44f94d5f83e64fa40f849f3a8ea367a11ed00f047a0cd44f981792bf207cc2d1916f1772) (ReplayFast.packedGroup 6 0x4af481e48eda1ce241c22a88ec9e8f3d1c792504f88a2114c82753bb98b616e462c536da6da2e5a9d1cc8509aa31da9d0cb7b06522a6a9cec4d109ce32729cdca97163616e45704d978aca07fc2c78d96a733110422d8f049e974e6486684431e954e66220845b1e6d3c46220845b1e2146363fb826b04421acc8c6538f842e2c329c4c8f3029531367cf8f07089e3eaa4bacc4d12e94dde2a491cb16192b0e316862b1585422e8458f92a033406482c508b9f1611047c4504f9fca429c0ff8f92a033115c220904ea017038c3f240d9a032423c84580d920154dd65708af0a6c34b140eb534d8e521c8c89453479f8e55c29a2c92504994d0e2f69430a35723cc2664ba18eb646aa4c8c5511741038e0718990a67f01fc977861e9f0b35e447c87649baf18cc2d349e18ebe1d4c3754461837a4cc2224c9e11bae118422443959f0a0e52999c7852d494c762598eda9d332f4494a43d99d3e3a541ec8e98a5534aa498e5331964e521c599873f21692f565938bd70b722f52996c5f1079d209ea2a85512d9113062608826a64f17c41ea5287a2d2460c9b946e58efa1b927a2d48f1e8a4a1a844c0190a0917c62f890889afb12c421a49fb93f615946be42539a3e44c20bbc2530fee05da6a0c3370d5e35ea66bc53f19ad19463288d40a0e7185c83952c580724b12990d2d713854aa62de92a919054c769548b689e8b523c7a2845f21b94b263a292c8a62f1df4839530d91aa119a983d2d724154c0e6e38bbea5fb0fc49f69466a5f347342345129866e44a297bc28b2ca14bc603b959ca5df01dc6b452eda37603022f4c5e924154b9e1838347868e0a5a851c22121454b7e35b9294a5af15242a085d6a5ab26148ea4c0f8bee303c11a52d3a1363cfc23190d8a58b00d471d414382862e8295ec7550e961b8a1ebc3d727f5431e6bf966f27f50f5eb3783d693cf152c4f34445888a431a95dc32918514ade0029635106610620bbc77d02ed4ad60c581668cc71b7433149a7934e2c642de8aa2a55316ec2db8b6aa50f429c23090a0a4ff14fcb1550a383da156a7e5c5512d6d3c2622c843f1c7d276e10589da93a70c94950499d8312274a49bc40b2e0123ae00288ea920b116c85146538ca63f2a383c775126d19263b886488e0b0014482430389ee0c0a149c705052518e631c87068d070434784430b8ee6267217ec6830615019e03382fca4fb12c42a083d50046150c21c5279800a156a5e8c1df17a120de1a5883692ab0ca44aa41bd81a21d82046c1bd011949563b89254916f137445b523589da502a6fbc34b1bed171e10685c6a42703a4b13430386460c0a695c1ad2a9d17a62f48d2a8fab08143ea4811aa222042467c005119d42762788b169e9b2ec45e44f4788a23d1a792cf25213a3d32792d099213e1184792520f8f5a1f7a3f3c0050fcd47ae17891449e8f115c7a35125a2861db46435097a46a070c16c44498892449484b517b803645aa88fc773190d437e3b492c4a16746f426648d3aa22234a814c39b20513dd63df80191ee941c6041819c9323039c0ce429385260c42480c5c90f0624044c8505d95362dec1948b5ea03f2bc41748acaa03b03e40964f17821e4d243af8d40952f3c5c54b4f43a4fe41da78cc1a32b16525c3518b4a9e2f4ad4194831b16b92a5e5538a971531283657d8ca118ae30e43ba8a0c9bff41c47be8dff004a41726ecc739123e140a6d5c4990936316a607c309056909c613891a297d743447d290b3279a38925f0c98d06522ede18d8c3e8fcf1f9c9094bb396be2fbc0f08c0e91b7236c91f4ba59b560f6c6da4ba1812a08da507c6a32d8d27868f5911f241e375a48cc49909362de246bc51d09323242413cce71af1208e5668329181d1fce3bd95608c2713ac2768af2804f1db401383728a332f5c5df82e7175511a628c876488231dfc380923f0e6e0a7428f8fa088135b840d980651e3245aa199c77f0e6d09ce5e995cd177d09c63aa851882ef23548e387230ec9052e04b83d0814f19e415a407f829609cc13880a700fe2c9430981b30822043459a877f02ee2a4c18d8b230e020a2ca61840906660bc48ff814f0a921834599927d29aa437c94a8b2d247e1cdc59587f3104e1a24267885501de11a20bbc00502ed184e0a5827300fe49e4139807f0296029c5928411166a2c84002891915260c6c59183350e02184c59987f985ce1dec8a8881d10f22672309c2f70c2640f2208c1b306520c745498f17164501fe208807e881f068c1a24177821a283c784407f829601fc139817717922f141388ba10366103c5df947f1752034408682f10261124e1918bb282ef09cc0a5807f178a124c0a58273000a05dc5e588d700ee197c943417784e6052c002840f177e029c9548aaf034a1e0c1388ba10eda0c8c5d987f90cb205dc4f047f98eda09cc0a58005081e2efc9548aaf034a0bdc3c1827117421bac0bbc6ad178605dc80e449384e6052c03f8bc5081e12645df44098516545a03fc40f17c22edc03f80a704e6052c03b840909262f4c8b68ab917ca1bb40d182eb0eea16f4350947689272f8403f827302960344ae682e3104510262078be100fe06cc0a58273000a09c420480ff141e209c5d784932b9a2e945f28bad17b616f40f080170ff249325f0c07f04e6052c2078bbd977a2f4c24e8be4977b))) (q (ReplayFast.packedGroup 6 0x4c2c2818d8a8f3748dc9c745af825e03fc05a8a3b005204bc13a86370b5e09ac3cd9199053e5014b1195f91d0a336e83f8b268f3716bc014807f12ea2cbc5998a3916522a4c7e0879a8b5f09d412780b5005204bc12e8e030b5e466414f91ff2c463fe41a945af9c0609d412e824f016a00a4955903528d23de47a78b33164e521caae90b51c2a42dc7f3856b006216bcab68cdaa55719641a94e038cd209d431b80b5204200a4097919b223a4d748cc83bb01f2380c9558765263a468a9aec66904ea097488e863700fe28ec014919b26ba3c9c81a819f1bbe2cbc5998a3916522a4c3cdc773014a13b43cd535d816a00a49ae87f9965e2ccc5928a930ff22c829aed021147604bc8cd8ddf021e040407c935d0eca12248d183ad263b4c746bc535d8eaa1ac4955806b07761f9491b82aea5570eb423e9047a08e3b6a1a9cb2f16662c945908353164d490659789bf1649313eade8178970b043c9a5939703ed02d605a8667189e15cc13f94f9052a579c51d8d9104e902d65c28667189e490413f94f9052a579c20180b4a4834f848a3810f0cce16a40149241165e2cac5988b290eee18ac272848d255549060978b852a7e25d28b6c005119142ce290855f0a42267c1cd8e8284530714114888e970b466c81093e1036645b4859897d0cce313c0c18295025e28ec0e28b8507fa02644474b858cce42cc209423197122a7c1188b84a16704bc07f8c4f2042172c2e7919b025e00a4333916d27c2100c1da827504c217cc245911d038a42cc92087bf23a22cba920cfc1223a071485987bf23a22cc45948b350c561f5a8e8d00927b23ad2859c551216627922f9c1c50be626125c3c499091e2e1a8b6c667021e451c13f502183160664098484b965e2c845958a39164e212c5944f85a9862c8a627c12f2a7e16a451d80290cce279cb4a827504fe0a548a3810d021e579c627826b10f640845978b33164a2c8459581ab05ce5052627c66704fe451c08785db0052100c1da8c4f223a380e4dd88489bbf26ec7a74a3b8312490248cca3b149119667a78ba7123252022abc37d00d500a60148557025e466c13a86590dd2469c1558dc304ba4abc7018315176a4914701849922d919669f5919b292e00a42ab8ddf016b02d403f8183281d02d613a827f016a19626efd3eb0aae09d4002919b04be09849f0807f052a451c0d9810f12fa04bc447809926b9196632c826a92fb16648b842318eee27420c1d1d50aea5492014c97d0aae04bc8cd8275005209740c1919905560a7c02080ff061e167c0ee8231254a44bc6b092731bbe2ef474e907f2ab5377e18f9569204e324461e8c5b1e5a3282118c55704622ebc6e2cbbd1d3908c60978183005201042cf827504ba25f42ab823117be39f20c1d19b27d600a40c18dc500fe49fc2044dc59306060e4be92450aae2ef413a802904ba25f40c1402992fa155c097919b1bbe370c014829f01fe47fc5de8bdf296237147f88fa117692f7e5f18499093a148c63f497dad9a155e097897d17be1ba41558dc3045e09fca7c8295246e3c52117c6e90aae48dc1174bdfa93a4fac097919b17be0a548a38409021a14fc91d8f1497bf52744be812f04fe19945ef9199053e50125efc275293a52940f6897d248a09fc132825d27d6060c3348f85075a2f7a7c2c1c3025e08bca0291d10d72449c7c282a30b0d529613f866512fa527413a825d03062ebca48d4911b45528e91d812ea93b25f4a2854978b36525a4bec97d0b36466c9f5949788124f827f5c3b100d536766ce8e5692fb04bca9f8feb12f9376e0fd8ddaa9233a841058e4ea91f3fac5d35483965e5734592547b8c8220cc05c9522a8e334342ad546b943658faa34d035070e51242d082de9b233644a86826a9ff33bc48348ff8a8cb0b6c03382d89ff358547778e751b5e181c3ea42319bbe43a46d78231041a3bba6efd62d040308047fc8ddea8c31904a3054098d5a0e32a02d409045d080610182011c4d3fe610682011ff13a167428ef1047e3aba922d24513e727cc1049404a8c302e41355455a06a065c8bf86b705bd514e971855aa8a35874b0d50e984ba09d2117d0e90775060e0c1822ea71f0eec200838e845708ac9c7544784ba514aa21c7650d221aeaa20c6b305b53f6e100839b07423f6aa1fd5190ffd36760fd82071b3917ce2f985f7158d399673293c4a8733a9422b8e949cfb39f47514ba7974e3a8aa17c19104d550a60718296a84f010cab7446788ce508e3be8699015d503e13f940f04e9507696393050a05503e067826aa8130eec89790fa974f2e9c72750aba1563a92a02c2071c4d4ffe91383ba989f5a649054a1b989e286a9fcc62d24693dde7e68f768307060c4cf53f180ca4a4a9f6d2730907449c87d8483090a168ca504fc383fa3f0a6f8c3a1072637c29f5c33904e94fa6b4781f1201a07cc08b93969b8b37141d283a11ee646648184dc59b8a37d48cc839f1bdd373631695d29437286c6e653e58f0609fa9f0c66704fd4f663039468a7af199c37453d59aae0a5c2a1959ca7a710345f0c40b04fd2ece5f08bb2a7832a5c58d939b0b7209da9bad5e3068a44ec65c4b1193be139c5884277a6ea30cc1918c8684eb09d403f8276a56f199466b92b704f94efe6bf93769bef163c6fb53bd88863af295ec84921cf447412649078d32) (q (ReplayFast.packedGroup 6 0x9144f8829f23fe0c3c11484e5036d27c60978dc305564abc8cd802923ca076c14f861d061e142c291902723c23d0a4e8c54d26fe028c59d494b805209bc333807f1d3a5144b1183bb08020d9c4478b7d16ce291459f90cb249e517a447c9bf09362daa425c84b20620e946f7484b873e0e846fa46fb83b6161a30ec0050f16479a2dac8bd206d167e69f84328abf2e1c2af4523a516126c0564225844a156a28ac2af1a8a0ada230cdf1205237ba13bc06911a508b650d91ff16ea2d7c54d828b2c75060eb118bdf2d1e324446b848f030508a60c18523092231fa0dbc48d09362c2463893e71881060e28a8cae815b2b8413b40298052060c0568785045a223a056c5b51096176c0c1822900524fac13f8275036e02b4a2d919b025e04c4793859f0c3e1e044a5956328921c9c68984608b3f01042cf45b58cca060e4258183062f51d409741838c3a0c5c0c1822900524faca2d919b025e28ec0da8f2704fe1bec3c286e90d2e469c20382ab1a2616d4a0746fb9476466c01481b51e4e08a437d87d5975e57a237dc31704fe00a40da813128b618740c18229080e512464a8bd51d4111866e18461164e2ccc24b8b2a8c3b00a4206827f062f00a40c1840b0f0e08a49f5945b233604bc51d81b51e4e101432d8275062e1ba48d382ab1a2609ac2dacdc3223a27445934317805208a40c1840b036a28ec8cd8f2702621014a2d9449062e2f8c961907e862f00a41148183081606d451d919b1e4e04c4202945b289209d4127807f0c8a368c64a8b2717ae294c5df8bab179e1dd40d38ea1068a16d43ea948a8307212c9e480290df61e14114884b0cce4b5c13f8183036e101c06795630c3a52e4a2d919b025e3c9c14a953f2bce0c5c6ce89d193e22caa30ec78527d644741e983cf281e006c25b8252862f36745934229845200a418b87850c3a223e374866504fe558c397861e8c3b00a4114822d8ae6197c13f840d25ae1872114c229062e1ba409789e1005206d43c293332336469c689813102161bac3558a3b0d2e001413a826b111e08b44c2480985de20240ea422990960c5c0148667094e060c51d919b036a3c9c098810b2bce408409780db2a7e585c13a940f291e27441148297055d27465638725253a4742425d3d300511fe625987648f3717dc3864317a336408401481b5147606740858f2728b609d43cd827f062e187c4d187810a6a1c9c8988d910a7e1aec99f431780521e6c13f8a3b036a466c810819d27a6516c20394490df63c9c097831717c651d45dc431780521e6c13f8407062d1e6e01493d3025e51d40148665233640840da8a3b033a4f4ca2d840528921bec793812f21662e9c15594391d391bee01493d32d991966afc9468862f39f45d3911d233252e205ad2730c3500a613a80b5228e042408681b3052a0c5c0149021147604bc32c86fb0a8615fc08082af244a402a37dc0b500fe00a48108a3b2336364430e85490811196605a9147021a0a5403f83170052408451d87290e4615ec8988d9084e311a413886fb0dfe474a1a9c10f08d219443ad96811c990c5e01480b500fe187a05ac0b504fd08c6359822f83da451205ac66500534abc05a83170d2e0d4c09786e905460a5415591a7045e4084014919b062608c4a0782530efa2a5c4ba8b2f15262c949598b348463466c09780b5062e1ba41a982a3234e0c4c8a3810f261646c426682310efa140c39b423186a602d418b919b234e04bc3749147021e4c2c151831323621334117802901de2a5c1188b2f15262cb412889d084630d4c014919b025e02d418b86e90546469c1898a97228e043c98591b1099a08bc1558f4f04622e545508b6717322e3c0d184f5250908c68a3810f025e03bc246823086a708bc13f4317845e02d48108029025e466c1a9831704fe3f1c8a381b3281e043420490fb0a7e100c921865902e2336a32cc02921690c5e1a9822f016a00a4097827f052a451c0d9810f0cb20c5c92190b526610c5e086831712ea1fe232cd227268e503a2d7d04307750d4e002822f204228ec014812f23360d4c13f8fc7052a451c0d98403021a043c955804103ba223c29f809922e20ff21a9c22f016a00a41a9827f140a09d48a381b3049e0434087944924864cc432c91991ff10d4e11780b5005204bc13f9147021a043c18b8ddf0ff10c5e8cc804103ba0eec29f9042845f4abc05a8029025e466c7f383530dd2469c11782ab05460c5c91b897515262c945938b23063655a21a9c84b1fce16bc31a80b5147600a409780ef233609d41358353216a2cbc5998a93164a2c9c24f8a1506363e143cd50b5ac463a121a9c35321f625d473e919921672ee45f14fe7816a04bc8cd8fe70dd20a8c3749237235a1ab498591a7062646c426689e49fcf212c13a825d049e02d4014812f01de3f9c8a291ff206a1d547bc829f1e9e2c9c3cd923f246e41a27f3c02906a602d401486592332588c7fc448189020ff2425c4010b5d1e6e5978a93164a2cd419491748b5f01fc05a9021005204bc2d786e90d2e469c3c191ad0556347c356879b045e212c69c90b2845f02d434b8a3b025e08bc701c26b04e91e6e2d780b5235a1ab4355812f0dd201fc70181ad0262042c3cd84149c0716bc03f8415025e02d437491ad0d5a4c2c35591a723361e6c88e801b099a1ba491b91ad0d5a) (ReplayFast.packedGroup 6 0x3fb44558fba94031d84500820508ae3722500cd5105c2075c3e888630942219c17089210d7e36cc4ec8fe290cf115c43345018a0210641c18a009a373efc7e78fdd1a363ee24d7c9af20dd0b86170856f0aca429a223d4fd088d0c46188830f0e963fde0c285349f33101c7b4d46104f9302e740827c8e9334fc8de4651a6d22e72224c4f309e22a9a223c2470496111c2248650887b10f43a4444985361124145898905e638948e2934a8ca3111c3288247036a585c29a874b0622302c712ce25135e4f045dbcbb708a2114c8534e25a0de4f0486890dd08ae4282605d61726bd2ede86c845d21352c4e5db8c5c888f476c3284445a00609f221ec43d088a11742234445887a111484f4847a062578a328d4fd05ee0bc44238ff9048e092c17190b5135e112408e865120e213a42738b1115e6429456b92c72736454424d8f688ca326bc00282470496185c3088f8d09ca47842fe963720f6302c32886a509e62c1c58984910b7226de4db9208988349cc83f49af935e11442299058935f41d422e9050911f043c243874d2085211ea7e82470e9241bc423868105ee148c77648479ff2091c12586170c22211c3a4868120de001417182f105ee42d408e8eed091a126c447865118822c2418d8c70908f184430b82470e921a048378ff9000a092c171963705e20bdc85a80ef023a048c4238651237a152c4f3902d21f607cc1dd826d0839194632890371f3226ba328c1df21f607e4244874d0ca1211e68a8e2521323e94423835903fa2b445068ff700ca3c52340d2c72c0a1a02837d06f20f2115c829468186220c3c34094b6a16b0bc422482b4a16716e432550938b72458283dc4f315d92c2e26c84f3161541c694592c713be2c5e58b84db16150a4e0028293061e1fdca174e8b85260a44745506984fa400c20c504fa8c210627f2cf931c2207f47f250438eaa1d6c234444985363c8c2245041a45207c281bc761205b413c6e74f6183524b3a568c0e915a108166ea8fb3040a3d827fcd02d1ff2049c81b872f0e5214d281bd02d05ee3632818d2610c9540b60928247049640a6178901f856a3c8c0604beda4ea278a5aec4332a36167a0f0cbed16ba0784606500b8eaa1d6c3af84689e6717b47994ff99ff2034420e5003a8c243ec4194ff9800a0ecc068827d023e02140938081067210647fc8832888f111c8474f239e464f127fcc5ed07ea41c27f8c5ed21c236045054fe78d22156a053d605014e10e27c2c099061208da7b7cd9b041a397a535ca6b063628d27aec28b24ba1d541884ed7889a0f6c76b4f5183e62f4438081df03f207cc0f8916f17a2006c00e8f509e6f465c6d349f993f2424c79b844b1e513d0e04a8f5c938317dc18489c11aad393647c84cc9beb0aac48f4ad595aa44ca6f9c4f515412b5680f82eb05ca2b526f8d28d16c137be76e83db1d85374636186c71df9060e3328182882b01fc20a4d9d84ea196c1354cd18ee651e45e7c7730d9108966688225179d362e05193569a8b15e415b4d39878e140a66dc78b0e6501ae338806a991b1acc8a24c23a55a2d8a5a4cb5f16f22d245bd91671535254e5af905d1d0e254a5efc335230a4ac25ebc0911ba12f56842826a979f3344a294bafa0d22ebc6d9839f1b4d2ebe1d083a51d852eae7f89302970f1aaca044b7387ea0672065c0cb17951e6e184879a8707045c1c14b3b991a1452596c3f11db5286e6df84631c5528568818e40870702dc1c14a01805602cc1e4809a8e3b065c38e49f3812606724f8cd030cee0ac24f0ce9513a33a8c1ef8e9e909743b475347f38eaa169a0dbc22320060c420c1c7f3036e199c03f8005005209bc9f4900d109627840c1907f17c6043487a919b025e03e48588131237606d44f889f303b60a7c1559233082a152431c861d0a0628044e88e2493e32d7c54d8b75242e4e844f2d4c3261d274610690d08307278433381b7005209bc42587f303be07e48cd8a3b13a2060a4f0ce9d0cce06dc014826f201a325442593e90fe6077c0fc919b147632444e8c1b51e4e45ba4a5d0311bde082c7b7484b8f061a5c8d38d1f19311fce0db866700520eec114c26f2019080642590411be60e8c81641b78cce01fc014826f036e1e0c4f086e9234e1bac356812f05560a8c6e18201081610140da8d390262040c114907f025e466c07f87830cce1bac35591a7000a00a4b82907b120e4cd454b956a84532d7c59c8a4116e20cb40d380a30a2208a2100c6670dd21e0c37586ad025e4c2c8cd86ab234e278410087f3129641fc69c83f122e213340d689e4929705e448380ff20b91fce33386e9025e0aac0148401257908a611480ff153508a63e18139026e2dccb378b548403157c98583bb08024e3c00d8961035a362c483850a836f199c0db840b0402516c8cd8a3b036a1014793813117c6512483f9541045208b624e91fc84530b94175848f1845080674e884b28a22de4a2d849116e106de333807f129604bc0db8201082a08a48ff87f320fe0a7c11647f387e22122116d2af045908a68348be28403252c33381b7040200a4957812f04de01fc200822923fe0a7c95e4229a90224642728fc10a4e441c4e841b78052408451d919b04de060c1dd840106ce06dc4dd9113206a067ca4084e509362dac5a087f3170106de014812f04de060c957919b1b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c41c0810304fa18941278cc71e96333453581af034231ac3988add161506be57881af1631333635f849118d639eca658ed4998f1d843fe4177883a002c0bb92e9075a1064419827c8137050404d417782ee09f2606d165103905de19c8611048e092c002800b0afa10641da83ad00a619040bb8833181a014c56d857d28220b1c15a91a1236a4f14891910d00260f52606c57d282235a41668c0c997715f400286110efa15dc8e349f780ba27da5a4cb49083913fe87d883309fd32be221845b20d930de27084f718f5137e26f8aea981b077c0fc87270e5a35a45e88c9b08d21aea602c1b502552ffe0da88568ffb31340e787c90fa21ff43d08bff1b2a271c70a4bff9e263fec2278fee946b0eb49a54971946a2bc458c897116092ece79e90d5089e43025b9c26903e12d261d68ffc94d729ac53d4951a09625448284b13aaf60ff233fc5a10cfd2c2e5a38b6515322d841988139014a4afa035c06b00552be63a28de095ef429427484f519752b5e21980c095871dc43264a018ee61b320f2cd3f03c926de14d966e93333abc7719018931b303460c831b15ad251e7e58cd70af658d4ace83fc8cc7335c3318d8c91e31c8c39486950595238e2728b0a91af262c5b148ab89a613b457c44cba37a4f1c2a584ca90cf06440c481668ff316dc4db42f9931a2c4c95d82f9064626323a8cc59194e0ca457e47498c5618b49848ac30652301235ac3672865179e71881fd2001165e10581ff1bcd15767c08f7d0d7e3e0a280c3ff27fd13fe80681f11f5a01841fe444783e21ffc914401f803e331a218c0b3128d10b63a789988703038c6ab4379919204aa005c2f700150c46915936685c3235c02ac49d091e32ba005c3790722176c005842d0af60a747fc8247055205bc1709569062201549e593c111da480a170c00b05520de47fc82e30722176c1609569085a05bc2bd8689048e0b8434f8789247a467c31280ad0a46545458d42e18722176c160842d0af6001430887230d2a1ca4170890901a6033c03b869108d241fc85f88ec86f3002c1c08378885b1cbc6c64055800a091c39787230d2a1ca4484956317a201521c0cd8d06f71cbc8ed437980160aa47fc82e306f636342ed857b000a092c30887230d2a1ca4170890901a601dc5e8934d06f232443b08e6a86f7002c6c682a91ff2001439186950e5224249d58d0d0d220eea1bcc57b000a1cbc34a872905c24bc4209816f121209b47a883810d690b8600282470e461a54394805305972f4448442c199fe34541d0839f19b90a2657f849115ed09c6a188b7283eb4c4c20c41e7ac1e10fc22b8ff503fa3e8a0b1c16502c606720f2d1d3096648843a441d3918e36aa0d7c1a715b901567cc841680170bdc0054053a09e09f2005c1af0016111c7fc824704960b8c178901f053603fc02a85db048e092c2fe850b0a123e64963841704da014cab48a97015a12743b040538bb606c4029965516ee2d7ca548b6e80a7176c5d993c1015a014c22b900083631d845a440558bb62ebc02a40d9989231fc18d8b1480ab091c7c6872d0c22185c07c80ff01de176c2678005049608e40d88a0d1f3213e420b936704da01dc5ff80d9092201541388c5516e22bdc61b831b2ca901560fc8cff0782015422b89d919c1036668a8d7901b106c64638dab0ec22d7a06ccee301b106be005844703be07e417890fb035e14c40e98cd703ee07cc030806504da09949a181b083a714bc29890fb03be07e4308872709fe3d44689826d04ca098ca1881b187fa105a0d7c1df03f2107413681f30596168c20e841301a650f49778d7681b3036475740a986f20fe41f88fae8017074c9af81d30016111c7fc82470496079466b8fcb077600141be80a901fe011c15a80c111d6238cb02842f036206bc28040a9a2fa120c9ee900d04c6522415a87510152474a0e9c00b088e3fe412593130e4e1cb40e991b90b2e35344a0827c83a70eec0e981e581fe26220e9c37512821062005c247049640a42238ff9048e092c11c800b26be0a6c1c8800507763f2c66b85090a164b1c298840d07fe09f40e991bd244e45fc13587f70aba3b8c8458d511a3627646fd93c11c19074e19c837d020204747908eea815343ec166848303ea1fe2005c29b01de111c7fc8247049608e430b86110e4e1cb400580a913ce46e48de81e71a1902a6396872705360e4400283bb03a60bc408080f9023a048c054840d1dd209f49e38e812a521fda054c72d0a0607947f88d7d2e0609f405481e7999a33fa0f2d06900ee079402a8cff230a422a0f2c0bd1aa20b840eb81e5037a219c67f8921230a11044788d1a83cb1f443d087c90ff61f8c4dd80011d5e37ac6f48e2b1c3619b42f3821a83a743ec0fa91288017111c39687270c22185c002800b2372543c2cc92f88017001430884470e5a185c805846d0722133c7fc8247049608e42fe82e307760d9c1bd8375121219ac216850326ce1474206827d049e0ce46b4862503ea002c02a8f931f1e15847ab8f871eca37dc7c740559cb6115c731400b9402354417081d30f921f443f18863001622ac2508dc900a710c47f1400b83a61f2c3c887d10f421f243fd87fd138e36ccb0c81e70b1e002c02a80530b8607943b886a50c9a226444f88050f7a213416083ef05122d8490a8a9c9b9322ac22b8e7a9157) (ReplayFast.packedGroup 6 0x148674185210726403a79fcb3f24222a6459b93f916d12ff65ba8bfd19413cc60fd8fe29e3b12e40a54cad80fe21245d88cad1ef13c66939826b28c2559275ad46d1d6937be7618efb07be3bd25d8cdef1df52c765d0914c864f2ec4193832516393c4e37085da995b3c044638cac967f2a8459f8b6719722e52663ccc72b9a3c0239fc73f290e3c4a627c5b72af12d2e5a58c4f2ce63f04ae68b6316d64aa4a0a4f01a5524eea663cbfd1e02331a5fec5bd0b72327a5a5cc4f16963c6489d8bfc9697313c78c8fc1291a4aa45a58b6a9e332e5c5508b67172a16dc78c4f1b800a0afc8da933719ae156a717d5cd26d9387e4ba94471c5d2cae5998b2b1c3e520a39fcb330e7e2c9a718c57d2831387e24a8b2e9b8336a4789839b1c62387c6e04f13a17642bc2278f309e1b430c86c8f05889e3cfa65cc62d27e532b67bc8cad0b723c02656cc9f195a125c65c4f018b763282252c1a309492d2e296941510ea2d2c4548a129dd729d453b84d514f938ae8d9955e8fe71ccc3f98cda9be714fc2a48fa703b9134e27584d297cf13942788be69b7335ec7f34d4d8816187a590cb2516422a4c59a91671665352602989829a8303fc2854bb380a6187a588c7d3283d27564ea926294db494c6f98b98944f02044b149df803223546a642cb8e521c8c308857b2466323433d82ca93871abc38e487b887e3c12269c4d318f51b5e4ef8b108877141c21d89bb11c62eca331ceef1b5e082c72d460f826e0c121bdd1a11ae509a61349054831336e478e820b1e01014e029818906f619942bd8247001609f46c69411221a00fc94b81c30e0a09aa1bdc18900a6199436b86df000a09f419c96250cc508c683a9067089e3c6a0c4c0530cca040a058c189032e3c8409640538cca17ac1188247016236340e1837b00a517ae2be9411221a0214097423184620014307827d0672091c43d857b0d3259d466b959d278617ac8348ac7144e29b4790937690f70014307827d0672092c12382b7055e1ba48ea80f90ae6172c6a487bf1a8241a2118c0050c1e09f4adf81eb04c642c411895c90d5e4534125887b054638aa43dc419056e1ba4080847310f60f2c4e147bf8c221efa6a4c5ed1eea4f0a6a0c6190f0a35049ea92c725c635242848ff69d9f1e143754e7b877204ba715c12f07664ada307c60f1c4b197c7db4b078936124458348f18c221cb483941c3838623c270ac09525cd380603f92f09bf70ecc97e4b7380c22dca6fbc5f91f0936263c28d889bd71dbcaea4de9899e3b6a239c1c708e533260928cc8831b0cdc0c641138a86044a29ec3490a7923de3ad88f6992f071c8264935992e24d247dc00511f537263be91569b8f190ca404b17a02a371a588cb11162d3656313862910fd35ae5c984d7172d35268829304847708ec8748dce847708ec72e4d1b804a38024bcd3ab199902c6058827e8e3b1c7416e487b800a21ec4bc4d1388ae596a66ec9c10ec933368d083bb10ae46224d2c78109f226924f9cf3313e65a7a11dc23b1d6102c608180b1035a4abcac680ff007a02044754cc7997257346414cbb810a02040154c378e9a402a4bcc41902ef0ec41fe40b1849602c40bb8979056d2c2e276919292f309f40588177055e2c2c14780df000a25e42be80430fee085c61b8cd70f121864123904d161925e64bc8b0a986f185c48487f703da091c7404979816205dc157828b12f24d7c2858e248463184430b823112112c6681c903f087e40ba585c27d282202c40bb8b0b1f96142c28a843d043a1a02585c33928220abc06f9225048e3c8c21e872d283a355c561c641083126660d494e88c8f0eec1ff838e84933b3c77a8e5d1ad636c2058c1030162001432382b703b609249e18a268c8f00140588cd71f964d7c08189990ea62b0c042808101f2504432391d30a1210f2561c12f282229b60da83ff0b5d26668eb83ff01624d7c0da824b02063f2c66b8005056e3524a08810101f214242d780810c8f23cc68c821704f916be2d7813085bf4f0c46441b78ee2191a058c6170206476c3c08a6d0c2213e41ff83cf0e4e133c2fe8005048e092c51382af01de040407c969b119248bc0368081005606dc13e833905be02c46ab8d190c4a04d42da8ad513322b0c53581a1018654b43d34ac39d522b0c44f87ad0186246456dc2eb05d22982536c3b72945289e8f1812f010a232216fc10d0d6644a413282de92f3040c30b8611000a1acc123824b2afa242413e87f703da25e416f410382ee040c005941112562b6c6024971ab5e289c536831b146d040e08187fda522002a081c27d05e2002c0818177048e092c2be86191f961ff49719117031e064414d937718091ff6178857d221a137e00a80432b6510b661b84df15e5040e0bb8781048e092c005857d2476443415a8015020610b439a9225058e09f413581890a69040e005857d247605dc886803f0722091c1da83ad07fe32ec29881031616092c005857d24760ad40bb84f92c0a1c9c886803f005a00443c082390bfa0bc49d59297070209f48988625049e59543fe8f4b199a25c45b5929f1735040e005857d2476443401f824702062c2e8d091b4835f4e647d184431e19040e0bb8531001632ec1ff83ad076a092c2be923b056a13e4b028727221a00fc01680110f020e4411c85fd05c60bc460293ab252e)) (q (ReplayFast.packedGroup 6 0x51d41b282e300fe0bdc0b64077804a0eb4201840d012a0d9417181b300fe02f406782f701960474a08923b033a150c03b8a0512ea02ac2419349242652dc6b0815b0cc6148c5f38d1a82b72ccc7c2849b165d02ae4ba8bdd0cc62caa03bc1b3023a010c13a923b0a8e150c0ce82f105ee0b8c03f8cc90156503c03b88f30eb6531a065c2f7019e00941d68403081a02541b281b300fe02f442b91a101962814204853f0a92152c93f910d217e004c1e984c711c6140c7d3873b1cba3bd44cf820b02b5032e01280cf03660b8c1b28095081a0bdc178827510ae01fc03b8cdb1c62333203bc07f00ee187c2858ccd17ba032a0adc07f017a26ec11e86071f31025601281b3012a063c75d809523420644178802506ca06cc1d69411247614fc13681f31992093204ac2f105ee08e4012836505c606cc03f80bd019e444c0ce81090216047413681f102b63dec12681b1080e598c1af835d1ade20e415a80130a7e150caaa8437068e1aec18487650f0202520d8c2f7004a0d9417181b300fe05b60b6966306ba0ad429f843722e237047178f0c82db49ac64881bc82b708e41b280bd081a100c1d6815b0b0217048868013010e131c88e8d850499021e4718503010d056e1d68403081a08e41b2807f017a0ad421b815b0afa091c700910d1e36004c26f8d571b0a3f2c39684c711c6021e6e7808682b710dc126911d098e238c28187391b9e10ea04ac0951b823e7c7868e1d279a42b204ac1b12a8231ac54d8b7716f61c845bc408793762faa012c0d100fe0254ae080cf012a021c14c816d080e009417b8baf02b509ce689908a83134e549098d6282b706cc08e819d026a03bc171807f094a0bc40ad8c6b21f6120c909939482b701fc25286632a820a240ad83252a09056e0d1833d103a1ef4279815a804b02540b684070532021c5d781b30256215ca248109234201fc05e84a513120a742e08f51004a37fc221818882db0bdc0b6423b8d220e320b6c0cf0366021c04a829905c204740ce82f1023a03bc17181b31d962ebc03f926b02da08ec6fa8bb684772ef4935823b03a6140c0a78a0c82db01fc139816d140a06f2170c2e30366215c095810d2cba01fc1bc838305c231040de43839922198a14cc095010e0a948d082a5054e0a645d78f511e3d0de64dd8b4a812b021c0d9807f081a100c1c183b10bd20bdcb4a9699019e0de4152811d020203e40ce8f87070a25d4502809512450e1676d88490a0612d46b18bdc86f301fc17b969913ce5a542f481b310ae04ac8d090bf22420e14023896306f2042413a8e8300ee3a041e7850b26a10e167d791108707100c2068087036601fc1dd82f121f6033c13a838507060474154819d1322187c4d18d9100ee150404a8235029e52dc281843c932303e40808275049e04f41dd82f121f60bdc1718991012a00ac1be8ccd19b72cac5ee81bc999b387c6ef49918552161c14d827507760bc487d82f705c60a4c4ba8dfd1a82032c29189ae870709d4127813d0776215c09591a1199a011c084810b0a9649fc2ce802b217e0e0a1c2c2a510ae4684666854b1be649fc85f90468707503c1bcc099208d021e068807f010e570417882f700160b8c0d9826d06f2033c6be829b023a0aa408080f9000a09340ce809500560e0c8638edb080e14bc1c281f31f5a168c7ac4385815626441c28cdb0a12053c5d78cad85f23ad24c8c3872aca16847ac43839f06431c27f8383132210f42678cac9beb3dfc5fe96c51e0135f603f800b010e0de406795c1036609b4178823910ae04ac8d08047021245bc002824d0ce202646be8407175e37d476d852f1f0137d62b480bd1bea3c244244d7d83663ee21bcc07f2b820bdc00581b3038207641538299054a0de442b812b0046350c12288c91e3e3b8c6be80c09dc71ce47a2437983820a944b1408785e2100c206808700fe002c11c81b304da0de40678005049a44747dc80db023a0aa4080819d012a00ac7dd83bb1dc60df44c84fbb8ffe0ec40554ee38722410405e8ee293234f1c8de814f13213ee642b812b2342042482384370b820ad21bcc1b304da0bdc03f800b0382076415382a512c6215c94b8023048a0de40608d471f0212c439c87889f6f00144b14ee382663b8c6fa4faf80260f4c8234cdb800a161c66d4e83823a3a0a7d3cbdd17d537d67368da79cae23345d2cba51b4d35ae6b58aa49b9b47ec9044b3996ea2a6c59c8b7702f23f043168dcd246a41742fe85a920c90f5610482071c1906561258df4812f0fcc04b83d5032923c639788f09f4712ec2814f59812a06542fb8f589c5f4aa46638e2e9eff269c54d8aff0b722bf27a2d3c11e893dee03f87fc856710dc159454f8a9e151c2eb44a595362dbc5bb8b5f2b7a129459347298e461ca4a214133a2aa04ca68dd05f20ee346c7bf4dfda1f601da012d05b1bfa3dec012906a9f332e545b49217154505c62c081709f0f025c1e94f85966a2ca45978a93166218ac0d286032ba50f5626183d49f0701fc209407780fe01dca074f81a17e546c8c24f758dfe51ba139c51904e53d96285938c9d07011c464473f836601fc05e835d1ade150c85f873f133e182474180251cb10c1e04a80e3060e4242590c14f1afd1c5607183071aad032e135807701961c545904f5782165b741c6854f11913d465da8fa11755) (q (ReplayFast.packedGroup 6 0x9ee03f8a2309061d9413d91cd15522abc1b3852a89971bbc267807f14461014559841f09662adc1df84a9123a21a2263c81f09c5120e241865b004a3f1c20b44a5956201cc549449380f62ad2241c74f0eb623d42498abb0c6218cc2058ab909062af4ada89b305c6006426388c7155d120e2498abb0816120c55c4493804a288c24981a7155d124e2528ab909262acc0128a230c8a0294312875b2d72031455f87a50996211435a9348894b191424184a48997129455a849109262acc3b1874f23ae06d427c95ad156e0efc21090bd16ba099caf844c7899e475c5f344a59576129455d8abd0eae1d3c312875b004a288c37582e3155e069c4f1881d0f5a131c55c88c715ba133c96e8be6898f009451183ff262a2aca252c5a9004a288c25283ff15660ee401482e3280e2aba252c025144616a4312875b157206a460e848d156a0ec49a444938c6a190489b80251445120e2728aaf14062a4a230c1ff1cb110ee21d8777299910ee5ca8771172d10261d885da880f237c8194403a3aa543a01bd2c5006d0f5e5cc8b5715420f06407928c871b353c6844347868e438a1c2c3db1d910e0e87b8b18868f0d1c75f4379a20e030a1a3c3df1de10cae67396ca864f46ec8de80e502590156648849900a90c4e01893f4862300941844089802a007404440bb80b202ea181cb55153629041818b7a8613199413f866505df014c3fe42e1859a07ca005c665001505660d0815885bf308c5a342c196d2506c5ca4299974a082c72b42958b7632f2144ceaf26d63bb2139c327190e0cac578423d9c8a116c77e422da04a2f22113c6030ff1088e681879b0ec9079e2498bca837b11f42d0867d0d7506ce07b812c8363176c96b854f0ae63d6c99088d51ad100960688024832b331c7178e6a804b250401240cb8eb20cd43a980cb131d033e084901c817b0b6496f92a4812b12748b34025812a4fac012409581a2025411c80251a2a06640d9807f017a04c49d582a5276233fc0058ecb0266115c67083a103f233844668d4a812b03440128199036604c49d580951ef651d40cc8ecb05821d6419a87530e660be467d4095812a06cc012819902624eac152823903f201fc05e8391075a002c1e0824d27fa369a04ac02527560254a3a81b3004a066409880951ef64eac1528759066a1d4c16082a9049a1ccc9fe8cac812b06cc012819902624eac15281f903be34543ac83350ea610341dd8095282248dc9d4965501971ccc29140958ebe4d249d58d15081a0eec4dd9237275100960688024810f1c0403bc7810e650096012802903660094098810d22e6466c0978a3b052a01fc03b80870b52129c96b942712fa579c2ed90bf0202153c4688095080e585c06580cf048e15cc9908f1b0e5e1452067c26d025e033ca35816d0d320a8c1268d4307ae32b42308fdb174905b6a3588bd04e6079c1038dda819f09b409780cf0d320a8c1268d4307ae02aa067c1b304da1af411c917300fe122c0998223207a2a5c0678dcb1aa2481423081d70f9e202c177848f153e2cf465c8b88819f2ddc9c08b7a81970aac0ed88d527150256097810100fe28ec0d9862111a218842ed942725ae104c31e83fd01320f2404a824d0ae64c3499040958a060aac21e408780ee00940438407036645cc0989449025e040414a8109021a01fc13681f101960254123800511924d9c2f68ee9258e59d47e58514812b07c46e1812f02020d7c04a86e92c2e469c48382a30b821424002824d218e46aa065c35f05561ba4a2880959e6a08b45b8849116f1021e0128077025e51d401281b300ee01fc04a8295036604c48b9810d04da07c46e1855f025e040411c807f017a104c00288d10196091c7ab88c920fe0f2459c80868197093404c8848812b04bc080813122e628ec0e082ab048a234446484130792140c6a3843c80ef0094206840300ee02541da812f020206cc0989173233601fc13680cb0b96173c00288d1019e091c32987bf05bd033e0028467049a142c88e82270996261421e40cb836609b40978101147604c40869173233601fcb4a89e7217e4924065824726be194c6b483111191032e126911d208d025603b8403081a009414a8a3b036604c411c810d22e6466c09780bd012a17ac1d6923b04da150cb8281f1217e021c87384c6812b04bc14a81b3026204348b9919b00fe3c542d783bb1f7a370c29f85490a96168413680950dd2594c8d382a32cea0c4c12693fb01572a5c75a409593764af412386191e361ca428a4077880610340128295147606cc098810d22e604bc03f81c106ca0a7c155804111a23c548f98d4304da091446480770b520254233850b0156032c06789af25162c6c272848d0e92502c0adcacf05ca2ba2067c50b13c1032e54b8f3f09ca2cfa055c50b135e4a2c27290e2812b16a4155836513ce5a6485f83cf0b6a2b546e381a509e610f428581950ece0dcc43b889b1326126c2468c0722c232c203bc131021a45cc51d85af0dd2152c85f85b515aa371c4c989bb093612348ef8fd8804b00942bb80d1004a01dc0d98ebb06ba14fca44836518d600941b2809500ee598ca3a81b31d76043c0cb835d0a8642fc0558407031e14fc8b882f7021a1aec1af801304ea4a446b7873f04c2303c3b2852f0f02112477240ab804a01dc0d98ebb021e0d740c7853f2912) (ReplayFast.packedGroup 6 0x3b449ad8db300a20e6c66a8357077a17f404685890a76164c2c8800d06de11b423784711dce10dc74880d5047a1fec14381e9100e210422a83e2847b00d407781c90f92075c11e86090b024042006c2431da2164c01a81c9077a0fa41b5911d0c12511496d911d1d12090c76885931cee14ec2c485390fc6214410c800d01160f4c1e885410aa2128c886835d069a004400a8ee703ee28d48dd408d8736014401a83490ad607246908d250bfa0dc416183e908da11bc238911d1dce182474484370bc63a4406a81d71ea61f243e880a5011a1ecc3e181a101e90dc6028839b06e107ce56781f30437090475941f39dba0f6c7618ad7159e15ac0dc85e106961b747229475246e48ec9ad8391075a3bbc77e853f0a8636cc768803100a22aa47508add0f921f8c3fd829b1d2219b443f85931cee3acc10d84411d123b9c8de8a3504ba07ca56ed13f1d651b7669181c91dde116c77e910b2cc64d6c008801507220eb46d98ed100a20c4c66a964b1d421b742218ee68dbb598c2c086790b82595c51a84b3226214bc39595770dba1e2256bcedd07ba3bd2567cedd07b62af47614abf89fa581255ec3651cbd2476297872b0a15130632d841c8327064c26041138aa2044a203c005123907160e2840689bb158cac044a589ba1292390c0b90e4127063a589c0955b0ecc5564493854e124a240c75b090100de1ab803684d302ccacb406180c209a255dc0e71c2926660d5802513312ae68a89374928f00148c641c7838e3a2a38ed5110e391566b498946844b001411244c1830a1302089c559022527063ab89c094730714851489d8de21354254467d804a28e21f6c67d1a990efe0528139077e05643db884510ca0fb43a2889c9107220c3654ab7848e18c24efc77d13be4c5a1c5c487090a16841c54ab5956a1dcc3ba8c56956b32843bd8c5a95673cc47c74ab1a5120ada557d1a70d2e17ea556c3f128cd2aae06880529553081c1894a9380ba44b2511c03f2259287e3708028941b283427b84eb15f528368878ca2940b405c07a49b3a25e325c81a499fa4e65184a818f1885b7489c16d4115822a0b6241cc63b1071264e3c186e68ebf0edca3a40cb8ea61d7c3718d1501fe51d420583ad019647344dd4991804a09f24c7cd9d04fd262601284169307401c0b3497da3d2258e0d680051ae64d8c65d91a08bd317a4b7a4941800a1fd44684923a3163f1221cc8f3087124760a391b48d67358435949078cce15e44d840098012012410c824f22d523ee01284390866474c044885685c31d543a68bd105c123d602981f491bf1dd4175947683eb1a640fa906491ab1a643be8dd88dfb1bf497f4253a34e1a5c12948d385c625aa466c1830bb507562b78031040e0752464c3e9082d200625880c0873b15941059135073a2002450c5651002529a179c2f32d15070601e912c811f07040ed81d9043e023c851487b86ca060a435c4b11afd16162c293b2909f4c9c0118d7890731bf495c4831a4de463a3fecb532b9a2d5a203c7f72acd02be3a680ae83eb001420341b1804a06c42bc85730cce15d43fe840903e91ff60d885cf0cce4c4c3fcc025083907d68ae824d1afe09f441981f48ec7009402941b18cce03fc0b787fd101e03440d8879b11864d643be87f9207a1d8c3aa8701011257048f59060901f03fc1bd47fd83264ad20d8c05303611fe63be80050b364f6c4d8907d0f1623ec02986a925dd1e6e39587250d3234342ea4767848a302a3b1c00511be40f23a4c72b0e4a19dca38473f8eea1b2a39dd4c715ad1ca602781fd06251c8678c88328cfb103402946638cba4c1a240c1970901194e50f89928c3310c430c88d28c6300944c146259a7a1b1c3618fb28c43009413c461fa37610f230cc75b2dfe0ff22f4c5e908b221ea2f4cf8908863c0a29ac03d2929132e767970511a9129609c92568927382c01444838cba482a20ad6630aee27ba209c5350f0e105a1d3c415082509ee0128a23094a120c55c85e91576102c3c38ab10c3e2af4b0b84051566124c30c83a7091e2ad435696eb155e09ec0d384ca892717a455d84831572187c55e84051566102c558836706d2124a30fc483157217a455d840b1562127425283590c325374549461990621ebc0128a230c322acc05284a5155e069c063461989062ae42f48405157517ae1df87a5108a49b22f4c6450a57009413f43ab86b212741d544a580da0094511852b0bd612940148abf05c62aec3b584831572009451183ff1566180c9b985e9114117ae2958abb09062ae4036802514461e0454980731562475c1ff84f900522acc55b82e3014a18ac1df83ed109e17a640f89e3155d16be62789e28a9f0efc936454786b21084847452b89062ae40128a2308161292241c025144606a428e84830936123424c8abd156a2ac4356807b021e46041b38ab3014a138c55f8be72b1218ac55d82f72b69138e356965289072abc2718aab004a288c0d48483157e532443e881f10d62a4a271c025144606a42418abf299221f440f852b157a1abc271452b955e009451181a909062afca64887d103e5aa45494483955e14ac54982ff2b9a21c4175886509062af2295ca9315562abc17295cc89074874241914f0e021bfc5568ab72c0a134445d96eb1569138e557802514462afc271925d1559137e3b5860326e5)))) (q (q (ReplayFast.packedGroup 6 0x8640780fd024a0082005c0fd195a002c4078949007a0094126831f044209f440780fd024a06b418f9313129200f417b8ced02ce101438f47b38dc24cf218fc1ad101e281c4a4803d049a03f40929231023e13ec989831f04de09843d98b4b094e1c323d9c025101e281c4a4803d049a03f409284fb1afe00b40448239195a054c2b480a719620a742f493610fa21ecc71e884908b22812658c80f01fa04944a4803d140e06b49188867049a047c18f826105e20ad42978380929303f41a680fd195a002c503880f004a06b45499495225a016407e81252462047c27d9313049a35fc26e82f70e3e33b44a4831e8e3f0bc412682b5157609bc4c444dd9066137207ec80f035a1c7c0cb8059025a03f4896471f835a203c50388a319721c7a451c0050022006c08581631145281e0028cb1140e004400d80ff1145281e40781ad004a104c65881b3140e32e600280fd023618920d9c1ad000a065c02c80b3036532c6407812502dd32b6997880e9937093413f4c978ce20672648c2e3255d311e087892f22e525e61ff83b1076625e24f7c68913dd1aa625386a91325119e34c965308ce122c8f386ab2c8d31068588f5d126a497219bc1a7066d308e08781b507e20fd40c4819c981f01cc0614b2b8eca1bfc5954c078ed64de25f5c06515a5023698085a701192f9e09b830097af09ec0d181a114a12ace3328417048e3da2491cfc512462aca5e5cbe703f608247ff45458a8a2f2c5eb4be79f62080c7af4bd79cbe080c7254bcb83f6082473b4bb79c6a38cc0ff8e4488e31a2439c40cb819611c2304c0cb0c110236065808c975f032c7eb4ba3819650a24a0c0cb12812dc60658f6a96bb032c5eb474981961d223cdc0cb0f35094e0658252909f032c427423b819608ea195c0cb06551c560658714860f032c18342238196088a5abc0cb1b712d2e0658f128f7f032c3df49f3819627ca59fc0cb19b9079606581e482c7032c0b1488f8196223a1c0c0cb070109c606582708b3f032c2cf49c1819627024f8c0cb13e10d4e0658352967b032c8c245f3819617ca071c0cb01c52ce606590be8be3032c2f84b2b81964cb2234c0cb08d12c66065923c9627032c64d432181960c8256ec0cb22e12b5e065909495a7032c8984acf81963aaa032c0cb00c925860658960922f032c48b469181961a420b4c0cb02d12b1e0658d789587032c6ab4abd8196351a554c0cb1a7d19de06586769527032c69a4a358196444a50fc0cb1a3128760658d0c942b032c6814a018196339a3fac0cb0fe927de0658cc28dc3032c370490f81962b1a06dc0cb01b51d960658764833b032c0ce490584be5532475c26515a5237e06590c4911b0edc014488799a6598222fc2810d1203bc15a435d88be0d7218fc0cb17ae08da0ccc6af2b7e0bd4012852b2b6a0c7c0cc960b025d0666065831f0d5e0bd429595b50f06497408695bf004a00141638699235a04bc32f8901033227dc2f881e71d690c7e35782f50a561e0c90e82a30dcd079e18f81e690a303fc3e04827a58e1c6499481e784f62e8c0f34807a5b24b2c59b463b8c764b523f1d0cf16f613ac5ba475d9e024aa45af47598196287a3a9c0cb02421fd23a1c6950d3a156a336c0cb17ae0c82312c0cb035a1d0a1b5c03f06d513769fd8b1288bb115c22c8e4887d706b4475438d8196287215ac2b5069a0ac21aec45d1c910ce644384dc847f08fc77f43378b7a237a19ac4e107d50ae631296f31ee107861dc8fea833306b4a15418b8c6e2b0a065c0cb03c201140c5819901960d7c0f0419983c2010c0658015066a0cdc1ae85432b65062e065966303c1032e0f083b5076e06640c5833927d60094810812b04fa014c1529237019507e63528a0083c307840fc93eb001633da0fcc1f905c633143ae82ae83f3078412593ea83c34fac0f087e3071a091415082a71a4607e419a833719f633cc6778cf705720bec1018b44871b33fc19a8339071a09320f0c2390fc633fc0fc8cc503c233a401c866c83c31d4c3ac873303f20cd419b8339048a33ec6798d271a5a33bc38882fb03c119b66918cf31a4e34b4126858f0cda0854481888c871b4fec1c647fb804a14e23f1c339004a4eba3e9d3db27e11b76392872b17a119462cd943e8c13343437545c584d65184623440f8ef2103a1a6c34d0b8a0d94231834d0b8a116c75f423f847e3a322e2c5c5054e0d9476345c5869a116415282a71429164e24a8dd28b2316e45bd457f8ca22dea29dc1a70d4a237a29cc27d04d6091413f4471804a52549098d3488df068c68244559e4a24147a3845f21a90ebe0688391292a25421b8c57f049617b46c3434d854a0dc4153834d1c910dc615283651c750dae02f83af22590d3622b8e408693090478542c3853207ca143c4ed04f5090e3b88eac847b1dfc6ec421b8a9642c40fb4219807e2a4a06ac58d07321712046c55b0f1635ec39b400d801a2af2045d27d221a004c00a8826801b07cc0068e450436090c768856b26b6022c0288db28117090c7688eef011a0ef49ad923b28ea36cc2a083910062075c3e487e3000e0dbc8a482c307d214e488e83d31d12022ca228218811b11b42378ee72d7a46f2006ceef03e6090c768935b1b66014401a856b039217f41cd800d10521e8c3e9890f18d6075c11c8e7f0c1100362b581f30486) (q (ReplayFast.packedGroup 6 0x156e34d80050d2619b44ec863d1196156c21883fd0bf20934701466d901227640688005086200b402f83f907665bec8d68121023619b464d443181a22764218840107725a9c5d94431901200b400280f90862276431e8a1f13d2563c1fe49e9800a17b49a18e2513b7585c20e49d9824a2022405c0d1011120266cc803726b61f3e9628e528c6718dc319863522f6554a373c765234e17cc37344178cca105c56284188e3b39f411c86308b8f2f645e989e9177d162e1d28848836f1d1c0db4561a23a17e413842ed97421c72162cb5d0499075634b88ca80033acc2b08e930d123f245f08e51055e08241408c371b4a0e940ea803113b64e444ec87d10f9e1f2c404858b009a1e84405879100020bb42e381a7058a4e7c93b4c3788ae4d6c7534be197c2116c71c4be188ae446c75341bd8eb606f41fe43499c720d247a44a1da25a1e8e02f87a291e31f0c012812f06a22a4a3e1c03d008204ba244c10f019212223dfc6dd15c51cb60e48d931f8637b20a3c081010a051a081c10304fd0a3e9c3864a81ab0a3c15a4051804a18c4029805101aa001447886650e5e133c8d79291048e42ac6528c5b15fe1de4afa85b50d0230f2393c025235d198e4cc89dd15d9035656d872d0e4e287406a40518e5a1c9c1c886630f7e15cc02847bf87224a443e18e9c8cc72f841c8872d0e4e15cc50e80050e5e198c8ea87be97c31cbc37446638e5e198c374408f83d6023a4a7d6e1245d20863c282528713069c052894f2541052e410814b07a231d47c8819c8593465450e429787f20e22074c0e929dd038e15b82b501c60b2414b4b5789ca13c45cc4691943a1a441dd4adb804a3522139c2731e992b16206805317c1299680494629233440461b8ac49227246456d891290bb028c063924f10b9260613f822104f9244e5248a7b05ca29921f5ccb907d5236e0688579007a44b44d8952500b214e23b6c96b26b637e2225c0d1007a15e433394590772244ca9280890ecd0e3e36a85f108950b6e897838f0b420b6a372c77b0eda447a32fc31d13011836002865f0dca1834057465f800a197c46d4b4b8d321ce232ac655119d2b3e392872b0ec9213e63c8f2d188912f625e884e8c1b18347124aaf843a09fa554c775144f029418f4351830a0d4250bca172386381c22c8e1c942f36ec6df843f1b7904b6029824c81930094002810f22e6468c096805f225603224b6d54512d909de00d827692fb0de4a6c491185ee2abc4c248f78d5e220e33391ac845308a4014488195860ad2430c65b0ec91fde6d48d651da11f0e74a839f1d411e8e02c83fc8f333c1c2318faa8da3450c36840bb87ea02ea3c6c1b51e4d1d7e1d386390a051986a3d82788baf15d450e85d68cbb2f448b5401d8546219c4958d710cf60a8c00e82970bbb06b449f401d802a00741f541f785a6168c0fb801d15850fde88395a0870f0fdc1c345d992c25bba09ec24f027a1fda2cfc24d131d00d606b8034806700cc4414595806617722b3c0330f85144e01987988a2300cc440450f8d2a1a74442445580ca07da1aecf471e4a11541ae8f3c89934b84264450d93ba24e462e8a6f269e4d5c439817f254d12066518a7f15f6315c5e9876f08d3274c0bf891087130e2c1c4444b8aea19dc2ad432b89625b4c1954393890204b21b7c3751ac50db63348764840f1ab42cf413b800a11a206ac65d2c8d014650e85d88067035409d8ce5006648dc68040339a2e00cc2288d1c8067009468b813b19ca00cc683805107220e8450b8cc080a300cc68380051a2e0144430878d040e10fc68842078276339406a930b0cf24eb423e8d550966342c1ed96311a5233c42bd872f16ae1984979405181aa04ec6728d170a221434250843f0d7a344433c8d551a76289c68540339a2e04ec67285130a220e4c0198cc100760144430800706da0dbc6928049072d014609d8ce5006633040928cf9024200ec68b839306ce035400285110a1a128421f86bd0d8e3444692930b0cf203849098575269228d46aa8d3b1282024447b40339a2e0e4c09d8ce501aa00cc02888290f4644f41558ceb040e0aa467c42fb8cca4f0a09dc0d502763404b3193b50aee0d941c883ad198243946928ceb1a0e082c2ca413b88b2345a06acd2f01aa339422d8d1681ab0bec09d8ceb01aa1d7c660413b86ca0bea06ac2fb2762349410582fb27623494697897d1a52159ca3a8d1707220eb435f8d0701aa4464289851102750bee17d8d0112fa34a41ef8d1c85f734bc68082fb08c6339217dc2fb1a22112c69742fb85f62b3c68542fb99fa143c28684b110d65b7c6aa95a719e21a0467a8aa905f614bc6214acf92fa289e1ed8d28940f0344a4a4a0581a2582a4bec631004a014c69792911a02115c68b47498f0a25ea2cac36d10521e8c65f4397877244b2028c5130a2201441cb836e895b4cf466980052cc215d42ca874886ab0d545e243ef908a21941f787450959167e8d19349036a1e145679616846338e4657823086f732b407f83b706f50fee55e859f07f6105c31b95f129ae10d24a4c0110036289a005c00b0e3f06b407f897c806b00d469b431f834e52f20b3c005042e087c64b40fd823a046c014402185ee1f02005d313035a009440780fd024a002c01082f105ee022429587870cb62b0c15a8ced15c6219c4c191cb131d) (ReplayFast.packedGroup 6 0x414109828503be078c267857100720d9ca3d8a7106d229cc08781bf21de263a0dfc35711720e4417b80ff035a054c5ae8235037e4cf43d880f51e5d167645c82f7001600941a1893914f601cc2ce80c314f516760058c7f004a29ec3e787ab10ee4df4293859d12761344427493986860b8c49c80732b9a2a3249cc2e32b9a250c54648b985ee0b8c45c89390932255a4b3c4cf29f9255e07f81ad00da0094918800b093a2a3463f89439892069c18c9275067904161418105289d24e61c880ff001606b442b805491730e440058bbc845b520c2de822c8cf719ec5d14855804a04b2066c0cd0bb520fe0128418907307ac8a247cf835606a453d46b780161fe2358cdab2e11000675b80011d5d18561a680288c13581415a459d8ef644922abc6b724b903361dc80b28177033405d41f78e9a07da0d9c1b31475008607f802085df18541774117822e155a0c9c6ab0c11044e0c8819281cb1ac4089407d81ca01f201bc0370f9d0e1e2ce838684ef004413b481781a2563a3fbc57923e91fce3088838860f064418347bb800a1fca270ce2d16390efe27083be8d67001435947b7979638122f8c0052511023e1a6808e8bd71fdc87940978be2025a05ec10d01790c1e0c2830688ff0a2c16c446589ee3032206c26f2749086e10d869e80fb11fc8af807c86a74f3c0c14343917224e42328353172e10341a98b9726262a945b58343064a2ccc23288b9173629240298719172617ac3db88450a9e0ffc5c045eb86a62e5c9898aa506862dac1928b3308ca014c38c8b9302720c6c5ad92fb099e292438088b91736056407783ff102e17ac5c0434396d60d4c5cb9313154a068c23288b917361de41a1881d0f76292427991648f770d4c2068b9688cb2dac45c8b9b0ef20d4c5cb894326262a940d18465068620743dd84cf22ca27a23ddc46506a62e5c4a19313154a2de4279835920a64a443d4d6630e7111961a98b9712864c4c552878116f22dac18d8b5b0e02119439a9663298911964a18353172e4c4c5528b6b064a2ccc18d8b5b0e022de445c8b9b099e13e45c983590272009452487bb02b203bc40b87a90f4e1eac42a883b1036536c4f185fd05c6021c7478689171647f42108464902f517c0618b4100da46849a947bb86a62e5c4a19313154a2dac1928b3306362d6c26784f9172600945248b7906b222e45cd87b70f761ee442287ab107e205c2a7945f01860f8c4f18b81168201b41de82e3043a516c3904943917224e61a98b970016270a49ad2c92a3d22e61a98b971172002c55248b991722ccc1378935173e01fc5b583290ede29249518b40926b2dac45c8b33126a2e0403f8a490c2a0d4c5cb826f1682517c3d2884525ea1c645c9493586a610145cb48b996d613cc03f88b9173e29241a98b97126a10145c04935864a0d4c5cb8957071247245c983bd16b613e493d48b980fe29240d38deb103a0c9421dc4f722c90d4e1a989f288574d5c9a7817f12ce21ca1a9c42b06a6276c21d8a4900fe270a21dcb4106a62e7c4ed8d8b154910ae1a989db04de270a1a9c9db154a14741a9843b085624e4599802514922dac45c9311289a04d40c2818f172635acb7388c710e621dc17187b90f56030c0ac806d236d22e61a989908fdf1adca9d442b93b62a942748b5b06a62e6c0128a49247221f440f8b6b06361fba1a9c9f316d628742158b5b12de276c55284e90efe14744a1911511721bb4a0d869d0e02588c4dd91e506a624d45d9829d222d10ae4ed8aa509d20c6c2154a1d93b62a944f98b6b0ef6185403f8a490efe14744a182e3143a588c4dd91e5117208f434e8bb316b60c6c70b4bb3828e089250ecb6b13b62a94274921b10ee1eac50e4147828e466a50ec9f316d601fc524826f28be2d0235bc6b7188124e64ed8939154927ce4ed8aa5166624e6276893916d527a60128a4893b72dac27288c713b30b8c42849018cca24024e1cb9f154a00945cd8b6b259629224b2c3b9005125862278476922f1dc48494901a5a200749404317a65e0c5a386c5770e1a0edc465c6e9101348dc09747158a9217c4726470da792598c374466d87e20e9c78e96d10a6214bc4b08ad68baf180c60344c39d3a116471b44a792ca57ea218c24d025a48321cbc9f31afe0932186c4f321390b26abe8908816b535405a41ef843a0932059c0d10166199c3c2841c816f3e5c7a08f2b08b642a2059c0d105ee199c04480b30d3654944d895bf016e48b446d827d04fe09ac156821d158502de33384a701a20224059800525ae261434c85d7225604843fa9289016e07bc9d740b7861a1c3425d89da8167034417b866725ae44ac044800513ea122c8ea85791a3e492c05981210fea0bdc15781910e2a09ac9d740b385ee001433392d71a8a27d2016c005101200b45b880b700ba4a22016c9d901661ba41dc80050c7a00b450e40b793b202cc37483b901a200144048b712512016c05b85f91202048413889da816f276405980d1000a0fd431e826b275e1ba2059c9d9000a18f42188809005a1a6434d82a30166243c36d80b7072e01643d1838f143e130c164830d0526093413a4397805a0e5c05940b78db6166c48b924b071e270a059c80913b2001431e866d016e017405983fd0ab72dc494440b3816e0174404800501664a2205bc809000a156c05980b72511))) (q (ReplayFast.packedGroup 6 0x2e5209fc05116b202fc5c4817b06861a8c24881530e6206341719639021a04fc5c8915301de478a09fc17b06862da40288b59004a291c13b8b9d09ea04fc26388c084ef05ec0c6963921620b8c05f800509f23dd44d2869d0e320b2c8ac418d82f60d0c5b4877502a601443988b59017e2e243518491004a291c0d083411166354c40e8b9d0d1220bc4d282bb1721014605f8b8902a601445ce818d172a0af45c8850b12b506360288b9d017e2e240bd83430d4612440da8b6911660ca41719639116e043492e847f17221d542d1814f03190146012827f04ee2e543c08b690e0202fc5c4817b06861a8c2488025148e06842ab96391a621a2404382ef00a109de5b480bf171205ec1a184910a3a13a490c8b310aae58e416041f59fbe2da20bdc0bf171205ec5ca848d16d24864598878d05ee009452381a1017e2e240bd8b95091a13a4293887510b6054cb618b4f11ca262c5c8841f1eca23d420e417b817e2e240bd82e316d21e140fa8277173a0ca45bb848f062e0d64828427797122ddc24781b5004a3ba418b8b9107f6151a0fac17b05c600945238ac507fe2dfc052827703ea2e7213bc025148e09dc5b4417b96d206d405f8b89004a291c17b8e9d091e2ddc1ff8b7f014a033c0bd8b9d04ef1dbc19492a082f73a7477486992d4e10d42bb88bc817f1c1c0da80bf0d5a057e17b8c47091102fe38381b5021e00141a180bf05c658e4747934b21621ae4b47912704ee04047908438817f02fc5b48309173a13d419494ad103a1ef40af40bf804a291c0d0870716d20c245ce84f50d1e05ec5c883290ede06d408780ef1d1e04ac171806d21be1bcc5ac814f146a027405f417b86521dbc378817b21be03bc1718e8e86131c1c0da8025148e3ba45c8830909c60d0c24e8b7707fe2dfc05283bf08b212ba184c4e30e0e06d47748b91004a054c5b483430eea24545988eaf0e621c042ab96391d3a09f41a6830926223d9c45a47078e0e2e745ca871b0936138c1a1471b8e0e2e745b48b9509d2009452381a1243621f440f871b23e21ec4b1c8ab88f631c1c5ce8b9516d2486459885570f1b3f7c5ac471b96d22e54274921b10fa207c0128a4703420b8c17b8ab88e0f2e5427488e116d11b4610e8f5c885713bc21541578ef2069ca2e8325251e274c40e806d02fe1ef40ab86cf81de04ba162caab0102048408d82c525111b361e584188d63316c1948afe8cdf0bac5bd466ba3ba0f5a32ac0ff2cf117de2fb8f428bdf2c1c58a848d16110ace2e082b28bcf2594014819927ca02042ce8697016209aa2ced24b04a5164e05e93a48873067450084388ae3199c066456d8dd20d0a29dc56b1bc5136667181e68863166c13e827f04ba10c2256c9971edd00360068efa88bf06d477444498de60cbc9c2845f0e35014639980510e69051e0028146861b139418643a98bce08121bdc1a10bad0d5617585b912620d143a3966486930d241aa9313099e139426c8b8f06d3051498f43558692002c5ab4349889213cc1a4405380a61ce21a4c4e51542133c8ed433fa33628ec3c64337970637c454e43198a0609ec59781a5099e2c943bd9211118e0c6c1b98a6505c62c8c43992f710761f543be88d50d3217f44bd83e5077a59aa14ac21f02590a0e02e898e845b0bc4408401f80162d9c141801f10a20bdc63f8ae30e3e49a41168c56803f03fc3e080ff1ae6051415a9605028206b41a682f1003e150c14a896306c6030214ac0ff23410a0e07f816f06f60a0c15a8abf01810a0e07f800b02de2d9c34c8c7f0e3e315c256822d8d6216f4777421390be1eb423b81812d59084614a8ca883c713dca568329263107367ce8d7e83973cdc6d841bf848a0ada0cac6c70685041624a936523f6164a07ac0051291005e17882f705c6002c01288b9002e520c11680f5020a296452d9005149d0416ae68be50a762eb207aca5117520d545e4401791fa22e417882e3001600942ce80f50eea04140ca8819115257345228a630b7a005a0cad151067e0c64534410581ea167445c82f105c6069c6828815101a206445495cd01fe002c08286a50e0e0cdc34487fd063254245cc893b056a54f45c74105834e341440e87ad2b9a303c5a640f58b3a22e417882f7069a0b8c01280f5020a2d1c0398a60820b00940058105147e29dc2de877328fa22bc43c89670a490416352839101fe002c0d6807316ce1dcc9be9587035221d40ca88a90d9a1a24a498b6d0efe1954589801e81eb167445c82f1069a0b8c07f800b035a04145b38c130b7a1a9407a82110fb21f7440188ad2bbe1b3c36882810d12567c00f40f58b3a002c178810518262d9c2de8c2f004a03fc0d681df01ea0a0c433898f0752084a07ac00b020a0bc46098b67137226f40128a77037e0da41c889a103c6077c171859d0b7a072c45c81cd07220d3407f81530ada177c2f787c70f6a03d41a4456d869a009411a912b0ec1084e45c839104250ea65d1855113050da6005810505e2304c5b3859d0b7a30bc45c839101fe06b4335828510ce2e8c109c9a12035072e0e580c3241e084a0e6c5bd039a084c3ef87dd102622b4a6e856d0d9d06fe01281df0cde263a082c59d11720bc417180250ee625f451f8a6714c223742de86a528fe51f4a4f8a5f115e2294458817510f2204c40187e1289e07a44b994dd0752) (q (ReplayFast.packedGroup 6 0x1c241e082290eea2ad4ae78ca8845319645f182e302f21c24136903504524d2a136c65917c60b8c0bc94d50e1a44bc140831b026e01fc36f9501102a203418086ef0d7204344fe836c82f305e4036870700fe196436f805504da32841bc82fe84db1c1c02a817900da01fc32c86df05d625f45ba41798e0e19645f1810d05c647048cd805504da0bac0bc89e512a509b6650826d0db6530c654470d96aa0bac61e47078cb22f8c171800b0e121c1c19f470995360bac57f470780fe1b7c03680c30f4e1ee42028089225600140da893f082603bc3a984cf026a056232ccbe3021a0014332807f05c61c1c0da84050cb24d2c19f912b01124d6c8f187532a82104c78e88488e0f01fc5378c5703522ad462d87072aae14b443b87ab10e61ee443a885b18aa2f8c5af870915ca1a0c036897c8e131a8c0d484ed01860314106817f030233444b081588e0f2f8c55a8c5700fe29bc0d482e329aa30a46d5852d10ee1eac3848d5b0e1a2b9438380c501462fba386d0b1035a1a0c074806d24b63c9a384d4d5185240d462b8ab500fe29bc80684e50e0e2b94341806d23dd1c1e938826f177d1b9e54d8b5516f60f045af41799ef205e2371cb7b07822a6a36fca4105d62a0a36dc6b125662bfa360cf1700a918160d081a715c90e8e30290b9074642022dbc56510dd15be17b870c8a7715bc29d45198046004c740821f04fd117602a8e9c858f14642db41af835e31320fec65103fa105c787861f0416117416387ff04ba407a30fc61f1c2236ec22d8e088ca307f478786510b4a5092328c1fd0ca23c3a22ed2d308ba5bb2328c05d20ae03041ae82f1274a472c131854b0e7612d45d741fd83be105c0fe86510d821b6c36a89208db7077c0fe86c103fe1b6c36a8f288db7116c96986d58cce0142360ce0924ca3f92328c41703fe07f422e92d30cce014430fc45d1435105e20b87991f1507ee0fd8de68be74c3c988905c8bab1a3c8d2402795f2009a2e3c3a70a0e2cb22dbc5c704f5169e1c8866d1771168e36083428b37185cb004579ab86192a2b9c603190d120e28584828ae30e5c14c422384460ad22b5ce6104163bea241c30d1b9d0bce2db85bb06850a6614c8bb083af15ac0eb42dd85ba425c179930119d9105e22e8f0308b63e4a1ecd1771d390dc632b83f31311034e0698531083903464f083d90bda0dc43b1848301a10dc601283d913c219941b8857322b626c4559437187b22784068c37101a252441a48e9e81a303444f084170ae227841ec8ab71ed22b6c20e805d04fa0c840da91db06a2335c08445718cca2782256c4ad29210c86090803b024a00145b883f50641151e01d8025225a017413f8ab3004a049401d912d00ba151c13f827d02422a4c0c88089118602bc3b38e8123d60abc10e83810f0210722a3c025007652540908089225a017407f82a304fe15c4392827d116a151c27c841c8ae31a642ed869d0d2a0094002827d027a3a0412382212602169c3a1454781122a4c89581508a3f0894561450dacd23dda20cc5f9161905de05c817682e30d2486740db81b61204155844b025d04b661082e518cd036e096848101b615c409740db825a15c40968171090215d401488cd0daa036c4d8826f0546194206dc12d090204bc3338a3b233600942ba80291ec609f4012826b083a06d406d810102cd00c60189141138d04b6096850d004a00142ba80f90202147c33384190baa09fc13e8599058a085c10f806a8a3f15d43c94419804a15d4333950f18150e3e7ea8fcf087e3f4a13cc6a5098d04b601280050902172c2e886db077228ec096838f0be605dc13c826b129e106213cc0250ba209f2096c4810b96174436d86d504f200940964279804a09e42f382610dcd04b613e82610259143673d84818aea1b7c33384810dbe199c2ed86670dbe15d42ea82a902de479418883b5068e1b7c2ba86670baa2b8c15491db0bde13cc76084591c85138e3c391d6898f1cfc6998d04895f199cb4c44898ad61f32240c9e70f361a7a218c1a7034628ca136cca118b630f47ef8afe81c3187c21e80e106b906c62b981b10af21504136929300364bfa136c5790ae627b20d8c59b0e0215cc2a08dc912de1ce40438579036210c413680d30a3e1f4a233c709234d10e62849616886b303419e43fb85ee1a641f5d6a72c26122c23380510eb108feb5383b9047d0efe27690868683043c8c0430981de5972177c73d0e8a193a165c2cb091640ca165c2cb2c8e166c559827e8597001413f827d0c22185c98b872313bd040e42882ef05961a6408142ef859646bc5a542cb8efa1994a1186670d321b8a160caaf28c1039e0c8818501b6039c15a42bd899e53f418642bb81fe34aa13bc081010a0faa11fc02505ee23d401441f581fe59ea048c09101320ff20c6cbab141a1204846850d118e2b92084c2631e4e1152076c10901d905ee11f8eb6827f4f3c8cd8adc819b009420e84c106d901461dc80cc80430144551800b172a06b407f8b69027e2e740108343121648c45ac402180a20084551413f96d204fc5c88025148e0144551800b172a06a413f827d03624d545ac817b06861df434c89bf274e0b8cafe8b8882f7014455180ff00162e5409f8b9109a2126c16082e30f8104fe0288aa3017f06b476f4051817e2e240bd8343092201445ac813f03ea) (ReplayFast.packedGroup 6 0x323a081c103195205e40058ca309365732081cb0109e6069c0bc8345103a2c040818b1722c9040e58095f5187e040c0d38179068a20548bc8819100a2decb37944d258e0a04600821504b6257460f4103834e05e41a2881d0f5a2c0464e891517b2517c1378c0081d306a4302800b18ad026e06d8d8880ef026c0058afd004a2a0462c8077194e1d4405ac465251901de1fd8076813701dc0818c5880ef026c57e807718b1026e652800b193e126c04d80b5193d026e652809b18360ba4010409b8136070205ad5cd18b1026e17182f718b2026c03b8afc8137002c4df8c9e80d3009443682470ec60c44012800504c6099404d806900ba44ac55881c30af604642d293cf21f602d407441198cca156204dc0250ec644e2034c7630cca0c4400280691066107404d93c3038626943c082af1e6628548da890903da145204dc3110a7e15f42bd8617056e0abc04d82d12941026e3b183110dd22ee411a81eb16be4e840b180d080d31d8c188800500d2169487d9273016a046416486b901d215ec15b8005090e08d454b80f701360f24b4d40e98d720c44897811921e219944d9841d0f0a14cc2438cdf081a03a454b440d86224f2c11a43d9804a18c43b18ab2875f15ac6da4353862a0c3c150902a851b181ca424283a6b60eba11ad0270ad908ce5ba8b5f1d0e417490841cd94a641145df41c1835a03fc995412d84de02f2064c12d05d20bac608409180ba17443c1825280c302443338061019204344ca89ff02f24d6c25341b383820a3400d80590a82186c11a898e8193199c00c8665039a00f44ba82390cd2196c01d803f0cce018401c817901920ab46b98b3f094e168455681b2839b199c00c807f292a4d6c33381bf00c106ce33282ad167e270433f847d099a171c33285030665065624f897c81930c1c1564091847201fc048805d04ba44ac6c140918cca28144ba40618e3a024401e80c9047200e4332807f225607747058541046a4a040c68091047246643338061192903260d680ff047201fc38e8091051a44ac9189412812319945d340618cca01fc29a8ba6805b199c00cd35b00721e0c1d3866500323b6c1f8807b00fe0184044826f09821ba41a3802d26160aac0e6824c805b01ec59e88ec803301fc01c808909820e9c8d685550dd25bec01696cb10a20062016c6bd0cca19143d18bb1297207040168e57041216dc2c4858f0b1a0d4c41992951cdd018601c807f09820e9c00291ad2df601840488195019220cc1fe8233036626743af40c9a36223f406441958dd246b433a91a70f06064c2aa8665068e3b6c8df8e7f0b0615142af4061a35a5bec8d3878303261ba42aa803900fe13041d38665000a018491683fd032a0d1c4768283078e2612141d1ad0dd219d42aa8432832b46b4b7d803900fe1e0c26083a7245a0ff406488a304a6263a064c503096200668d3878303261ba400285030c7200642854061800a03fc01d930b00c21e8c76d85fb23564222030c32107ea0a0a01cd35b0072102c33380c9036a018447882ab27ae06fa030c40b0072199c20280c900c2138c3c380050cca06fc37491a70326065478e8910832b102c01c866700fe03240308195036a022489580050cca1fd4916859e837f129c0bc4195836a1e1c332805d225a094c01d817906a248b42908f27081a1f52030c07f081606d4202819500ba018412e912d03e23c9c01d8350832b01fc20584e3080a447410a800b0192022432d866700721e1c0df81950aaa1a642848bdf0a8a129c18141958cca418c5d88545032906fe03f840b001606d406480892256196c33380390f0e19949eb851b0b0e05e44a887bb037e00ec4a082af1ece02b424e83d88073102c27181b526b610143328039038227dc78e94b880734d6c0648667192a11fc137807f0816138c89584050f0e199403680390bba52e42a283d1096e3a622eec34316de2d7c4f58a4080734d6c0648c9508fe08e435e9333274a151474a8e4f1d4239a401c89fa88ff01fc205912b26b6101427181b50cca52e413a83d3016211fa28dd3d70a3601fc205840527ae44ac9ad86650c160f4c06485dd2971032620581b5080a24dc98d85a10191182e2718405036a4d6c3328275016211fca5c840508164f5c2a4946726b6177625383008bb708245d8447f8a923c7408484188783001433841d18c16074444842cb947e484452241298dba4a52081cc9f004a04a457e88fd020630ec32f8ca682530bdc01281531aea1d4434c82ca80ef054c03b8c9f1aea13b418d8751118e14ac61d855717c501deaa180251502054c094831b0ea214ac61d855717c601dc18f4129aa86009454092a100ef02946458021004a2a04aa18ca503460bac4c88d05103a1ef403b817f063d01de0128a81036a068c0f18ca70f0213cc0ac95f50a5603bc61d944d043a4c44380855705823e34222818f1e662f1c03b829d02510de60d188ee86db1bcc50c430183d605e431041eb97c607ac171833f06d907ae012912b17c60c040f585f106da06d449f436d804a05e420e4301804a05e420e800b02f200945f182e3228a1d6c1bc91ff0502043423f85db06da151c1804379811200f410b853886db06d449f8be286030be468786e685ff1b8c5aa426da9862ed20bccbe302f208a607f85dc82f319645f182e302f25354386912f0502))))) (q (q (q (ReplayFast.packedGroup 6 0x1631f80048d8309ac4c840e381c6067235ccdb3076e2ec231dc56f07750ace0d382b283370d0c1a488e9133257340cd8b62811b57fc046418d83e6435a002c0050c750096012818c8d0f001465d41c1800a07020e6c02503990b2e01282ca8a33009428c4431804a10c2341c0250d990b1600282c4858300941604467800a119a33fc0250f9d0a5601282948ceb00143a14053804a014a035c00500d5179e01285e68ce3001438a42ed800a0bb22adc0050ab519ae0028bb28cc700943314661800a27d232fc0251301196601286608caf00945eb463d804a2aca046c0050119132600284c88a1f00142874639804a2412312c0050c49062e012818a81ef001407b4631804a263a209c025082518660028618899700142654303804a0c0a311c0251dd5187600294408c370094535460b804a2d22302c005111d111601284448153001405445ef804a244a2f1c0051919177601289708ba300149c445cd800a188a2e4c0252255171e0028ba08107001404145b7800a48ca2d2c0051309167e002863c8b0f00144af457d804a27722b6c00511e515ae00296348abf00945494559800a23422aac0252a9914e600288848a6b00143c54533804a2372290c02511b100ae002802a8a3f0094510451b804a28fa286c02514b913060128a58897b00945284493804a296a243c025149d11fe0128a6688fb009451e4465804a293222ec02514bd112e0128a4288670094544441d804a295220dc025150d10360128a7087f700945464369804a29ba192c02515090c7e0128a4086370094529430f804a29e2180c02514890bd60128a5685b3009451742d3804a292a168c02514c10b260128a28858f009451242b3804a28c213fc025151d09f60128a9084db00945394265804a29da12dc02514f508be0128a2c845700945154229804a28da0fdc0251515078e0128a7c83af009453a41b99b4a3acc1058e5083673acc1068da4836329b454b866a8243036c0d840cbab0a2fd204dcdc301b6026c6fc81fb1ba9026e7e6850c8113026c3a4405b861e079a00cc025019628141a688f1036a006413f81b908350066065834d11e206d400c805b0b060114249824508960d340128089225614d49db803d140a0014334865b13e21a7c0468725094e05e474e845d0d82188cb6485fa80b7032c1a688f1036a1f041a880450cb619a41a68061089600640128535140a016c0d9807f0faa3254163405b869a27c415a803d225a016c01280890a6a076c090934b272e147a090c02501124bb200cc0190cce236a00cc34d004a00f48968059140a1a5c00c85388197078c0908025007a2814155829f03b644b402c81d70a7209f40dc875b0eae04f434380cb082610720ebc44b03c609140928039004a14d402282ab03ae00f437481bf024a048407f811b192a117450684850d02032c17c902283c70494012811b140a0aaca2c86e904fe0a7c030803905b21f546e241d7824a00940eb82ab28b21ba403f827e83af281401282ab03b614d42a3861d0cca199c0578dd6838700944649416837309147b441998bc606e443f87c70f921fac00181d6831b097413e41698e4a1bfc18887570e961d540b491a3097a595c00a910b1db505a60b4869917b905a637f872529fa238c38086990bde3ac45dd8325240d01fe332802902d2063403f84010dfe1c949da94731db501fe332877f0e6e06340b484930d3a00a401c8851119e01fc00280db04ea10042818199010a020405888f3131e287c88e82ad2356399407582b3045624620ccc665119e1dfc3b2873709261a7434a8029000a2f1c02e82d30dba43a4156855b0fcd06360b4869d005200e433288cf0efe00140308bbd27723a7433383010faa09d40c687652dfe129a0c6c755045e1e2a0b4c02900722144332823c82c71dfc2008b2a823325bc88a80e28207040c17882648207058c02ac22900aa315c57281030f5621dc0b48ab5023105a635782f5110504666d591f8820701545728025020601b462b8a6f0a9a05fc0518bef02322ad4a95926301de0bc48ec826f004a09b40c6411984de0662081c025018629ba02ac2f110a2040c35e81790eea070c02a8025228a4a9412d81df0502069c682881522f220340b48afb03c63224052924d13a604620f1c1a70c6a0c7c0bf81e319461dfc376876518721bbc18d8be682d310140b4411982322f4a081c1c300aa220c081426580720cfa081c10d0206328212dc10d020629fa0e1c6af02f21ae40b4840508b905a608683a7020706d401c813080ab015442881c280ab0bd40b195cd118e133c081851d0cca009412d80552bfe1dfc3b286ff115501563bf865b000a04340d686552256022402a81690226449a12dc163118e133c08186652601070e0b195cd118e133c0818665260223dc267877f0a3a1994aff87650dfe126c4d6416385c623dc0bc410382c62764012877b1336040a0b1c1630a3a05e450688c682c700943bd810302c63cec90896c305f1058e0b182e3004a1dec08192cd0a3a00144ec81c30d5e07020e1c23305ca2b320e0c7830dd6264c2e685c90cae23e448741638a3a231c2678163273a231a081c1031509058e1b48a0c823309bc5fd410382062dec08c82e305ca00b460f95c92d861a0c1868ca305f2484208cc1a7068a20743d68119137e328a08cc405262a) (q (ReplayFast.packedGroup 6 0x44b402c832100ba00645d7837107072c8449243718cca09343184037807244b402c8baf080a1e1c8eb8f1d06be014402e8a07094e006401b86650c8a395c4248e3d1762365c22c8e6c86731b4c5db844d1dce118473943218c6a1e8a07ec0fd1b9d05067e881411ea90b6e5658c0918310b0e00f8aec852f0b6c87d425598d626ea123c52b289a26420e1c22b08361bc44aa40d3abf2552c1354099848e00a202bc55300ae026414b825480af015c38e919d1c9e3a842b183570a8a39a4a0f8b270b1e03443e487cb0912001c3c882550b8619b432281c31d2d015e8ce8e4f1d42158c55b8ea301a61514734858f04aa0b0ca0f805727dd0b0e55b8ea304722564127860727a20ce474b425586ae52e2069cab706ae0264a5c4057a33a393c9e8911d1d2e0fa402b88890c0e2c4441440998586026412e825527f63a8c0698d7f020619a43858c988587393cb6c8e971d421c7414b8ea301a619140818669073a27446d185c92db62f1a14bc6db012a130a069c5fd13a2034c74e8297065610fc74d42979d3a115c75242718daa368a0f2c1e51d29092612486da84d3156ca5c424980fa3a3a0f2d35b1b4503de126802880cb019407b4133812a09a409981e52762025456d92371dfe15bc092800d0d7e0d341d7834283cb04cc04a8adb1d8a09a415489aa826709c404a826915b6092409982a9121904ce56d8133024a0eec76d852f17621afc3448edb024a194c0f294cf069a0b0c1a1413395b63b6c08e840b072206d41d88481054a24343298457242606740998239201e097c31041339cae120409987292d6a39b2124d3b1012a0eb40f98095081615bc91b827104d2049419091db04920f742298ee0849348dc77c86bf052e0d9412443218ade48dc91d83650a7e0c8476a8e550d7e082c1a1432186ca06d419081411cc50c8609283650d7e1104178814106863964635921308a909c6005809504d2049456d81b5174a48dc2b78db7076a48ec6d9854308821afc6d691d31dd226dc0568da484d3049456d8849076a0eb46d7818d10923b341b281411cb50256028807d012a09a4a3a831113420372134c07d023a02540289475027e0c440da827104d2104c1a381cb07e20e841cd8eb884e3585c2d383710dc109a62d3933d026107c65bd8a9b25962d7a09fc1b50e9617d48eb8131a86209c4b3e819c823725d4126827b0cae0c6c21a8bbe812b01f408e8051036a002ca3a834d012a268408d409586223ad4425856112ea093413d86570a5602545df411b869a0c4408d82f9176a4c3c331857082370aa41a68311136e021c5d5857120b90386b668bb881bb15345d8407d820251d4028945b036a28ec098919b067e156406e961709c6476c8eb84130e9e03841c18abd00fa09a2070cbe301c22ee456e807d15c610f2070c5d3110e038206ec05128ea060c06e40fd84de07c206ec051036a0374a3a945b01fa3ba49e3865281fb262402881b502021564005945b0a1203f41c39273036a014408085590a32264207ec3c91066264206ec1b500a204042ac800b28ea516c06e8785027e1a6428480fd0306262207ec59f04d103761558051036a04042ac947501ba1cbc36640dd830606d409880fd049a087c4c84051836a00ec2af81250072046c01d81b50016037402891d71312151c896805d0b92281c0c88509029e12e426e8619088901460c88125007201443a6874f0f0a1434297859907fa0c8402e914528ea03442538be28b3300ec40b450d8072262209fc13f0b3216843754495802e2142228ce3b068e1144721433d9c8238ec71e843f096238fa19ac07b07662ffa185d6a3297e1d1c6e642f589da503215dc0a5066905ae07f816b04ee0aea0aec4950d464c940c083f6812b0b8c19e881d0f7a21e4279815d02721b8c17a82f105ee121c249830b0982102c331831b012a1432371c2e309e610d235bc011003606d42ac46a98722199c3fc460d8e8e272a1f5d461132108fe34c82f70c1a08fc1f5467191da0d1a11dcaf508b224f202fc23b12a2017cab44437886e075a11dc39104762542082c77302090e5e48083968b37068498a436d83b6166a191c32306d9018e0cb806281d3069c074466386221c620bbc64102ed18f638088b48177024c05d41f78eb607da199c66506650fb61f686da8bdb199493f45df8cca268a2d2c2391c3d052e2f6814a858717f4161458b8e461bf22bac323142112263b1863c88231b6c6ec43978db6104214bc23917d1018e031829684831aa466941458aea1e6a0a1c5410ce105061059400819b1c7c01ac6b7002f0bdc01a801701fe35cc0a2800b0db60d344958867035a48c49b183a70c6a0bc4a7e84cf05c6199c84690cf12ea387c33491b109ba0dac2c588812cae3ce412085e8806b03fc6b98141028a002c36d834d1256219c0d69231074e0bc4a7e864502a608e4126826f072e4b9455d814309fe033415a85df267a06f4b318d770e1e00dc36d8569109238f45d88e572c4600d424481ff1fe5162e36d8eb48afb19a4430454d8b162e92254c3bd095106960d281a109810fde1fb854c808f040402342b38cca01a4295424b8afa0aca034c24b00d10ace4cc82b30cc510de210826c83ab07542d243d9886e46f415a406980d20f6236fd0ab1ba245da36dc66515b61fe2366c6651b1918fe87f817f210d) (ReplayFast.packedGroup 6 0x100400b827b00ae199c202805505c600b43329241011a5b145f285bd0019023625e8bc900e616f46d9405780461004202800100ad015601184050802000402a808d00af2f4c02b8017050d023601184010cce0fc40168bb880af0b8c84640558046100420283f107ea0d34171802d0cca09bc33480e100aa011c12690c7124a37dc1488c991aba01aa011d11d00ae1994126802280ff021404085d101762eba011c07f0002008c2058091011a133c276816b04f5024617b82e309822f6c5f28aa91789023617b82e3118e2f0425e8bc9014a1dcc843402380fe00041de808d0636107433e802308ca145c1788486811b0004048808d1799024613a8023805a01fc88e863700460f4c2a485410bea034c3d98d9e804718dc016911d0026008c74086672bf20d7c5dc408d874e1e1c88e8001077a040c046809128e60f4400d8ad281232efc3328827071102363338001164e00b402b8c6a80ff0234048807f111902460c18001011a102c03f80570cce214403680810ab6018c1de911d012202742a28633010a1744068820901ee1f5426c8e5081ef0ab48da81f702c503460468001081601fc04083b300ae199c428806d0ab6018c1de911d012202742a28b8517ba3bba04ec3490632436c1a1409190a209ec20581a500da02442f385450139023602b802d223a023204ec67d1652217458f408d8cca03da03fc057223a275a02bc34d00ae0f3ca3983d118ea008c43d858516e2214401c866500fe02343c196a7158e142c338408d80722144281833319da0d7203fc3b9005901865818ae714062c1202bc3650306015c137806d0b0a02ec03080d11e3a287c031406180ae4474963866504de199c03f86690cb600b41d9858510a200e403683bd013a018415085830cee0aac09693a5022a046c04641159b8e17bc56a86e513a9018642880390cca247c2858060813b2144332809d123e1b7c056409d90a2161401c803d00da0ef415085830556027437f83330252046c088861d022a0f34015411b899e092c3328dc70bde030c3d387ab067a20ec43b83e308b2149a04ec03910a2092c056928b152e0bac17491430c26164c8ff82db06e501fe2c28851007219940e086af0dd25a9c9d282ab0a160c344f08061152e37bc1a38451040611647f040618cca212a02bd199030635648cc8e0b007a07742a083d30036156c400835c8003199402b89750002018411c91990306017e3338e0b0dd1000602b80610e3a08e4332897500fe199c02f8e0b10a205ec74280010d8609ca02fc66500be25d2030c0570cca0d344ba405f8472185202bd11d0472015c200802d05c600a202bc057223a100401682390cce39fca28834d18d5015e1a4911d08021014867911d080200b49e882390cce015c8cc8bb880af199c016866519b24f442f5403f8a36231c1804037830600b6332806d0b92006401b803f00be00b40f294b904e237ec02b402d80be00e40168061006e00fc00880190b9205e404e8191178a2d9c13786690cce046a0c8c06d03222f240ca84bc832301b413786690cce046c28d81950685046e3328545201a197408d85db1cad046e33296db1bde08241ca409d80da125402f803900c200b40bc809d0b92006401b80110076046c175849f0ef6092c296887d103e21dc3d580c30bde147c1bc84c508f9046e3bd8039049601b408d827b092604fe276910882370d0c01c811b098a09bc33393a50a89046e1a1811b0efe1aa42a2826f056e162c32e411b95c22bdc908409d80be00b401c8495006e00ec00c809d1b8e046c17584c52c6d046e26280d8813b017c01c802d1b8e1254125803700760064036809d162a0fec2628c49026e13cc923409d84960bac3ba834905964b0455040638986079202fc037007e1994031884900323b6c02f83a70022199c5d8809d07320e7c75c83f9175e046c25d84b50afa4fb45c3839f0da6588a08dc495006e00fc332806300be0e9c1fc8baf1db617244058507072e054204ec037007e018c33380190076017c1d3810309fe19941718de9219e025e71e83a11091018e02f83a707ea2ebc01b8011003219a41c1809720ae0dc202fc11f05c6125401b803f002200642e486650f0e10148eb84cf0cce0e1c13780631e3a04fc88e83d109f212c418a838b03ce017c08d40638cce0e1c137865b006e00fc33280190ad210143c3851d0076202c0368645109238f45d88191175e027431c80630b1a0e640e685bf1116218c250844308b211b459e8ebc839b0b8c33286c512ea0732031c4050f0e00dc01f80110cca018c56b82fc80c700dc0c88baf0cca00fc03182fd9d720e1476940638f0e475c202812728ce0c840314191806e00fc3328667176221241c3826f080a1e1c008819105fa0e641cf8eb92bf22b5c2fb85c485fb199c1c3826f0cb61e1c8eb8495006e00fc01d80190b92202c3328103060e511c5e382fd097625d4b1788e6860f040c0c8826b060e199475a8bab176a56f4acf892706710e1e333865b006e00fc33280190f0e475c202803b002219142aa8275175e08e478e8e57109238f45d8838702064e941268f590eaa2b5c1cd88a107431164369439b8cca38f422c8eb8870f0044332824d1eb21d5456b84a68643152c25988fa837f028406340378cce0d7c5038037005a006403681bf00ae079201bc037074e))) (q (ReplayFast.packedGroup 6 0x88e01086030042547494f851e842306d43568c46840b0bcc01040018002091a012c0010049032e00080ca80ef000403b41f7800214620f3c00108610776000854683a7000434141d180020b02010c0010041073600082108383000432f41af800210220d2c0010fed066e000857e832b00043fd41918002100a0a2c001028906360008bfc830f00047bf418380021d720bdc0010c1505e6000844482d700049e0416980024e8a0b2c00113cd058e00089a682c3000456f414b80020942096c00102c104ae0008de48253000458d411b800244ea08cc0011d51045e00092ea822b00048fb410380021e2207ec00117e903de0008c6481c7000418740e180022bba06ec001182903660008c8281a7000463e40d1800230c2064c00118ed02ee000827e8123000413e408b800231ba033c001131101960008c8480470004655401d8002008c032801d09f25b4c6bf86c0803b017c04880bb003a1cbca1d824c803b000400e82e30122019c41f83f507e21fe406d80650d321a245d783bb0116358c12a876103350076000801d00be024441f83f10ff2036c06488090775032616282ac803b00040488067107e0fd41f880db00ca008c567872f0d32133c00e80bb0546032443585f9025e01b40688187090a034c74e8cb500423abc3599637232617ba069c545137503460ce82d50cf5032600083ea8177017c0339311013b00044c840918002019c41f83f100ca1c9404896770cb10246000883f00ca09141f54067800220fca18806507ea10644c8406580021cac3928bd10cea008c33b8acf0d32019c27e801d0e4e4c4cb69883f0796024403282ad059a472c0fa86ba80cb5b3c0b2806481230d3415582771299019e395872517a219d4048806707fe02741a6801900710276395872517a2008c33b872f159e35848df824d00bd019e000853109f21a643978023159e35848fa872b0e4a2f4433a898907a2052c00982d700ce442c8e583ba8123000469c883e80bf0004295402380020fccad384f9107d003600680230ec1016e00087f880af14d42fd927880ab000441f403f8b06467c34f82a11f1900de17b86e88047008c788402d822e26ea011c1af03fe3d2a00bc0c9066d003610285970751000601b800d002e00b401f834d0cce000433280230f0e475c04a8bff036a196c94b91a11626015414c966301c659ac2844055801a00b4011809500ae06d4095929717fe00fc01b82f10cce0d3433285a505ee0004a8381192cc60a62011c037001a005c016803f069a199c000866500461dfc14c96630821008e000803705e200341d384ff002e00b401f834d0cce120a006c03f006e0d3433380010cca003403680550d72395c0ff80230002199401b840b001a015476d866905e24e945e3826304ee3e8c5d7400d807e00dc1a6866718d6102c006865b0cd2016c01b80cd007e0d3433381b9082200dc17882f7069a199413980ad04de09341708b731eb20d841c6822280b700dc17b840b001a0004332803f0cce0d3414c865b0cd2160438f81b91632160401b82f105ee0e5c5dd910d04de4f7a006c71f081600dc17880010cca19a4006812500aa017c75a8edb053a0244a1293a5178e1b74137825d15b2016a048c0010cca38f401b834d0cce00fc1d08056801b196c334871f081600fc01b82f1069a199c000866505320034048850b22161c940088ad318d502460008665007e199c01b834d05321604178840b05ee015c58c910d0e6e1bfc008816911c603f2006c0010cca00fc3338037069a0a64006803f006e0d3402b86bf1b6e082c731405f80ae199c000866500da015435c86bf121900fe01b82f705c60d0c02f840108160d2401f809116fa2aa45b340918ee6231c84380a516c1023604a8bfe80bf023401b802d05ee015c33380010cca0374b31800d074a017a046c03705ee0d0c1718171063e2d7c2028775144e2dba02fc6671b66015c1a186bf1b6d015e33280570002212202bc667006e00043328645069a063472d8f4f00aa15946d7820b073a3b341d68eaf1de23b64b3185e103a23bca02ac3b7005900e603e812e806f00043328039297200dc20594752cc63a7471b845b0ed900de000803900aa21442858851006e00043328039297204bc91b823c80ab19948644039806e060c02b85a9006e232c01c8057041a16a401b83430d8e202402a40578002015c33285770019015e33286671761015677986e90b4500e60008665006e2e942bb8db31b5e1b1c1b28d9b132e232c1a14037806e09bc4288039049600b420083b9076e01b4000866529721ae44248edb1bd21b1c042808100aa0d0c10482031cae091475a8057080e036430d8c03018e1e943d5917910ee0dcc3a0877b04b22fda02bc507258e02b202ad6a70a1500de13a802d07720edc428806d0002199402a825d006e3ad4b53805f0a8a299202ac02d07720edc428806d0002179c33294b90d72212475a86c7177609cc0a391b4806f1994a5c86b910921b1c1a18203004739c473c83db1cd9000600080370046100418b40378046100401b800185ee008c333800100aa0d3420282e3080200b4332801705e2015c0b8808d012202741378d5f0ec102760b8802d0372074c90f409180020d3401184050cca0e5c9a2408d899e1ea4506405780460fc4200802d0cce17aa000c0010046) (q (ReplayFast.packedGroup 6 0x13c0038095010e0a7c00292a50d6e28ec78a8194810f001c01887810e66021c04a8b3b067e01e61628116809f00c40038781246e4d6c1b280870e660cfc59d4031800e2b6c04a4015a842013c03c400781e6044c003829d00be18f404e400780be03cc08991db0622001c00e834d049a03c427c96570a6228040e090f8800f044c07991db069a0c4412686950d3a007434c84f90a624c4c9ad910b2cc6004c00a83ff02a20714b2b8639033a2b3c16780070a92499a003c34d06220934b31839101da009411c829d09021a6433a82370b12093c6358343000e38cc7258e5b0922110ca658f94800f366424081cf0fa21e840038031227a04f47f44007839e1f240038da10282056c48186731b59056e70c8e1b1bba26a47094141862238a472384431c4104f62b29609062504ee0dc8e511b4a3acc01881408227476c089935b01e60c442988781056a021c46182f1252e0e02089d1db09f2044a079c0f3025e001415b41138c120302079c69523b61c9429880f3019e24fc09780f5000a021415687e5013903ce8ed801d0a62019c2878393159d00663c086910c8d0016002801881e33ce471e88491dae4ef2076c3ad2cc502fe2de8204815b14f423c408fa932397201fc245007d003e06c80a318fe19fc3bb800f190e02fc578934f09de21c4439880d0f72224c0478c33015a1122047c0ed001e321c12d80a318fe02fc578842b011d03b606c8bf7001e321c12d80a318fe02fc57884ef286d02f646f8f38801f003c49d8af0801f03640518c7f04b625a45fb80ed289a30cc0518c7f09ca096c06c867f230e21cc09b877721fe03cc07880ed047225a443b889b0f5620ec43a885b094627244e280c52326166c0c0809f014201b4633878f0f2a003c41287e9017a18042ff9457106e0f8c1ab8359089a116462d81130c9e16a46b6847518e20dd41dd411390e2203443a885b1392271406c87470e8a18a423b83050f8e31c414283752696305a05ed18710e620ec05e8de081db096c06c80a318fe19fc272918710ee1eac439883b0eee128c4e28bc9018a464c2cd863f1236181c04f80a1005e03c405ec627106e0f92051c00b15e2028c61980d904b60dec22f8c86814703640768c87029e1c2c12d80bd17ee18b4051897f112a45e4991825681db053c385967f0f0213e487580ed25f63e848da86110c2e1a14075911d0e6a14e409d85c081db053c87584f90f021c2c07685df0bda15ac39a40ed81b24c4c5788bc90c0e13e42798ef6817b03646438573289a5abc05e8bc901b2321c3b5825b15e209cc27b843b113e22fc99c9434817b13ec2788ef6811f51345e44057800a0ada01ec0051c9d005e036806300da07941ab8adb010209a2002c00500ae0a9c03682ab00c5001608980570b060a9c56d80050d7a04f4155922d002e0d4405e91ff1e4e043495285b7011e06d42e381d30d0e03b416e801d2795005e02b82a710a2001435e806d023217bc56a80171616371a00bc113048a00f402b82a7055648b404e9377000a1af442885ef023201b48f181b522da0ef41ff83cf01863ba43d287ab108a206c9368016827b0a8402b400580ae0a8402b803d0226160c1538adb000a02f490e91ff216228e495282ed0d3e0074980400580ae0aac15388510102160c2c28005249626d48f2813d06862b54900821b0f7e476c144848d1b8d04f6089805705560a9c1a88585088e231492589b523ca15240408851047e04d42ce84cb00ae161456d806d123a212c94585dd02520d1c585848d02b5001602b82a7055648b409e809d000a065209ec057054e044c42882ab245a16141a18583048a027406d819505261c1409e80ad0cf23acc101838e8227382c02bc05f069a091408980570b0a030479182b480af1c7c089858501822b6c0868e6723c623ac0ed809d0182399c0f6835d048a0ac485896df00ae142a089c245010200f4092809d0162287c2b6855b01fe161456d823d1db6142405788c30f02044c329423d8102156c56d829f03b613840bc8054839b08e402f419b8286066c2de81cc844708845864157891e4a620a1c147194631740ab82232b92050c60f422398ba055c3378ca882af3174192807713c620743d68157028e328c04a896b0185055e1928c5d00ee0b8c1119407191e0bdcb6681571802278c40d889b103a20bc0a38ca300162c0417782f100be3acc17c81d1289a13fc64e83bd027214da111c2f71952164403b4157849e02720a3c51d00b5050e1728b7a826b08fc428813514da050c5b68851154e04d4111802105a6055c59a877704960dcc9088a972322051c2339353168504d60a188512c2e572410883ff099e08fc1698b8d17062d440528107154e00845b68779065a0b4c23481a3166a4a842b38a97026a4cdc15f823c844708fc5cc414390a2050c1118a98828721440a1824b00421dac12892cd09de4d3c28d88731076180c31f83e708c6009a128c14316ce088e428814304961c3c01083490c0624d45328a97013a051c23393528287214401083ff02862a7422592cb16c1050e3c281430aa2150c349866082870844387961710a214243c281b5064e08f411186eb2716050c1dc818f1d9508f62c384ca84471aac3ad8851048e0084315870f0f0a150411e8222848f0084315876b0a362a6405281a1199d08f6532866b152d) (ReplayFast.packedGroup 6 0x359a000c00b00360004003801f085a0ffc03f8041011e321c63c825b005e319a047c0d50c0642cc44f87bd0f5a20bc420808f027a068406283e718c205fcadb844d02b1023e20683e103ad01fe07180e100ca03dc06483e110d21eac2cd404181c22bcc573814515d5006e0038001001610e2008c1fd056d000600081b5021e0104008801b010203d41be80e5023e4e546aa85cc8083007c00080a3021e06d400383ed00fe2ffc08f80cb096210bc04993950082010c1d8808f1bde082c0e540938ada28d4049802a80ff007c00080d7000e043c1f680050daa049403f892f26b6415c04b40d7836a45cc04280810ada28d405bc0b10139028e00091e5036a001c1f6801f014645cc00286d5010a02043db856d02120272051c0010146003c0da83ff000e0fb400f80b700fe049406584b1097e10bc9ca8a3507620eb41be8093068e37bc0e583d300561afc1058ced00823ed2065c10f036a358c1be85f1020213241e6813080ff043c8f281b507fe2ffc07a807f010a36041e9802b0a8210bc88689791ac502de00080a3001e043c005800707da007c08f806d0daa1ae42dc80e301c201940d084f70ed21a3c94d8eff01a20a74b3740a3add6585c1088335096204ca000c0070002035c05195c907fe02dc0f1826d081a0b443b586030c560cc435385950de6017c050c0a1013902de06b80a307fe5724000800b000e007c05b828d0c062bcc6398c6918320684052859b0662041c2b387a5026e45e461a925f289a032a05bc0d7014606d43c2800707da007c0ab8149016e042c00286d513ee0bdc12987b68217052404e805f2b9206d42b78785000e0fb408f81970216237c78a84cd032a088c3818587053105260c78149029a1a1c08fcc05026648ba05bc00707da035c04e82670eae1d6c05181b50ade13340ce8b390216047c2a186791f7a064409980b682af001c1f680d7013a017c051878507fe585cae481b50ade12e425884b7223a2fac0ab875b04ce282c0ce801b023e3ef406d960c823f1b5408f8ece82af15bc3b2826b0bb2055c002885482af0eec36c8a3a81af0004005800707fe1dc400f85b900be027406b80d50c0613dc325889711265c94a26847f027a30aa06bc7710b722bcc5748ae70d464954248868f235103560f1813d18d1000600380650016038427b80e30342022c06a800f0ed21a3c2ba800101a10356071800b01c2068400f95c907fe037407b8331020e02942cd85670f4a04dc8bc80d124be03f4a26805e8143513423f401f803e2d9c005801f16ce001c5b6805f02b6008428d8a9906f6201c5a9944d16ca1bc415d8156805f1bc415d401f8692007c0bc8a98803f008428d923910ee1eac00f859b16c1007e0af8b53026e008428d923910e61ee40ac80ef12d22cdc0a9802f16ca073c54b883b10ea216c28e86db02b602841de83c707c60d5c06a8b47089a0fc400f8d63267612c4980401f803e1af480988d681ab035405c805f07e2035c9a580db106a0ad206bc36d24f207b44a340d58d2a0352050c6410172147402f815b003e1af43f9883302ee05ec1b3837506ee0db480982df0cea035493c402f925200840ad83910a3624b40af8b53247221c443287ed29e604dc43987b9003e1dc458583bf02b20f0c01780a101ad057e010851b247221dc44d88730f72056c1c8801f0ee224a4496815f258e2d94043813916160efc0ac802f0142027c0f296bf01af035c3cf41e5805e1bd437b82ef0b624fda0e7c0210a36073c5a9800116ca079491c88730f7207a4afb8a9883d3008428d81e5247221cc449805f039e2d4c0008b65013a007c9aa85d516d9079602f81cf16a600045b2809d09ae135454c935516d9073e010801f0ee2146c0bc8e17153105e638f815a82bf085402f801f0a36008410e8b370936073a0adc15f02b62db20afc02116be007c35e818302be05e42fe81e516c6002c54c87710d1e13d49c988a7115a224c44d93710e2d07960bc81db862209220bcc021003e1af40c196cd0c063bea0afcb670042007c35e818316be127c28d868f2afd055e1ff8b60828b051426f401f82ae051c00f415786860bdc09a401f803e2d9c0038b6d02ae0ffc0f2415782be2d8c1a18b672b922d1c35381072c2e133c0038b6d0a36007c54c81a1004207345928157012a180c40385d716a608740e8817903be0ef41f2883d108620143d781e911a6030a0abcb5f0a3600840ab8b6082bf0d0c35681db02bd07961238b6083b70d0c03d8367021e146c010851d0eee06a40ed837516c202943159341289601b432a823f14d9076e0ed849916bd076e1a186ad03b6057e5b381b502bd076e1a1807b06ce146c01095a110e22114a198b610682051a0e9c689006d073e41895a0838b27b404e41bf8192022c9d380d08207040c58c415b800e016a05fc6bd017d054602e803b0d0e44b20a7c6a3092225da0a2c34f113d05060a79310827b166c8c1925482271a8c248950881e7133c23840f1a34e036c24540ed80de06fa043c5ab0c52502a03cc6a505d216e4904404f884205f200cc34b00320f1441b879708521f1200cc427084a473a00bc0171b45001e8ed8019000e13e404a83ff02665b4c78e838c8033001c8ed80950a62013c04387250556033c080814501da250400d807922e60062076c0792335021e01888c3015e)))) (q (q (ReplayFast.packedGroup 6 0x142c3018ef68013000416140038002000c132800903420b0a004c00100060b0c000800318fe046c047801f0b72099436d8009240e003c63192551132227c454884d28660d9c9a593490c861a843a687550d961a2434787331901003e000800318fe002490381530236023c00f85b904ca006c99d8375184a1a843a68c130c861fc45f98833077a003c44f88af21661b2c301868908223202007c4f30f7a1eb442080c507c605fc22c81588013000c000808f003e31fc0e68bc51372099400d8391001231b4351800f07d2016412190b30c4e18a402988af10be1eb407686010426031421181810159014e0008003003e023c63f801b039a2f140048c6d00b2245c5f990b30d46054c08d85b90db601e450786c918260b8c344868f190242c402980af07b2140c8a28839014207b40f983c9078e08b42f8927906b627e202cc6a3023616e41328899113e22a43de8079141e1b2460982e30d121a3c64087ef00a630bc267813702b2113c109400f84ca04f463140098006000463f8265011e006c00f80091132227c454884d00f2304c612934b0d6a318a004c01b000600040a98c7f003e023c36d92552166245c6318bf326760dd4419874d0eaa180c6408411003a1cda001c08f0eee006c00f8003001e096c33f8c7909a248e443892cf108a21945fb8009021a016463888bb08421234619817d06ce018463380b9106635c41de84ab15e10186268923910e221142a7405984b630949a586b518cd002600f808f000619fc3bb825b001e31e42689239259e2fdc4388865108a21d442d8c1700b231c4004854f18cd00260078c79003602e499d836f00121d340de81730de21be46bf8185190e46d46194059891a2392004d33b06de06f420f84a88007023c00d801f039a16e403084bd0936028c4b9887510ee22a444d891708ba00240f1800303ae25b424d807905a218ac2068c2504da1b4402c400989361a3c30181b7179d000e030801f011e126c051897310ee226c48b845d10ea22a403c82d110e220343ed81cd097a148429985b900360e4400086db1276050412582c908fe0bc460e95db05de021c3a386270c022f3c344868b015e36543e392a5228a1e743f5828103be07b430781990006002403a820e8147139c27484d103c60b2449d81d680c313940d4808f003e16e48c3925110ee18042ff87ab01da007c04785b90352018424d830a80c3023c00f919300da006c0008c91093616e4abf82e905c6464c0368777014616e4a018629285a06a41c8806111fe2b2c3458c250a7a057457440a38d9e18fa050c1210f25025e0d4813e811f025c04780e1003603fc0fa810f010a02044338624812f023c070800101a6038c0d4805f012e02749aa893b037d025e06c808b0d46023c070800101a6038c0d4806523da03fc0d682e326560462047c01f0002034c02f80d90236023c0518119012e028c171808b0d4613a4071849b29b221cc3dc887510b606a4106914b0d1e01943f780a08147022c35184e901c6126ca6c88730f7221d4454880510b606a4082811300ca025ca85937b01ba155c050c0d1026e0efc0ac818112c1025e071849b12f9023e00d800101a6036408d80e3011e046461282f501ed023e00d80d90002034c071849b29b221dc3d58875115206a436d801f1d3a0d3417880dd1426524c0fc80650d1202bc99d934901ee43ec0528a09018d016642c847e80a3526c156402f800a071200dc05b0003007c0e680070002006c017806d001601442dd807303c60b2425e84f500b25b3412d849d0d1e023c1368649115e229c42f882f1126053c19180a103ad024ea26809c811f1a3c0da810f1d96436202cc01b000e00bc00f805100e6078c03680010f0a15bc02c809c80a3002c017806d00360004003836902862b9402887850ade016496c8bee80b306d404a803900ce180c5ff92970622190405e4051800e00040a1800b15ca0da4017806d0036007c62d80950c064b645ff90b317de315444c81eb1152044a017c01f003601442dd8001000e050c30183690ed600bc074928718a607345df85a909e2002c57280c325b20dec3d387ad17de30a441d8893113e08741f2864d077a1d1439089ef0e2d0146000801b000e01440178359011d01461b481430c060a3a017c00100b2014401780931d1e0c441ab81832d9a2ec4611806681270004aa0800103065b3477740518002014402cc0590002060cb668e27036a215caa0408f836a023c02c8785005e00042bb966300ce1054a67809d0172237c6b78e1d1b7a116c711408f80b200bc00d8001000e007c04e808f1c1a16ec0a181b52a62285c30f832b0126180c707409386220264999900300cd023e017805901b6187a03fc05f2dd2027202cc001012900be000801f000a00bc3c2856f2b9202cc02c8125234e2f1c4914059ab921e140da8005003e0bdc2b791a712460d445f5402f800206d400f96cd030600bc511836b043201644fb81b5000a0d8c9dc81890a86550459c8cb521b2430c0928f04805f00040c196cd1d85006e017800100ee0d6400d80c9040e15bc045848f1d7d00be003806509e2000403b835901c6007c03980d903061da4347849d075620ac4168853115a11ac07d939301de0b8c747808a8037128c003800b0872001c03284db0946000403b80d903061274b66800b000e) (q (ReplayFast.packedGroup 6 0x1840ff8e3508b239d2030ce4508b23bba02cc09d001207aa028c1ab0a3a1b6c35282e71a6203cca0d404180820272027d21107ad01061dc802901e2010445a804f1cf6036c11f80010aee16a442881351a820af490e89af1896177409489bf24a20b94301898c809f0ee401480db055e09148ea85cb129e2f52020c5770772036c73d85cb0b9e00a456d829f13da09340e094ff02da04d201cc1f70139008e2f8812e803f04b4122890704d5003e04a805a80130e44004801f011a00241c8801f000a003c0058007013a017c000802315c208740ed824c804700241c8801f001e0d0cb66828300763a3c1888022803f0e440048095003d009e122825d1b85007e000805f013a003c004800b000e007c188802715c20874019c34d0499009e00f800f06860e44b668027069a06e2013c01f0622003c1a183910047001402f96cd1c724d6c017823a803f000402f809d001e0d0c004800b000e0e44b66801f15c21b44a26821d0d02008c01383291966309c65b82e52075009e5848ad520762c3a011c39103360ca40b1401f8002003c004800b07225b347598391000e0bcc0cd8163016a02ea007c0bf0012002c00383912d9a027402f8001003e008c00780270a3e2a9c0d38033152e1b4456a8041003500ce0d38038804f003c1c896cd0012007c05f8eb300020bac04e805f00461dd419680bf0016001c013804f0bba1b44a2682c705b21a94378805102ea1a3c3658033114a18ac401822b26de077c0e840518d4a00041758775065a324caf1827903be2054389871103a2144431581c2809f0bac3ba81a706aa01063888846804f0004175800b000e08a424e85ae801f0e44b668009013a017c00f802300021dd405f800b000e068c0078329004e0bac649840f03be207440d87ad1136261c06185dd03a210ca013c0010652002c00382d3152e1b446658bec804700043ba80bf0016001c01081e705d60d146498819103a077c45487ad004e0cec02080fb0045010600081d102c23aca013c2eb000e03ec048401f80021dd405f80090016001c00f802103ce01cc17583450122206445480fa803f0004004801f05c6009c03680bf0016001c1c8809517fe0104627846f045208bc35182268083125c0fd822f0652068c01cc6030af1009e0368001036a002c003839100e616bc24b809510ae2e349658a9e803f01b400483910071003e05f800e80371834263401980a20ada007c3912d9a3aca004c39100b5000e1ea894a8003002400080030032003c00f801b094606a40a581690932123403b808b2dd601ec1a0841f06ce03dc1b980a510e221dc1f787ab027245a4070806d03e9007e00480010352003c0a580190006006c02f806501921264273848d00ee022c03d834106ce03dc1b980a52b1221dc31787ab01fa45a403681f501c243f403c401b801200040d4800f0032000c272918710ee1eac00f801b15e6166c2468c69028e0d04639401f8012003c00c8003003e12340a38c7303ea1ab4087892e803f000c00484e5000206a400dc60324a2009c2d481d2800300640048001091a09b2000c0030012006424c836900020d0402a4019801e0164004814b0002006c12580191c5614a44388865108a000c00f804100ca2734579808f18f6013c63996eb00f6107cb02836729e64874a198c3521f60744634404f90ee1eac076889b10e2219425284ab009e0bbc37a85e50b6616b42dd80610a79010600d8019000214140048e2b0db60104064860321a5010602c80090296000400d824b003238ac294887110ca000c00f806f00ea0ef4038804080eb227420f84212dd62ba2038c24b0a5203849678ac110660d9c0278ae906ea016a037c0590012052c000801b04960064715852910ee1eac43987b910e22194001801f039a4a0cadb83bd083e5bac08a92cf24b22f0c5f8937f18be01bc6168d8f089e0cba037d6c3043a400a02cc0090296000400d824b003238ac294887110ca000c0f181d7059256dc20f96eb086d006e004814b0002006403786230a4a21dc44d8873112621c443281e303ae1bc40e684bd00b2006c00186db0c061934aed8717013a18ac2d48689081a01c41de8d7f0fda518423f89ed2b720d34815406f80b2006c00c800900021b6c00f95a110e22114432806f011e31ec269854f18d201d41de807080eb1fb447e8c3480df016400086db00dd01c641983ad109101be3018ef080b300640048065019205a402c83bd00021b6c02a809d031602e40bd884880b3002407181a9270621c443287ed11fa034200cc00100b601d400c871f0591006602c801f00de01c400481a9012e01d41c880030e3e038447f95a107ee21d44398181013e029442d883b15ce0d043098ae90c061f5caed802707ca1d1c31386290b66021c00c847a812f01d402c806d101e2bca03ac05900da00240a5800300ea01940f183f702fe0c24a9540758006002403a84ef00b201b40a583090c7d023e0a5806503c62fe47b095a080f351340684059801201e402c801b0e3e03843099192810f1a3429e40798012052c0f1809d000600240e684bd289a11fc37980e329ce180c27588732bb6224c2d481d30e2d016602c807583c6073425e80e302a600248b180930bb90166004814b012d014e4f68dc2801f08fc00140098002000c004823f190213d40a980d30db6) (ReplayFast.packedGroup 6 0x41742ae4015802e0d34126809d004a087c12f80150be208fc0164017800e0d34126809d002b000c154834d043a0bdc07f8343152e1572008c05f101e027400682f706860024178834d1b32093c12689ed043a004400a8051093658da00ac0031d66369400a8f548023000c0038a971ca1003602f8003001a0bdc004834d05c60494000809d002200cc10e825f175e005c00d85e915a2395a00dc27702de002cadd818c802f000c72f401380063942008c003013a0bdc004834d1ca200cc10e806e801b0d3400d8032800700341888003002e072456d8099013a0abc36d80310af60bec18886cd00ce0224390400d801a004c00181c901b60aba006c013002e00a4013800d01fe040400e9237002202740e4824d002e004c8cd82390ad2000c462821f004601241898da5152e4c3caf0836d00990036009800c804f004c02e401d8392004c00182ae8027017c00e801305ee07241268025004e5b340018481056a07241268025002e048c08e804701f202745ae802b042e0782013c01718a1007600981c9049a005c2bb801b804a31aa009c0170392004c00d810101f20bdc4d0809d00be071414a8f21035e01aa00dc013023a048c00b81c9003615a4008805f0472040407c824d038a02745ae825f00d617c49e8804906262e9200dc013002e0724021800f013a03e4790805f038a0a541d6806a8027000c00984810569004e17180170392004c2b482f105ee00240e68001013a017c01b880f0776000c00b91a1118a0d0c0e48047049a087c7db819f036a341402a8819102a007440280268027000c00b92972342027402f804f118a005c02f880f013a073417b8009039209344f6821504c2004c0038a9706060eb409d40138d1200040e682f706860bc401082e3002e072402d824b02f60eb400d8013027605ac9808051269226ea027c0030569013600181c9055e0ab41268017013a27b412f8261043e08841e0922f020619d407c85f106fe01aa025d229052d009e394832d06860c4c9f1804b009a069c9b78513168a04dc54a401d802e0fc45d240138b02442c00e9663002633b41e983f307fe040a008c391001d000e001805e801b005c0e484ac8007000c2bb801703920274008831105360a740e2824d043a0bc406693c5004e001c0068a970461009e04e81c900220c44126821d05e24f1400b829d019a0bdc14d80030aee071401380af234631ac1a189bb00a208c2013d3c5053a0a6c00185770502005c0e4800d0462148c0294011813a000c2bb80170392017402180df0022009c03481b5049a059c0c7922e804f15dc00b81c91b86009c4f688552445004602e82a30006010c000809d047215dc140801703921b6c12689ed0a760704013821d043e11cc2b7800901fe01241a18061062636944a28da28007000c06d805705360724008804e80af000c06d81c9013a005c014919b00c6015c020806480af036c02b96cc80c7000c06d801700520cfc36d805b0082018c05780a123d5018e001804f013a036c0e482b7002e00a4145833f00b6010436d80ff13da005c0e4872d0a4651aa027c00301b602740e4804f06220a6c178805f03de4f14060404f8006036c04e80170392013c014919b00c65b34032c16515b607bc28a406381b604d402bc0f104824d4c28a404f8006036c0e482b701fe0a0400b828b00520cfc0008057095e01840508a9714da013a030c6db206a47ac4dd86b300a5015e000823f026a015c1eb849905fd015e11f95c900a5000e02f809d0006072414e829b05e2030407580a7289a4f12001c0170052005c00182a3025d01460008933152e0144b1b405383620002001c09d002e072415b805310a204048cd8057004e000c9228f2308ae10fc2da82092199015e374800900020acc1a182350df617cc1dd90fb00ae4f1449982e70b69015e10e81c680a7072404e80170516214419f86db0df6014c3748009002e072411a930f077627b402b405d802e04ba02bd4550446178a001c0170392000a01bc31f00420b8c01a8171000e07c200bc05f002e072416286d5002e017404a8037001201640ee87e2806f049401b809c802f017c00b805d00ae0274040808505e20c440e483b70766018402a80070016215488e821d0155018605c8833175e15b49df808280af005c17b8035000201741a182e300da002454d831f24ea11ba00bc017022e018a00bc057000e01b4031801700ba002c0da893f004204d40008ad50bde4b2c665405780c6015c042910b00c6017409a809d0daa0e4403680170686062c1d9805500020b9c04081c900ca26ec363846d170a018484181bb1fc5019604e8adb13da00040368017026a0d0c173809d13b200e40e886871d5e0444499406380be016c00580070daa01740e4801900420004004814315364b2c18f4019836a0adc3c295c90d360d4406780f10d2e00640c9822480bb1b54032805d00da018c0328073101617240e481510a890176032809d00be01cc02c803710160724078835126a600ec02e88210db627b201dd5bf003100de40585c900763c840a88a07006e088c0ea407380be01949ad806d0102005c3b182090daa3b0c030855b0d71019618881c900be093404e81c926b6049412e8073056a036c03286d280e707249ad8125053a1942038c09d13da017a037c3b700b6001c00582f880cb))) (q (ReplayFast.packedGroup 5 0x4122008c00b000a0034957800f048a000c11f80111476007c74982f923360d4a008c00b001e001400680031476011400f8200801f000c02c800f00160764002800d255e0914001823f000228ec00f8013002208ca009c14305ca06cc4118f5d05f1003e0058005001a000c004800f00fa5972007c003001600141228009008a003451d801f2ad2000411f92af00260b9400a801701261a0436b800e802f2634194831d1591005600580050012487414f965c8027000c0058005048a00240229569047e00349578a9714da024c340800f8a0a5bac01483a28017002c001800e802306d43c285590d2e1adc129803880170034009800b0db6000c05b812f06a2202c01780110075004e0018009001a0adc06d800b0002016400d8e37002a0634463885102aa061a005c00d0006001c0058001056e036c00c8009005a050c00d80150652061a006c311001a2684001c0130772000c0098041002e06940958a3b0329005e0018a3b002604bc0808855002e009401183c103c1000e00983b90006007400982a501f20404010802b076201aa00ec003054a1d8c0384003802612042bb834d0005004e0098763001a1ba400e82ab003a004c3b1800d0dd21a2409a82c5054618ec04d921d21f500760098763001a03c40978351000a0ab400e8027038a3992013c005076e009a009c7630025007e00f809c8007000c20b402d83d60272015c295013900a64cf809c804f000c2f440219e42027200ed3530139006e0018f72802f087c04e401580063db2009c01b002a00141dd800d233628ec09787c3048a21440098001013a0aac14f80f9118a005c054804b28ca065456a8dc7118613a400e9210802b006c006809d002a000c16282ad10aa087c34380eb0bd1007600089cf152d006e1b283b7002b000c7288003001a04bc07c810123360274058885113da21546e182230022087c1a18a970be201ac15c837f0ce9004e00a8003002609140ec800d007a0274842812f23360eec07c80a900aa005ea2d86b70a023ef40ca401586ca004e001800d1c9d004602f809d043a0c543ab807e801b000c1a682e3001a004417b81250012049c0098fa91efa005401a8e6b000e417200ac0031e0e0edc7c5844d07be3e7c7d2841706560f6c7cd4013801a004417b8009013a0004010805f00da0d341718015005e00d418f81a713c620743d6916916de07449878012802b00340088127013a0d3402f8295010a020401582f7049a1c7c110821d04be2ebc50080e700262a5c003869d0c0a26ea008c05f0022000c1a68e5a802300440068015002e0bdcb114017802a0aa400380ff00060d3417b80090686) (q (ReplayFast.packedGroup 1 0x2400596cd000a0034957800f0002004c0038ea1030e5b140c6401380020044004800b00065b34002800d255e003c0a18e9305f20ca4358803f030e) (ReplayFast.packedGroup 0 0x2f80030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37936 : (runProg 6 (evenMask 217) (s37936,get4 s37936 0) p37936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h38 h42 h70 h76 h84 h88 h90 h94 h96 h102 h104 h106 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7396,(R u1 Z3 1)⟩,⟨Z978,Z4692,Z978,Z978⟩,⟨(R u104 Z2062 104),Z5472,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u38 Z2765 38),(R Z6835 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u76 Z176 76),Z3767,Z7737,(R u76 Z176 76)⟩,⟨Z1235,Z4865,Z1235,Z1235⟩,⟨Z2235,(R Z5749 u96 96),Z2235,Z2235⟩,⟨(R u113 Z2955 113),(R (R Z6936 u6 6) u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4146 u96 96),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1470,Z5156,Z1470,Z1470⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6063 u6 6) u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7042 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4426 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5290 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2575 113),Z6568,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3293 127),(R Z7245 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7638 u94 94) u108 108),(R u65 Z27 65)⟩,⟨Z1053,(R Z4751 u84 84),Z1053,Z1053⟩,⟨(R u42 Z2084 42),Z5630,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2804 u102 102),Z6872,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,Z7763,(R u15 Z305 15)⟩,⟨(R u90 Z1323 90),(R Z5069 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2267 u12 12),Z5784,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3018,(R (R Z6979 u6 6) u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z602 76),(R Z4192 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1509,(R Z5195 u84 84),Z1509,Z1509⟩,⟨Z2467,(R (R Z6089 u6 6) u70 70),Z2467,Z2467⟩,⟨Z3203,Z7129,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z760 15),Z4502,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,(R Z5316 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2634 113),(R (R Z6718 u6 6) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,Z7279,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7679 u108 108),(R u65 Z69 65)⟩,⟨Z1094,(R Z4774 u84 84),Z1094,Z1094⟩,⟨(R u42 Z2139 42),Z5696,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z2852 127),(R (R (R Z6896 u6 6) u70 70) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3879,(R Z7833 u108 108),(R (R Z375 u6 6) u40 40)⟩,⟨Z1364,(R Z5091 u96 96),Z1364,Z1364⟩,⟨Z2340,(R (R Z5955 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3086,(R (R Z6997 u6 6) u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R Z4244 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R Z5220 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R Z6190 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7165 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4542 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),(R Z5365 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2669,Z6745,Z2669,Z2669⟩,⟨Z3460,Z7329,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R Z7702 u94 94),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z4827 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2155 42),(R Z5727 u96 96),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u104 Z2899 104),(R (R Z6915 u6 6) u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6026,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3115,(R (R Z7015 u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨(R Z697 u6 6),Z4306,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1761 u102 102),(R (R Z5260 u84 84) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2543 49),(R Z6450 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z7187,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z922,Z4628,Z922,Z922⟩,⟨(R (R u38 Z1945 38) u40 40),Z5407,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u49 Z2706 49),Z6775,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3515,Z7358,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R Z7441 u94 94),(R u1 Z8 1)⟩,⟨Z985,Z4700,Z985,Z985⟩,⟨(R u104 Z2066 104),(R Z5587 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u38 Z2773 38),(R Z6843 u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z190 u84 84),Z3794,Z7742,(R Z190 u84 84)⟩,⟨(R Z1260 u26 26),Z4882,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),Z5764,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,(R (R Z6943 u6 6) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4158,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,Z5181,Z1491,Z1491⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6070 u6 6) u70 70),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z7049,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4450,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,(R Z5300 u84 84),Z1813,Z1813⟩,⟨Z2594,Z6624,Z2594,Z2594⟩,⟨(R Z3316 u96 96),Z7251,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7643,(R u65 Z31 65)⟩,⟨Z1063,(R Z4757 u96 96),Z1063,Z1063⟩,⟨(R u42 Z2093 42),(R Z5653 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z2811 63),(R Z6876 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,Z7768,(R u79 Z328 79)⟩,⟨(R u90 Z1330 90),Z5073,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2316,Z5788,Z2316,Z2316⟩,⟨(R u127 Z3045 127),(R (R (R Z6983 u6 6) u70 70) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4209 u84 84) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1516,(R Z5200 u84 84),Z1516,Z1516⟩,⟨Z2477,(R (R Z6095 u6 6) u70 70),Z2477,Z2477⟩,⟨Z3214,Z7134,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1843 u40 40),(R Z5341 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2647,(R (R Z6722 u6 6) u70 70),Z2647,Z2647⟩,⟨Z3394,(R Z7285 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7686,Z88⟩,⟨Z1109,(R Z4782 u84 84),Z1109,Z1109⟩,⟨(R u42 Z2143 42),Z5703,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z2881 u24 24),(R (R Z6900 u6 6) u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3883,Z7839,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨Z2344,Z5970,Z2344,Z2344⟩,⟨Z3092,(R (R Z7001 u6 6) u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),Z4254,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6226,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z7170,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z864,(R Z4547 u96 96),Z864,Z864⟩,⟨Z1912,(R Z5371 u96 96),Z1912,Z1912⟩,⟨Z2678,Z6754,Z2678,Z2678⟩,⟨Z3488,Z7340,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z7719 u94 94),(R u65 Z130 65)⟩,⟨Z1167,Z4845,Z1167,Z1167⟩,⟨(R u42 Z2159 42),(R Z5731 u96 96),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6920 u6 6) u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R Z5142 u96 96),Z1403,Z1403⟩,⟨(R u42 Z2361 42),(R (R Z6034 u6 6) u70 70),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3121 u108 108),(R (R Z7025 u6 6) u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4326 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1770,(R (R Z5265 u84 84) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z6482,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z7199,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z941,Z4636,Z941,Z941⟩,⟨Z1977,Z5415,Z1977,Z1977⟩,⟨(R u113 Z2727 113),(R Z6788 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7484,(R u65 Z19 65)⟩,⟨(R Z995 u24 24),Z4710,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2076 104),(R Z5600 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2788,Z6847,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7755,(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),Z4902,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2245 42),Z5775,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2992,(R (R Z6968 u6 6) u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),Z5186,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6079 u6 6) u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z7062,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),(R Z4470 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R Z5304 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2608 49),Z6690,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,Z7255,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,Z7649,(R u1 Z38 1)⟩,⟨Z1071,Z4764,Z1071,Z1071⟩,⟨Z2125,(R Z5660 u96 96),Z2125,Z2125⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,Z7785,(R u79 Z340 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5078,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2326,Z5860,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R (R (R Z6988 u6 6) u70 70) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4214 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5205 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2495 104),Z6118,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3224,Z7142,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z788 79),(R Z4530 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1850 104),Z5351,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2658,(R (R Z6727 u6 6) u70 70),Z2658,Z2658⟩,⟨Z3412,Z7290,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R (R Z7692 u94 94) u108 108),(R u1 Z92 1)⟩,⟨Z1141,(R Z4788 u96 96),Z1141,Z1141⟩,⟨(R u42 Z2147 42),Z5707,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6906 u6 6) u70 70) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3982 u84 84),(R Z7843 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨(R u42 Z2349 42),Z5990,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3096,(R (R Z7006 u6 6) u70 70),Z3096,Z3096⟩⟩,⟨⟨Z669,(R Z4272 u96 96),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7175,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z886 u26 26),(R Z4552 u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1919 u102 102),Z5377,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2690,Z6761,Z2690,Z2690⟩,⟨Z3495,(R Z7344 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3758,(R (R Z7724 u94 94) u108 108),Z153⟩,⟨(R u88 Z1218 88),(R Z4851 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2198,(R Z5741 u96 96),Z2198,Z2198⟩,⟨(R u49 Z2930 49),(R (R Z6924 u6 6) u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u42 Z466 42),Z4048,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5146 u96 96),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u42 (R u38 Z2365 38) 42),(R (R Z6043 u6 6) u70 70),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z7029 u6 6) u70 70) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4350,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1788,(R Z5271 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R Z6522 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R Z7233 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z964 u84 84),Z4644,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5458 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2738 113),Z6820,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z7385,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7592 u108 108),(R u65 Z23 65)⟩,⟨Z1046,Z4718,Z1046,Z1046⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5607 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2800 u102 102),Z6857,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R Z7759 u108 108),(R u65 Z239 65)⟩,⟨(R u90 Z1316 90),(R (R Z5062 u84 84) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u42 Z2253 42),Z5780,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u90 Z3004 90),(R (R Z6974 u6 6) u70 70),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4182,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,Z5190,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6084 u6 6) u70 70) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R Z7122 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),Z4492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R Z5309 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2623 113),(R (R Z6713 u6 6) u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7674,(R u1 Z45 1)⟩,⟨Z1076,(R Z4768 u84 84),Z1076,Z1076⟩,⟨(R Z2134 u106 106),Z5668,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2846 127),(R (R (R Z6890 u6 6) u70 70) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,Z7791,(R u79 Z346 79)⟩,⟨Z1343,Z5084,Z1343,Z1343⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R u127 Z3063 127),(R (R Z6992 u6 6) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4234 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5212 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6168,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3228 u94 94),Z7161,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4537 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1863 104),Z5360,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2665,(R Z6737 u94 94),Z2665,Z2665⟩,⟨Z3452,Z7297,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7696 u94 94),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z4795,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2151 42),(R Z5714 u96 96),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u88 Z2892 88),(R (R Z6911 u6 6) u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4005 u96 96),(R Z7847 u108 108),(R u1 Z426 1)⟩,⟨Z1388,(R Z5127 u96 96),Z1388,Z1388⟩,⟨(R u42 (R u38 Z2353 38) 42),(R Z6010 u108 108),(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨Z3106,(R (R (R Z7011 u6 6) u70 70) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z693 u6 6),Z4290,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u42 (R u38 Z1723 38) 42),(R Z5255 u84 84),(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨(R u113 Z2538 113),Z6414,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R Z7183 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z907 90),Z4576,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1929 38),Z5381,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2697 u84 84),(R Z6768 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3508,(R Z7350 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,(R Z7729 u94 94),(R Z165 u12 12)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4856 u96 96),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2214,(R Z5745 u96 96),Z2214,Z2214⟩,⟨(R u113 Z2946 113),(R (R Z6930 u6 6) u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4138,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1447,Z5152,Z1447,Z1447⟩,⟨Z2377,(R (R Z6055 u6 6) u70 70),Z2377,Z2377⟩,⟨(R u63 Z3140 63),(R (R Z7033 u6 6) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4358,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1798,(R Z5275 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2571 113),Z6548,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3273 63),(R Z7238 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z969,Z4678,Z969,Z969⟩,⟨(R u104 Z2010 104),(R Z5463 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),Z6828,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7389 u108 108),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7424,(R u1 Z4 1)⟩,⟨Z979,Z4694,Z979,Z979⟩,⟨(R u104 Z2063 104),Z5486,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u38 Z2767 38),(R Z6836 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u76 Z178 76),Z3773,Z7738,(R u76 Z178 76)⟩,⟨Z1247,Z4866,Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R Z5750 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z6937 u6 6) u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4148 u96 96),Z512,Z512⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6064 u6 6) u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3162 127),Z7043,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4428 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R Z5291 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z6590,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3295 127),(R Z7247 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7639 u94 94),(R u65 Z28 65)⟩,⟨Z1057,Z4752,Z1057,Z1057⟩,⟨(R u42 Z2086 42),Z5641,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z2805 u102 102),Z6873,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7765,(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),(R Z5070 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z5785,Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R (R Z6980 u6 6) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4194 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1510,(R Z5196 u84 84),Z1510,Z1510⟩,⟨Z2470,(R (R Z6090 u6 6) u70 70),Z2470,Z2470⟩,⟨Z3208,Z7131,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z761 15),Z4506,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,Z5317,Z1834,Z1834⟩,⟨(R u113 Z2635 113),(R (R Z6719 u6 6) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,Z7282,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R Z7680 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4776 u84 84),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u42 Z2140 42),Z5698,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2855,(R (R Z6897 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3880,(R Z7834 u108 108),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1366,Z5094,Z1366,Z1366⟩,⟨Z2341,(R (R Z5956 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3087,(R (R Z6998 u6 6) u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),(R Z4246 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z5221 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),Z6194,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z7166 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4544 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1880 38),(R Z5367 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2670,Z6748,Z2670,Z2670⟩,⟨Z3464,(R Z7332 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3730,(R Z7706 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),Z4834,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2156 42),(R Z5728 u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u88 Z2900 88),(R (R Z6916 u6 6) u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2358,(R (R Z6030 u6 6) u70 70),Z2358,Z2358⟩,⟨(R Z3118 u108 108),(R (R (R Z7022 u6 6) u70 70) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z704,Z4310,Z704,Z704⟩,⟨(R Z1762 u106 106),(R (R Z5262 u84 84) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),Z6454,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R Z7191 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z926,Z4630,Z926,Z926⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),Z5412,(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u49 Z2707 49),Z6776,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z7359,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7448 u108 108),(R u1 Z9 1)⟩,⟨Z986,Z4704,Z986,Z986⟩,⟨(R u104 Z2073 104),Z5594,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2775,Z6844,Z2775,Z2775⟩⟩,⟨⟨Z194,Z3799,(R Z7743 u108 108),Z194⟩,⟨(R u90 Z1262 90),Z4893,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,Z5765,Z2241,Z2241⟩,⟨(R u42 Z2968 42),(R (R Z6944 u6 6) u70 70),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4160,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,Z5183,Z1492,Z1492⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6071 u6 6) u70 70),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3166 127),Z7050,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4454,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,(R Z5301 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2596 49),Z6662,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R Z7252 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z7646,(R u65 Z34 65)⟩,⟨Z1064,Z4760,Z1064,Z1064⟩,⟨Z2109,(R Z5655 u96 96),Z2109,Z2109⟩,⟨(R u63 Z2814 63),(R Z6877 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,Z7774,(R u79 Z331 79)⟩,⟨(R u90 Z1334 90),Z5075,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2317,Z5836,Z2317,Z2317⟩,⟨(R u127 Z3049 127),(R (R (R Z6984 u6 6) u70 70) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4210 u84 84) u96 96),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1520,(R Z5202 u84 84),Z1520,Z1520⟩,⟨(R Z2478 u40 40),(R (R Z6096 u6 6) u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3215,Z7135,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z768 15),(R Z4516 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1844 u40 40),Z5342,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2652,(R (R Z6723 u6 6) u70 70),Z2652,Z2652⟩,⟨Z3395,(R Z7286 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7688 u94 94),(R u1 Z89 1)⟩,⟨(R u88 Z1115 88),(R Z4783 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u42 Z2144 42),Z5704,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6901 u6 6) u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3884,Z7840,(R u88 Z385 88)⟩,⟨Z1375,(R Z5116 u96 96),Z1375,Z1375⟩,⟨Z2345,Z5978,Z2345,Z2345⟩,⟨Z3093,(R (R Z7003 u6 6) u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4262,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5241 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6230,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7171,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z876,(R Z4548 u96 96),Z876,Z876⟩,⟨Z1913,(R Z5372 u96 96),Z1913,Z1913⟩,⟨Z2681,Z6755,Z2681,Z2681⟩,⟨Z3489,Z7341,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z7720 u94 94),Z139⟩,⟨Z1181,Z4847,Z1181,Z1181⟩,⟨(R u42 Z2162 42),(R Z5738 u96 96),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2912,(R (R (R Z6921 u6 6) u70 70) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5143 u96 96),Z1412,Z1412⟩,⟨(R u38 Z2362 38),(R (R Z6035 u6 6) u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3122 u108 108),(R (R Z7026 u6 6) u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4328 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1782,(R (R Z5266 u84 84) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2548 49),Z6486,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R Z7216 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z960,Z4638,Z960,Z960⟩,⟨Z1989,Z5417,Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6813 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,Z7368,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7578 u94 94),(R u65 Z20 65)⟩,⟨(R Z996 u24 24),Z4712,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5604 u96 96),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2790,Z6848,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z3823,Z7756,(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R Z5057 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2247,Z5776,Z2247,Z2247⟩,⟨(R u90 Z2995 90),(R (R (R Z6971 u6 6) u70 70) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),Z5187,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6080 u6 6) u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R Z7063 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),(R Z4472 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1820,(R Z5305 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2610 49),Z6694,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z7256,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7651,(R u1 Z39 1)⟩,⟨Z1072,Z4765,Z1072,Z1072⟩,⟨(R Z2130 u106 106),(R Z5661 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2837 127),(R (R Z6884 u6 6) u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R Z7787 u108 108),(R u79 Z341 79)⟩,⟨(R u90 Z1338 90),Z5080,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2327,Z5862,Z2327,Z2327⟩,⟨(R u127 Z3057 127),(R (R (R Z6989 u6 6) u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4216 u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5206 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2500 104),Z6130,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R Z3225 u94 94),(R Z7158 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4532 u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z1851 104),(R Z5352 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2660,(R (R Z6728 u6 6) u70 70),Z2660,Z2660⟩,⟨Z3418,Z7291,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R Z7693 u94 94),(R u1 Z100 1)⟩,⟨Z1142,Z4789,Z1142,Z1142⟩,⟨(R u42 Z2148 42),(R Z5709 u96 96),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2886,(R (R Z6907 u6 6) u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3986,(R Z7844 u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,Z5123,Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z5994,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3097,(R (R Z7007 u6 6) u70 70),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4274,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5247 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6338,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),Z7176,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z887,Z4560,Z887,Z887⟩,⟨(R Z1920 u102 102),Z5378,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2694,Z6762,Z2694,Z2694⟩,⟨Z3496,(R Z7347 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R (R Z7725 u94 94) u108 108),Z160⟩,⟨(R u88 Z1224 88),(R Z4853 u96 96),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2210,(R Z5742 u96 96),Z2210,Z2210⟩,⟨(R u49 Z2932 49),(R (R Z6926 u6 6) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4122 u84 84),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u90 Z1424 90),(R Z5147 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u42 (R u38 Z2366 38) 42),(R (R Z6050 u6 6) u70 70),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u63 Z3128 63),(R (R (R Z7030 u6 6) u70 70) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4352,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,(R Z5272 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),Z7235,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4646,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2006 104),(R Z5460 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2739 113),(R Z6824 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z7386,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7624 u108 108),(R u65 Z24 65)⟩,⟨Z1048,Z4720,Z1048,Z1048⟩,⟨(R u104 Z2081 104),Z5614,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2801,(R Z6858 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R Z244 u70 70),Z3829,(R Z7760 u108 108),(R Z244 u70 70)⟩,⟨(R u90 Z1317 90),(R Z5063 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2254 42),Z5781,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u90 Z3006 90),(R (R Z6976 u6 6) u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z593 76),Z4186,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6086 u6 6) u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R (R Z7123 u94 94) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),Z4494,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1827,(R Z5310 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2624 113),(R (R Z6714 u6 6) u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3335,(R Z7267 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7675,(R u65 Z63 65)⟩,⟨Z1081,(R Z4771 u84 84),Z1081,Z1081⟩,⟨Z2135,Z5669,Z2135,Z2135⟩,⟨(R u127 Z2847 127),(R (R Z6891 u6 6) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3875,Z7795,Z349⟩,⟨Z1344,Z5085,Z1344,Z1344⟩,⟨Z2331,Z5871,Z2331,Z2331⟩,⟨Z3068,(R (R Z6993 u6 6) u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),(R Z4238 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1622,(R Z5214 u84 84),Z1622,Z1622⟩,⟨(R u49 Z2515 49),Z6174,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u94 94),Z7162,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1868 u108 108),Z5361,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2666,Z6738,Z2666,Z2666⟩,⟨Z3455,(R Z7302 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7699 u94 94),(R u65 Z116 65)⟩,⟨Z1155,Z4797,Z1155,Z1155⟩,⟨(R u42 Z2152 42),(R Z5715 u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z6912 u6 6) u70 70) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u96 96),(R Z7848 u108 108),(R u65 Z434 65)⟩,⟨Z1389,Z5128,Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6014,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3108,(R (R Z7012 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4294,Z694,Z694⟩,⟨Z1754,(R Z5256 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2540 113),Z6438,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z7184,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z908 90),Z4580,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1930 38),Z5393,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2698 u84 84),Z6769,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3510,Z7353,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3763,(R Z7732 u94 94),(R Z166 u12 12)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4857 u96 96),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2215,(R Z5746 u96 96),Z2215,Z2215⟩,⟨(R u113 Z2947 113),(R (R Z6931 u6 6) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4142,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1452,Z5153,Z1452,Z1452⟩,⟨Z2378,(R (R (R Z6058 u6 6) u70 70) u94 94),Z2378,Z2378⟩,⟨(R u127 Z3151 127),(R (R Z7034 u6 6) u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4362,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,(R Z5276 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2572 113),(R Z6552 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),(R Z7242 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z972,Z4680,Z972,Z972⟩,⟨(R u104 Z2013 104),Z5469,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2750,(R Z6829 u94 94),Z2750,Z2750⟩,⟨Z3553,(R Z7391 u108 108),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7429 u108 108),(R u1 Z5 1)⟩,⟨Z980,Z4696,Z980,Z980⟩,⟨(R u104 Z2064 104),Z5487,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2768,Z6840,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z182 76),Z3774,Z7739,(R u76 Z182 76)⟩,⟨Z1248,Z4867,Z1248,Z1248⟩,⟨(R Z2237 u108 108),(R Z5751 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2958 113),(R (R (R Z6941 u6 6) u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4150,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1473,Z5170,Z1473,Z1473⟩,⟨(R Z2397 u106 106),(R (R Z6066 u6 6) u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4438,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,(R Z5298 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2577 113),Z6618,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3296 127),Z7248,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7640 u94 94),(R u65 Z29 65)⟩,⟨Z1058,Z4755,Z1058,Z1058⟩,⟨(R u42 Z2089 42),Z5648,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2806,(R Z6874 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3858,Z7766,(R u15 Z309 15)⟩,⟨(R u90 Z1328 90),(R Z5071 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2303,Z5786,Z2303,Z2303⟩,⟨(R u63 Z3025 63),(R (R Z6981 u6 6) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4202 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1514,(R (R Z5197 u84 84) u96 96),Z1514,Z1514⟩,⟨(R Z2475 u40 40),(R (R Z6091 u6 6) u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3209,(R Z7132 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),Z4508,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1838,Z5323,Z1838,Z1838⟩,⟨(R u113 Z2636 113),(R (R (R Z6720 u6 6) u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z7283 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7681 u108 108),(R u65 Z71 65)⟩,⟨(R u88 Z1103 88),(R Z4780 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u42 Z2141 42),Z5700,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2859,(R (R Z6898 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3881,(R Z7835 u108 108),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1367,Z5098,Z1367,Z1367⟩,⟨Z2342,Z5958,Z2342,Z2342⟩,⟨Z3088,(R (R Z6999 u6 6) u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z648 79),(R Z4248 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5235 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),Z6202,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7167,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4545 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5369 u96 96),Z1897,Z1897⟩,⟨Z2671,Z6752,Z2671,Z2671⟩,⟨Z3465,Z7333,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7708 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),Z4836,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2157 42),(R Z5729 u96 96),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6917 u6 6) u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,(R Z5138 u96 96),Z1399,Z1399⟩,⟨(R u42 (R u38 Z2359 38) 42),(R (R Z6031 u6 6) u70 70),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨Z3119,(R (R Z7023 u6 6) u70 70),Z3119,Z3119⟩⟩,⟨⟨Z710,Z4318,Z710,Z710⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5263 u84 84) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2545 49),Z6458,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z7192,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z939,Z4632,Z939,Z939⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),Z5413,(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u49 Z2717 49),Z6777,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,Z7361,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7450,(R u1 Z12 1)⟩,⟨Z990,Z4706,Z990,Z990⟩,⟨(R u104 Z2074 104),Z5597,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2781,Z6845,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z211 1),Z3800,Z7745,(R u1 Z211 1)⟩,⟨(R u90 Z1264 90),Z4899,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2243 42),Z5766,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u42 Z2971 42),(R (R Z6945 u6 6) u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4168,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,Z5184,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6072 u6 6) u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,Z7052,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4458,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,(R Z5302 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6666,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z7253,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7647 u108 108),Z35⟩,⟨Z1065,Z4762,Z1065,Z1065⟩,⟨Z2121,(R Z5657 u96 96),Z2121,Z2121⟩,⟨(R u63 Z2815 63),Z6878,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3862,(R Z7782 u108 108),(R u79 Z334 79)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5076,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R u127 Z3050 127),(R (R (R Z6986 u6 6) u70 70) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4211 u84 84) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5203 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),(R (R Z6098 u6 6) u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3217,Z7136,Z3217,Z3217⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4522 u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z1845 104),Z5348,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2654,(R (R Z6725 u6 6) u70 70),Z2654,Z2654⟩,⟨Z3397,Z7287,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R Z7689 u94 94),(R u1 Z90 1)⟩,⟨(R (R Z1127 u70 70) u94 94),Z4784,(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨(R u42 Z2145 42),Z5705,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6902 u6 6) u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3885,Z7841,(R u104 Z386 104)⟩,⟨Z1376,Z5117,Z1376,Z1376⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨Z3094,(R (R (R Z7004 u6 6) u70 70) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4266,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6298,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z7172,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z877,(R Z4549 u96 96),Z877,Z877⟩,⟨Z1917,Z5374,Z1917,Z1917⟩,⟨Z2684,(R Z6759 u108 108),Z2684,Z2684⟩,⟨Z3491,Z7342,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7722 u94 94),Z141⟩,⟨(R u88 Z1211 88),Z4848,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2189,(R Z5739 u96 96),Z2189,Z2189⟩,⟨(R u49 Z2921 49),(R (R Z6922 u6 6) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5144 u96 96),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u38 Z2363 38),(R (R Z6038 u6 6) u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3123 u108 108),(R (R (R Z7027 u6 6) u70 70) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4330,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1786,(R (R Z5267 u84 84) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2549 49),Z6490,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z7227 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z961,Z4640,Z961,Z961⟩,⟨(R Z2001 u40 40),Z5453,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6818 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R Z7372 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7582 u94 94),(R u65 Z21 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5605 u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2794,(R Z6851 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7757,(R u65 Z237 65)⟩,⟨Z1277,(R Z5060 u84 84),Z1277,Z1277⟩,⟨Z2248,Z5777,Z2248,Z2248⟩,⟨(R u90 Z2998 90),(R (R Z6972 u6 6) u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),Z5188,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6082 u6 6) u70 70) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),Z4476,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z5307 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z6702,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,Z7259,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7655 u108 108),(R u1 Z43 1)⟩,⟨Z1074,Z4766,Z1074,Z1074⟩,⟨(R Z2131 u106 106),(R Z5662 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2840 127),(R (R Z6885 u6 6) u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R Z7788 u108 108),(R u79 Z343 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5082,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨(R u127 Z3061 127),(R (R (R Z6990 u6 6) u70 70) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4230 u84 84),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5207 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),Z6132,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3226 u94 94),Z7159,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4534 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1856 104),Z5353,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2662,(R (R Z6729 u6 6) u70 70),Z2662,Z2662⟩,⟨Z3420,Z7292,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z7694 u94 94),(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),Z4791,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2149 42),(R Z5711 u96 96),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u88 Z2889 88),(R (R Z6908 u6 6) u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,(R Z7845 u108 108),(R u1 Z414 1)⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨Z2351,Z5998,Z2351,Z2351⟩,⟨Z3099,(R (R Z7008 u6 6) u70 70),Z3099,Z3099⟩⟩,⟨⟨Z690,Z4276,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6402,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R Z7177 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4568,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1922 u102 102),Z5379,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u84 84),Z6763,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,(R (R Z7348 u94 94) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3760,(R (R Z7726 u94 94) u108 108),(R Z163 u12 12)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4854 u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2211,(R Z5743 u96 96),Z2211,Z2211⟩,⟨(R u113 Z2940 113),(R (R (R Z6927 u6 6) u70 70) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4126,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5149,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u42 Z2367 42),(R (R Z6051 u6 6) u70 70),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3136 63),(R (R Z7031 u6 6) u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,(R Z5273 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6538,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z7236,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2007 104),(R Z5461 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2743 113),Z6826,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7387,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7633 u94 94),(R u65 Z25 65)⟩,⟨Z1051,Z4726,Z1051,Z1051⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5615,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2802 u102 102),(R Z6869 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z300,Z3830,(R Z7761 u108 108),Z300⟩,⟨(R u90 Z1318 90),(R Z5065 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2256 42),Z5782,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u90 Z3009 90),(R (R (R Z6977 u6 6) u70 70) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z594 76),Z4188,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨Z2454,(R (R Z6087 u6 6) u70 70),Z2454,Z2454⟩,⟨Z3201,(R Z7125 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),Z4498,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R Z5311 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2632 113),(R (R Z6715 u6 6) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,Z7270,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z7677,(R u65 Z64 65)⟩,⟨Z1083,(R Z4772 u84 84),Z1083,Z1083⟩,⟨(R u42 Z2137 42),Z5670,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z2849 127),(R (R Z6893 u6 6) u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3877,(R Z7803 u108 108),Z353⟩,⟨Z1362,Z5086,Z1362,Z1362⟩,⟨Z2338,Z5872,Z2338,Z2338⟩,⟨Z3071,(R (R Z6995 u6 6) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R Z4240 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z5216 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z7163 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4539 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5362,Z1871,Z1871⟩,⟨Z2667,Z6742,Z2667,Z2667⟩,⟨Z3456,Z7304,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R (R Z7700 u94 94) u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),Z4798,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2153 42),(R Z5716 u96 96),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u104 Z2897 104),(R (R Z6913 u6 6) u70 70),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4007 u96 96),Z7850,(R u65 Z437 65)⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨(R u42 Z2355 42),Z6018,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3110,(R (R Z7013 u6 6) u70 70),Z3110,Z3110⟩⟩,⟨⟨(R Z695 u6 6),Z4298,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5257 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2541,Z6442,Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z7185,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z913 u84 84),Z4584,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1932 38),Z5404,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2699 u84 84),Z6771,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3512,Z7356,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3764,Z7733,(R Z167 u12 12)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4858 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2229,(R Z5747 u96 96),Z2229,Z2229⟩,⟨(R u113 Z2952 113),(R (R Z6934 u6 6) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4144,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1456,Z5154,Z1456,Z1456⟩,⟨Z2384,(R (R (R Z6059 u6 6) u70 70) u94 94),Z2384,Z2384⟩,⟨(R u127 Z3152 127),(R (R Z7035 u6 6) u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R Z5288 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2573 113),Z6558,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R (R Z7243 u94 94) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z973,Z4684,Z973,Z973⟩,⟨Z2029,Z5470,Z2029,Z2029⟩,⟨Z2753,(R Z6833 u94 94),Z2753,Z2753⟩,⟨Z3557,Z7392,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7431,(R u1 Z6 1)⟩,⟨Z984,Z4698,Z984,Z984⟩,⟨(R u104 Z2065 104),Z5497,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u38 Z2769 38),Z6842,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u76 Z185 76),Z3793,Z7740,(R u76 Z185 76)⟩,⟨(R Z1259 u26 26),Z4878,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2238 u108 108),(R Z5752 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2961,(R (R Z6942 u6 6) u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z4152,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z5179,Z1490,Z1490⟩,⟨(R Z2398 u102 102),(R (R Z6067 u6 6) u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3164 127),(R Z7048 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4448,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5299 u84 84),Z1812,Z1812⟩,⟨Z2593,Z6622,Z2593,Z2593⟩,⟨(R u127 Z3298 127),Z7249,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7642 u94 94),(R u65 Z30 65)⟩,⟨Z1059,Z4756,Z1059,Z1059⟩,⟨(R u42 Z2090 42),Z5652,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z2808 63),(R Z6875 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,Z7767,(R u15 Z320 15)⟩,⟨(R u90 Z1329 90),(R Z5072 u84 84),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2304,Z5787,Z2304,Z2304⟩,⟨(R u63 Z3037 63),(R (R (R Z6982 u6 6) u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4206 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1515,(R Z5198 u84 84),Z1515,Z1515⟩,⟨(R Z2476 u40 40),(R (R Z6094 u6 6) u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z766 15),Z4510,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1840 u40 40),Z5340,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2645,(R (R Z6721 u6 6) u70 70),Z2645,Z2645⟩,⟨Z3393,(R Z7284 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3682,Z7685,(R Z87 u70 70)⟩,⟨(R u88 Z1106 88),(R Z4781 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u42 Z2142 42),Z5702,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z2880 u40 40),(R (R Z6899 u6 6) u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3882,(R Z7836 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2343,Z5962,Z2343,Z2343⟩,⟨Z3091,(R (R Z7000 u6 6) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R Z4250 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5236 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6222,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z7169,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5370 u96 96),Z1911,Z1911⟩,⟨Z2673,(R Z6753 u94 94),Z2673,Z2673⟩,⟨Z3467,(R Z7338 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R (R Z7718 u94 94) u108 108),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),(R Z4838 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2158 42),(R Z5730 u96 96),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6919 u6 6) u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨(R u42 Z2360 42),(R (R Z6032 u6 6) u70 70),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3120 u108 108),(R (R Z7024 u6 6) u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4322,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1765,(R (R Z5264 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6462,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z7198,Z3264,Z3264⟩⟩,⟨⟨Z940,Z4634,Z940,Z940⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),Z5414,(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u49 Z2719 49),Z6778,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R Z7365 u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7451,(R u1 Z18 1)⟩,⟨(R Z993 u24 24),Z4708,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u104 Z2075 104),(R Z5598 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2783,Z6846,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7754 u108 108),(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),Z4901,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2244 42),Z5767,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u42 Z2977 42),(R (R Z6961 u6 6) u70 70),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4170,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1494 u94 94),Z5185,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6078 u6 6) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z7058,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4466,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z5303 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,Z7254,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,Z7648,(R u1 Z37 1)⟩,⟨Z1070,Z4763,Z1070,Z1070⟩,⟨Z2122,(R Z5659 u96 96),Z2122,Z2122⟩,⟨(R u63 Z2826 63),Z6881,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,Z7784,(R u79 Z335 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5077 u96 96),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨(R u127 Z3051 127),(R (R (R (R Z6987 u6 6) u70 70) u94 94) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4212 u84 84) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5204 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2494 104),(R (R Z6099 u6 6) u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3220,(R Z7140 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),(R Z4524 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1848,Z5350,Z1848,Z1848⟩,⟨Z2655,(R (R (R Z6726 u6 6) u70 70) u108 108),Z2655,Z2655⟩,⟨Z3399,Z7288,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7691 u94 94),(R u1 Z91 1)⟩,⟨Z1129,Z4786,Z1129,Z1129⟩,⟨(R u42 Z2146 42),Z5706,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6905 u6 6) u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3978,Z7842,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1377,Z5121,Z1377,Z1377⟩,⟨Z2348,(R Z5986 u94 94),Z2348,Z2348⟩,⟨Z3095,(R (R Z7005 u6 6) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),(R Z4270 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6302,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z7173,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4550 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1918 u102 102),Z5376,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2687,Z6760,Z2687,Z2687⟩,⟨Z3493,(R Z7343 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3756,(R (R Z7723 u94 94) u108 108),Z147⟩,⟨(R u88 Z1212 88),(R Z4849 u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2191,(R Z5740 u96 96),Z2191,Z2191⟩,⟨(R u49 Z2927 49),(R (R Z6923 u6 6) u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5145 u96 96),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2364,(R (R Z6042 u6 6) u70 70),Z2364,Z2364⟩,⟨Z3124,(R (R (R Z7028 u6 6) u70 70) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4340,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1787,(R Z5269 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R Z6494 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z7228,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z962,Z4642,Z962,Z962⟩,⟨(R Z2002 u40 40),(R Z5454 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2733 113),Z6819,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R Z7383 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7591,(R u65 Z22 65)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5606 u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2797,Z6852,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z238 65),Z3827,Z7758,(R u65 Z238 65)⟩,⟨Z1287,(R Z5061 u84 84),Z1287,Z1287⟩,⟨Z2250,Z5779,Z2250,Z2250⟩,⟨Z3002,(R (R Z6973 u6 6) u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6083 u6 6) u70 70) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R Z7118 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),Z4482,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,(R Z5308 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2622 113),Z6706,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,(R Z7260 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7673 u108 108),(R u1 Z44 1)⟩,⟨Z1075,Z4767,Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z5666,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2841 127),(R (R Z6889 u6 6) u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R Z7789 u108 108),(R u79 Z344 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5083,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2329,Z5868,Z2329,Z2329⟩,⟨(R u127 Z3062 127),(R (R (R Z6991 u6 6) u70 70) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4232 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5211 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),Z7160,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4536 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1857 104),Z5359,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2664,(R (R Z6730 u6 6) u70 70),Z2664,Z2664⟩,⟨Z3451,(R Z7296 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7695 u94 94),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z4794,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2150 42),(R Z5713 u96 96),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u104 Z2891 104),(R (R Z6909 u6 6) u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R Z7846 u108 108),(R u1 Z415 1)⟩,⟨Z1387,Z5126,Z1387,Z1387⟩,⟨Z2352,Z6006,Z2352,Z2352⟩,⟨Z3101,(R (R Z7010 u6 6) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z692 u6 6),Z4282,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1712,(R Z5254 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z7178,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z889 u26 26),Z4572,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1923,Z5380,Z1923,Z1923⟩,⟨(R Z2696 u84 84),Z6767,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3505,(R Z7349 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3761,(R Z7727 u94 94),Z164⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4855 u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2212,(R Z5744 u96 96),Z2212,Z2212⟩,⟨(R u113 Z2943 113),(R (R Z6929 u6 6) u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4130,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5151,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2368 38),(R (R Z6054 u6 6) u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3138 63),(R (R Z7032 u6 6) u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4356,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,(R Z5274 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2570 113),Z6546,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),Z7237,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4676,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2009 104),(R Z5462 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),Z6827,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7388 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7634 u94 94),(R u65 Z26 65)⟩,⟨Z1052,Z4732,Z1052,Z1052⟩,⟨Z2083,Z5616,Z2083,Z2083⟩,⟨(R Z2803 u102 102),Z6871,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R Z7762 u108 108),(R u15 Z302 15)⟩,⟨(R u90 Z1322 90),(R Z5067 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2259,Z5783,Z2259,Z2259⟩,⟨(R Z3012 u106 106),(R (R Z6978 u6 6) u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4190 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1508,(R Z5193 u84 84),Z1508,Z1508⟩,⟨Z2466,(R (R Z6088 u6 6) u70 70),Z2466,Z2466⟩,⟨Z3202,(R Z7127 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z758,Z4500,Z758,Z758⟩,⟨Z1832,(R Z5312 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2633 113),(R (R Z6716 u6 6) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z7278 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7678 u108 108),(R u65 Z65 65)⟩,⟨Z1085,(R (R Z4773 u84 84) u96 96),Z1085,Z1085⟩,⟨(R u42 Z2138 42),Z5671,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z2850 127),(R (R Z6895 u6 6) u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3878,Z7806,(R (R Z374 u6 6) u24 24)⟩,⟨Z1363,Z5087,Z1363,Z1363⟩,⟨Z2339,(R (R Z5954 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3085,(R (R (R Z6996 u6 6) u70 70) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),(R Z4242 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),(R Z5218 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2525 113),Z6186,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z7164 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4540 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5363 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2668,(R Z6743 u108 108),Z2668,Z2668⟩,⟨Z3458,Z7322,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7701 u94 94),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R Z4802 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2154 42),(R Z5726 u96 96),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u88 Z2898 88),(R (R Z6914 u6 6) u70 70),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4008 u96 96),Z7852,(R u65 Z440 65)⟩,⟨Z1392,Z5135,Z1392,Z1392⟩,⟨(R u38 Z2356 38),Z6022,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3112,(R (R Z7014 u6 6) u70 70),Z3112,Z3112⟩⟩,⟨⟨(R Z696 u6 6),Z4302,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5258 u84 84) u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2542 49),Z6446,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z7186,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z917,Z4588,Z917,Z917⟩,⟨(R u38 Z1941 38),Z5406,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2700,(R Z6774 u108 108),Z2700,Z2700⟩,⟨Z3514,(R Z7357 u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R Z7736 u108 108),(R u76 Z172 76)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z4864,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z5748 u96 96),Z2230,Z2230⟩,⟨(R u113 Z2953 113),(R (R (R Z6935 u6 6) u70 70) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4145 u96 96),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1465,Z5155,Z1465,Z1465⟩,⟨Z2390,(R (R Z6062 u6 6) u70 70),Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R (R Z7036 u6 6) u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4422,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1801,(R Z5289 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2574 113),Z6566,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3292 127),(R Z7244 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z974,Z4688,Z974,Z974⟩,⟨(R u104 Z2061 104),Z5471,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u38 Z2756 38),(R (R Z6834 u94 94) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3559,Z7395,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37936 ok37936)
