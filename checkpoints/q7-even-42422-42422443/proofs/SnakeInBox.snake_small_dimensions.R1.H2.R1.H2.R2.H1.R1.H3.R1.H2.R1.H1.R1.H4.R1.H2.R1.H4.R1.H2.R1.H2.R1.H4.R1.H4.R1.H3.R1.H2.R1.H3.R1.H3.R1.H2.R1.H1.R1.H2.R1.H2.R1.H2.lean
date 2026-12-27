import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 1062942977795899428) (lf 57349)) (node (lf 1368227) (lf 1080976071694614604) (lf 1368227) (lf 1368227)) (node (lf 130306960629963) (lf 900819986669961270) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175177933) (lf 12818645048) (lf 16175177933) (lf 16175177933))) (node (node (lf 1188989885118226436) (lf 3408241) (lf 801734195918815274) (lf 1188989885118226436)) (node (lf 32439284424723) (lf 819734302656217104) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 8855355999663247949896) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 102265520603164) (lf 1098993765584617528) (lf 10035172900632860393480)) (node (lf 9224227823600260169882) (lf 1008906378532012060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 1004411577682149384) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 9002677717688710758412) (lf 974959) (lf 974959))) (node (node (lf 118757994430600) (lf 900819985864507427) (lf 15838576744) (lf 118757994430600)) (node (lf 8486466154191170060422) (lf 900815588623450158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1826852) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1098955282677825548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3539279) (lf 129749620293668) (lf 1335431)) (node (lf 1368201) (lf 123151745450051) (lf 1368201) (lf 1368201)) (node (lf 12322848423038629232654) (lf 8855301948771138011194) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040714415) (lf 1062972120760156228) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3539321) (lf 111062083518506) (lf 10403029131)) (node (lf 29140480991253) (lf 7600959357463881646096) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 9150666034429723279432) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 74770549080072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 131952334995484) (lf 115461874925636) (lf 10134659219)) (node (lf 1441222253865320504) (lf 918844280247222300) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 53332555702301) (lf 105012755988492) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 7231889365801174908940) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 918836589504331834) (lf 51129237020685) (lf 51129237020685)) (node (lf 119310502125705) (lf 819754093865517108) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1004413778718703654) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7305712375291212873748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 14093533220) (lf 2483200005)) (node (lf 7315169293) (lf 1117024659922944112) (lf 7315169293) (lf 7315169293)) (node (lf 63228026200147) (lf 7600959383852160712768) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332435) (lf 13556768842) (lf 8255332435) (lf 8255332435))) (node (node (lf 5167620109) (lf 878297594512916496) (lf 1098976173398360114) (lf 5167620109)) (node (lf 31339772698647) (lf 1116971880478834704) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 8855419053356566134862) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477912) (lf 972852292208754696) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46732801187861) (lf 927837191689322542) (lf 1098986069003403332) (lf 46732801187861)) (node (lf 46734143692805) (lf 117653516222492) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 1098955282677432332) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 900827140743299136) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 8265006135112823734324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720617126) (lf 14966669354) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195187) (lf 108861583835156) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 6567806593440074252326) (lf 11208302727)) (node (lf 131403384971431) (lf 783705505637187600) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 981890277923520576) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316500) (lf 1826920) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 972885277557686328) (lf 3154239495)) (node (lf 66524279136309) (lf 1080959575597105180) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 9150593986731289870426) (lf 16711950553) (lf 16711950553)) (node (lf 2056413) (lf 9127657480) (lf 2056413) (lf 2056413))) (node (node (lf 14429642899) (lf 878301994975412276) (lf 129755928952906) (lf 14429642899)) (node (lf 47834058006599) (lf 810743596075876398) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8707773006888699510796) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 927851487487967304) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 981883680853753908) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 105015306682418) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 8117540251321749930004) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 11945787428) (lf 548869)) (node (lf 10773348927598900822020) (lf 963883583041880142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 981884780365381686) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211051) (lf 134155384815672) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490004103) (lf 3506545) (lf 882798990016839722) (lf 13490004103)) (node (lf 133602945179827) (lf 7379535378184181071888) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632900) (lf 8855365006862502707272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 109964249595932) (lf 120953259130936) (lf 1224996691971768328)) (node (lf 1581237) (lf 918836583665713180) (lf 1581237) (lf 1581237)) (node (lf 9224371956933029675162) (lf 9127583752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 918841538581725238) (lf 9002984000946279481426) (lf 6107144219)) (node (lf 57729259987013) (lf 9150485876150976970798) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 122610042732580) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 882786895388770324) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3277139) (lf 972885277557686308) (lf 1597579)) (node (lf 7181033515) (lf 136352529055828) (lf 7181033515) (lf 7181033515)) (node (lf 113813078204559) (lf 9150485882748046737466) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171752) (lf 13289119814) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624270987) (lf 3359103) (lf 11409358890) (lf 13624270987)) (node (lf 64325255864357) (lf 8265042144118633463824) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1008918473160163404) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 990866690986508296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 129755526299716) (lf 12013723795)) (node (lf 2105537) (lf 1008916274136809500) (lf 2105537) (lf 2105537)) (node (lf 12839352759550854397980) (lf 765688908842614796) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034785) (lf 765688909446594572) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875817996) (lf 107214866645050) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 110514207752328) (lf 7600896326860307644468) (lf 110514207752328) (lf 110514207752328)) (node (lf 134156258156740) (lf 1004421475300212774) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309863) (lf 8707664924895688933396) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 15838576676) (lf 10000343173)) (node (lf 164933992218636) (lf 819734300642738192) (lf 164933992218636) (lf 164933992218636)) (node (lf 102158438002440724053245970) (lf 8265042170506912530496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 1062972121162809418) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174300680324) (lf 878301992559493136) (lf 9002902918560800620594) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 8855446040869469945872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 1008923970718318676) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056435) (lf 107761266884616) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840616371454885892) (lf 107214061338670) (lf 118760544075846) (lf 83418980840616371454885892)) (node (lf 97926681115941660810297348) (lf 136347495596060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695256) (lf 105013292859412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3187075) (lf 7748515293456293724172) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 129207314784459) (lf 7600959377255090946100) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282160193960349040712) (lf 105015306289202) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 9002902902068126203924) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 97867675353126) (lf 11208417415)) (node (lf 1581231) (lf 6862999522521609830416) (lf 1581231) (lf 1581231)) (node (lf 51132995625029) (lf 8265105220901695832128) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724904574675183108148) (lf 15839518828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 1098986069003108408) (lf 11745239183)) (node (lf 1405189058732695606) (lf 900818886352863260) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248919773) (lf 972852293282758664) (lf 17248919773) (lf 17248919773))) (node (node (lf 10134659209) (lf 918841538447507508) (lf 118761349382226) (lf 10134659209)) (node (lf 98531217821732469624815622) (lf 9150395804158429397038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 122607492284452) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 9396092940) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 1008916280780783688) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 8043744285419708792884) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1099000916571226162) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 9003001981259928535060) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 1062947375842476068) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1080977171206242382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 8265105215404137693238) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187977) (lf 3277173) (lf 1098971775351849002) (lf 1187977)) (node (lf 8929061901273753084066) (lf 7379562399781945344016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426915254343) (lf 1008916274136907848) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 8707493781512778776584) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 113262784528412) (lf 1099008059235991608) (lf 720655664502898824)) (node (lf 516151) (lf 918839882200645660) (lf 516151) (lf 516151)) (node (lf 53332555817045) (lf 972882532000006152) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 972854491231846412) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 1098997064119681112) (lf 12550627467)) (node (lf 57729259986953) (lf 963865983540953134) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 129755190755364) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 81370840072212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1098986069003108388) (lf 1089541)) (node (lf 837765199679471754) (lf 1117010368419266646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 1008908577555513402) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194349) (lf 1004418178912763974) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 8707836073776157229098) (lf 7453250302387237781643)) (node (lf 12148170901) (lf 8265060158517142978576) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571222) (lf 9150566957436944203852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 765686707202113544) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 837765199141748782) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 614467) (lf 112155823800348) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 122604942196748) (lf 15101305037) (lf 15101305037)) (node (lf 8657838145) (lf 97865930522636) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 1008908582051905594) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 8855274923874838855732) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 860285396771553322) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 1098959680723943444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 990910671452045348) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 918813493921284112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 7896125303430559924288) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 14966997074) (lf 16577880243) (lf 16577880243))) (node (node (lf 112159649513604) (lf 878307490117713936) (lf 11946229810) (lf 112159649513604)) (node (lf 135801968418983) (lf 819750793317302300) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 1080983764853276756) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315739) (lf 7969885227341442498568) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 981891932828155950) (lf 134153707094086) (lf 1237015)) (node (lf 125907571875973) (lf 1008926169741606940) (lf 125907571875973) (lf 125907571875973)) (node (lf 12987084341976450662432) (lf 1004410478975811604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 8855337974269622157364) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 891817741525762098) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 118757188632596) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 3260777) (lf 108862791794726) (lf 1122313)) (node (lf 16174669969) (lf 7600869285471334072336) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 1062964973599031378) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 13556596792) (lf 11745222791)) (node (lf 11585104751532957909018) (lf 981883680853491740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 860280996443275272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007277) (lf 666609713080860684) (lf 2007277) (lf 2007277))) (node (node (lf 14563942549) (lf 981883685752750132) (lf 134154512400466) (lf 14563942549)) (node (lf 113812943986823) (lf 8264979110216524578862) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 122608700391460) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8707809035685718540300) (lf 3440913) (lf 3440913))) (node (node (lf 1843361) (lf 1117002671837872200) (lf 1843361) (lf 1843361)) (node (lf 59928551661581) (lf 9150593965840568942644) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 122608834625592) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 801734195516096548) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 458788) (lf 1335429)) (node (lf 12282290311) (lf 119857706909780) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472097415308) (lf 9150666024534118629430) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 1004418178778546244) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 3375481) (lf 8707746001783609655338) (lf 1138699)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9150548940839411433544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150697582724241866934) (lf 7231790284410349322248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 119857706909724) (lf 8117459212916736180292) (lf 3422724115)) (node (lf 1564855) (lf 981890277923356700) (lf 1564855) (lf 1564855)) (node (lf 51133398294557) (lf 1062972116733624328) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 91268860657676) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 864793393975787578) (lf 51129237069845) (lf 51129237069845)) (node (lf 57730333745161) (lf 1116988373153251374) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 765703202493775910) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 93468420816916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 108858631045156) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1117012567442522202) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 108864469794886) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946296333) (lf 107215269134371) (lf 882803388063350834) (lf 1946296333)) (node (lf 134152566751380) (lf 963849490866536464) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 1008919572671791182) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 801715504221143048) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190509587) (lf 900815593925050414) (lf 9002983993249698086980) (lf 46731190509587)) (node (lf 1663171) (lf 1080976068271767580) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 909832137485139980) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 9395699724) (lf 2105537) (lf 2105537))) (node (node (lf 188431) (lf 1116994973108994106) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 7600923348458071916596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 882798991828877354) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 7969876226739257507860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1098999263142838308) (lf 1543577607)) (node (lf 16040452267) (lf 6641611572038928285712) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 927847081992372288) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 14967079004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1098976173398753330) (lf 1140973575)) (node (lf 1107989974220161174) (lf 918829986595848220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384969) (lf 1117024657037197396) (lf 14564384969) (lf 14564384969)) (node (lf 16846332125) (lf 8117477194329896861704) (lf 16846332125) (lf 16846332125))) (node (node (lf 1237127) (lf 1080971124630487086) (lf 115462277578826) (lf 1237127)) (node (lf 8412634141899923931268) (lf 1117024657037197340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 9932890132) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326211) (lf 891789699013197836) (lf 3326211) (lf 3326211))) (node (node (lf 1564815) (lf 1080971125838446656) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 8265069185507607035956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 134150351650836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 11140923430) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 8855247882485865283600) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076821) (lf 918844280784126024) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 1062972122370768988) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 98966985670684) (lf 852024) (lf 1187857)) (node (lf 16845856947) (lf 864791188308672540) (lf 16845856947) (lf 16845856947)) (node (lf 121510733439131) (lf 122604673761288) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7748299120674179547148) (lf 1056891) (lf 1056891))) (node (node (lf 972865490509791368) (lf 1080962877555081268) (lf 134154915053656) (lf 972865490509791368)) (node (lf 118211393151111) (lf 864786791604420654) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 122609103093796) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 9002983962463372509196) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 112163272949836) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 864791189650931766) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429734148749317144652) (lf 122609640030264) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342661) (lf 11408850980) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1098971775351734308) (lf 90117)) (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 8265042165009354391606) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 129755190755384) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731907719) (lf 3441009) (lf 97867943788586) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 8264961079325340647440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 9150503904843137646664) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 630578717038575624) (lf 7986798679) (lf 7986798679))) (node (node (lf 1224988445433233416) (lf 107214866432028) (lf 118754235842616) (lf 1224988445433233416)) (node (lf 12953542837) (lf 1080963973643681820) (lf 12953542837) (lf 12953542837)) (node (lf 138003407855771) (lf 909832137216704520) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 765688905285795852) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 900819991971561526) (lf 16375513192) (lf 1269787)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 115461539381284) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 9003074034455920082956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3162451) (lf 134148203675684) (lf 1597575)) (node (lf 1360008) (lf 123158389325908) (lf 1360008) (lf 1360008)) (node (lf 12322920488879339945998) (lf 7527172404258653405242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 1098986074036666436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3187075) (lf 115460130095146) (lf 11476770955)) (node (lf 64324987412517) (lf 900799095949033488) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 927853679062138956) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621122665) (lf 882780298319003656) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 131954482479132) (lf 118760409858116) (lf 10403094675)) (node (lf 11806492703664705568800) (lf 927851479636181020) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51132995575837) (lf 122604942032908) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445859000902036996286) (lf 7305676342096147333132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10477894764999764770828) (lf 918841538850160698) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119310502109321) (lf 8264961099116549947444) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 12819152934) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 97866467393556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 14496235556) (lf 4630683653)) (node (lf 164929563033612) (lf 1117024662070427760) (lf 164929563033612) (lf 164929563033612)) (node (lf 63228026183699) (lf 900825484228100160) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 14966931530) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000833945388945089052676) (lf 810737552788455440) (lf 107764085456946) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 8265105194513416765456) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 8855446074954330406990) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754200461528) (lf 1062924286098341896) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10182836931262867980292) (lf 927848737299611694) (lf 9003074065242245660740) (lf 10182836931262867980292)) (node (lf 97926681115943860034904130) (lf 119852807913500) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827031) (lf 105012756545548) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 7305793435686459179020) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 918839888039215168) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 8855301945472603127860) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 105014769811498) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309875) (lf 7748524305053594992660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 765703199876530214) (lf 13355786375)) (node (lf 131403384971407) (lf 8264925050528321617936) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 1008911876090396736) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272316468) (lf 15838576703) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 990899676335603768) (lf 5301985295)) (node (lf 66524816023607) (lf 1116988373152940060) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 9150666047623862812768) (lf 16711885001) (lf 16711885001)) (node (lf 17248985325) (lf 129751499767816) (lf 17248985325) (lf 17248985325))) (node (node (lf 12282159239) (lf 837768497676632116) (lf 134153975529546) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 8043591159733843034158) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 122606686879780) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 115458116829196) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 109964249694280) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 1008905279020630068) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1062954527366152242) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 972858890352525332) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 972875381952888868) (lf 90119)) (node (lf 1368103) (lf 981897981551394894) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1008906378532257846) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 891820491177246788) (lf 7584211023) (lf 7584211023))) (node (node (lf 1122437) (lf 3539313) (lf 11408965674) (lf 1122437)) (node (lf 102816619585683) (lf 8264979093723850162192) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 9150512912042392404040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 7453115184498247565320) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 112161125400604) (lf 1098999263142838328) (lf 9731956877)) (node (lf 12886425780) (lf 102260219002908) (lf 12886425780) (lf 12886425780)) (node (lf 9224371956933029609626) (lf 14966390792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 891789696731217932) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 927848737836482614) (lf 9003002015344788996178) (lf 6107389979)) (node (lf 40136939708425) (lf 918829987132964910) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 120959097602084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 891794094777729044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3293523) (lf 990899676335603748) (lf 1335443)) (node (lf 7181131819) (lf 981902379597906006) (lf 7181131819) (lf 7181131819)) (node (lf 131405532717199) (lf 918836584202731578) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723052) (lf 13288333382) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476885643) (lf 3383707) (lf 129753781469226) (lf 11476885643)) (node (lf 64325255864341) (lf 8855337954478412857360) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1080976068271833164) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 1062924286098178056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 878300895061114926) (lf 134153572876356) (lf 14161207443)) (node (lf 1597507) (lf 1080973869248479260) (lf 1597507) (lf 1597507)) (node (lf 123709890977997) (lf 1004396184787566604) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 8707628891700623392780) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164980977407000588) (lf 963872585778118714) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 972888033719779464) (lf 837768492375031860) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 882786895388934164) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 16375513124) (lf 13221568645)) (node (lf 1433647) (lf 837748699420655632) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 8855337980866691924032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 837759150552727568) (lf 115460666966066) (lf 918813498284261508)) (node (lf 93696104730989123407757334) (lf 9150593946049359642640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769417) (lf 1080981565829988436) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 7969876220142187741192) (lf 2056427) (lf 2056427))) (node (node (lf 12147925139) (lf 963865988708352046) (lf 120959567364166) (lf 12147925139)) (node (lf 97926681115943859833552900) (lf 1008923970718318620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517664) (lf 122605478903828) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195139) (lf 7969876222341210996748) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 107215269298240) (lf 1269911) (lf 1269911)) (node (lf 120410282221707) (lf 900818887158333492) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196222757368004680) (lf 122607492333618) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506487) (lf 111060607123476) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 11140530214) (lf 13355901063)) (node (lf 1433745) (lf 7084360451406527102992) (lf 1433745) (lf 1433745)) (node (lf 64327672045651) (lf 8855401031261475225664) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087123332661300) (lf 16375513183) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 13288128568) (lf 13892722831)) (node (lf 1405189058732695604) (lf 918833285130780700) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 67626206978123) (lf 105012487553032) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105581) (lf 9002983960264349253640) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 927848737702264884) (lf 120960372670546) (lf 14563860629)) (node (lf 98531217821735768159698950) (lf 819750795330633774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942187) (lf 12818251812) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 1080973874818842696) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 8265105214304626065460) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 107764957872184) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1098959680724336660) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1098976173398310948) (lf 1106053)) (node (lf 12282355879) (lf 1080977173353726030) (lf 12282355879) (lf 12282355879)) (node (lf 1062962225558880396) (lf 9150548930943806783542) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 13154115652) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490069641) (lf 3309941) (lf 107763548586026) (lf 13490069641)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 1080973869248577608) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 666607514057605128) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 10939432988) (lf 108864805060676) (lf 1204243)) (node (lf 516143) (lf 927847081589604380) (lf 516143) (lf 516143)) (node (lf 53332555817037) (lf 105012488110088) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 76972793561100) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 9003074076237361938520) (lf 14698111115)) (node (lf 57730333745221) (lf 981880382318870574) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 129757338239012) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 1062930883167944724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3408215) (lf 909835981346619428) (lf 872488965)) (node (lf 1053944579064422562) (lf 1008926174237950042) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 1080966172667183162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952557) (lf 1004421477447696454) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 89619861889040) (lf 9003001993354556440618) (lf 1155085)) (node (lf 16443154611) (lf 9150503874056812068880) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061472918) (lf 9150593979034708475980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 93467615510536) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 878304193596047406) (lf 8117540277710028996676) (lf 7748434236364146507923)) (node (lf 680003) (lf 963882476215304220) (lf 680003) (lf 680003)) (node (lf 123160135155916) (lf 1004410478438940684) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105593) (lf 7969795157547918180364) (lf 2105593) (lf 2105593))) (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798631) (lf 801734198536060970) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 7305793440084505690132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 118754235842596) (lf 882786900221427845)) (node (lf 91277957943849737030778894) (lf 79170474573840) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092909203) (lf 8265060184905422045248) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 14496292952) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159850864772) (lf 900827137522073616) (lf 129754318340146) (lf 112159850864772)) (node (lf 135801968320663) (lf 837765192095219740) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 1117012562409111636) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 891787499989942280) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 1008901984982138926) (lf 8117513257211776352326) (lf 5838659603)) (node (lf 125907840311429) (lf 1117012562409111580) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474265) (lf 891817739512496148) (lf 141302345474265) (lf 141302345474265)) (node (lf 3285391) (lf 9002893890470824935436) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 1008911880586788928) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 9150503893848021368884) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3326265) (lf 120956211920916) (lf 3326265) (lf 3326265)))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 115459861659686) (lf 40133315338247)) (node (lf 1581201) (lf 810727103401459728) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 9150593972437638709312) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 1099000918718709842) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 1116999919636250640) (lf 14093533240) (lf 13892706439)) (node (lf 11585104751532957843482) (lf 1008905279020367900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 860285394489851912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007261) (lf 6272559594774731063308) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 981891933230809140) (lf 120960775323736) (lf 14563844233)) (node (lf 127008023060679) (lf 8855274920576303972398) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 108864469516324) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 9002956940865608237068) (lf 3457297) (lf 3457297))) (node (node (lf 15100813457) (lf 927853684363739212) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468941) (lf 9150666023434607001652) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194667) (lf 1564728) (lf 7584194667) (lf 7584194667)) (node (lf 3227973) (lf 93462246801444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 118753161838628) (lf 1597573)) (node (lf 15503646887) (lf 119859854393428) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1004421477313478724) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3424633) (lf 9002893906963499352106) (lf 5033271307)) (node (lf 31339638579237) (lf 8855301925681393827856) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 8265123239698251857992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 119859854393372) (lf 111063828348996) (lf 5570207763)) (node (lf 1564847) (lf 1008911876090232860) (lf 1564847) (lf 1564847)) (node (lf 51133398229021) (lf 1098983321566609416) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 7969741114352389636108) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069837) (lf 878307492936286266) (lf 51129237069837) (lf 51129237069837)) (node (lf 12101532535098123534404) (lf 9150593962542034059310) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693605) (lf 1004400584578973734) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 8707628896098669903892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1062958370958917668) (lf 1409392645)) (node (lf 2885984269) (lf 1080987066810892384) (lf 2885984269) (lf 2885984269)) (node (lf 50033618231379) (lf 9150593969139103825978) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 1062972120894373958) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 89619861569552) (lf 11945836594) (lf 42333143965709)) (node (lf 1499191) (lf 981863889644453904) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1080977167783460942) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477940) (lf 97865662087176) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46732801122323) (lf 900827139535339566) (lf 8707854102468317904964) (lf 46732801122323)) (node (lf 1728707) (lf 1117004865827602460) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 972854491232010252) (lf 17249018097) (lf 17249018097))) (node (node (lf 516111) (lf 1116999922454822970) (lf 516111) (lf 516111)) (node (lf 99739700883462732043010058) (lf 864790090139303988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 909832139498405930) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 8117450179329202356244) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 129749620686884) (lf 2617319431)) (node (lf 11745419407) (lf 6862972500923845558288) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 8043708263219759530048) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 852031) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 927848735286345744) (lf 891820483057057848) (lf 3154255887)) (node (lf 1107989974220062870) (lf 95663149137948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 8265123247394833252438) (lf 16711885015) (lf 16711885015)) (node (lf 2056437) (lf 115457848393736) (lf 2056437) (lf 2056437))) (node (node (lf 1499287) (lf 1116988376039227438) (lf 118760812511306) (lf 1499287)) (node (lf 1026930679425286276) (lf 7084360467899201519662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191840) (lf 14966489108) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 1826959) (lf 1826959)) (node (lf 8634058123378647646346) (lf 8855364995867386429492) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 1004418177570586674) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 7969939277134040809492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 129753513033766) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 9150395787665754980368) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 7896125307828606435400) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498612) (lf 129755190755432) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9346855575561) (lf 107214463729692) (lf 15838576696) (lf 9346855575561)) (node (lf 12550758555) (lf 900819985864507420) (lf 12550758555) (lf 12550758555)) (node (lf 138003542139083) (lf 882810539452432392) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 7969660049559096819724) (lf 1056879) (lf 1056879))) (node (node (lf 118757994446996) (lf 837769597188259894) (lf 14764802140) (lf 118757994446996)) (node (lf 8486466157489772093634) (lf 8265006131814288850990) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 516132) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 8707854071681992327180) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 121509793849541) (lf 8265006136212335362102) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177963) (lf 118760074313784) (lf 16175177963) (lf 16175177963)) (node (lf 3162439) (lf 945849385739436068) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 97860293378084) (lf 155653)) (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 9150485880549023481910) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 129757338239032) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1122439) (lf 3457393) (lf 8707664936990316838954) (lf 1122439)) (node (lf 102816619602099) (lf 8855256889685120040976) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045589) (lf 927851480038883400) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 105564055535644) (lf 1062968266563715128) (lf 1224996691971784716)) (node (lf 1581243) (lf 864793387331960860) (lf 1581243) (lf 1581243)) (node (lf 9224371956933029675210) (lf 1004413776705437704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 801717702841630732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 900819985864613942) (lf 134156257230956) (lf 1946378251)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 122609640030244) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 765693303332306964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3195219) (lf 891820483057057828) (lf 1204363)) (node (lf 1400875) (lf 131952334995540) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 8265042167208377647162) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 1099000917779185732) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3219847) (lf 118758665027626) (lf 13624254603)) (node (lf 64324987412501) (lf 7896107262643771342864) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 963882476215369804) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122617) (lf 9127100424) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013707411) (lf 136350381572124) (lf 120959433146436) (lf 12013707411)) (node (lf 1441222253865320480) (lf 109956800512028) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12839366271999406669900) (lf 1004393985764278284) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2105473) (lf 93467883945996) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 927843788759089210) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118760746303684) (lf 8855256909476329340980) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676933) (lf 14966636582) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 7969795161945964691476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 14764703780) (lf 4630814725)) (node (lf 164933992267812) (lf 783705503086903312) (lf 164933992267812) (lf 164933992267812)) (node (lf 102158438020456222141603906) (lf 7896107289032050409536) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 111063493050442) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787531) (lf 878300893047848976) (lf 7969876243231931924530) (lf 112709673787531)) (node (lf 65424633258023) (lf 9150548910053085855760) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 9150593980134220103758) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 1098953083654176776) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046450943836164) (lf 95663149137955) (lf 111063962566726) (lf 10182981046450943836164)) (node (lf 97926090784102505085681668) (lf 123151745450012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827023) (lf 1062972117002059788) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 7453367388276404027404) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 918841539252813888) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 9150449850652492824628) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 1062954526829281322) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 8707628905994274553894) (lf 11208351879)) (node (lf 131403384938639) (lf 9150368766067990708240) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 1080969471202066496) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087124272185396) (lf 15839256684) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 107759119401016) (lf 9731956875)) (node (lf 66524816023605) (lf 837768490630152220) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570696) (lf 860264503768612872) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248985309) (lf 134149546344456) (lf 17248985309) (lf 17248985309))) (node (node (lf 14429642887) (lf 864790095440904244) (lf 8707854105766852788298) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 8264952088618760306734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942181) (lf 105014769303588) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 118756651761676) (lf 3260681) (lf 3260681))) (node (node (lf 6509830173) (lf 963880284506996808) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 1080962874132299828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1062972119552196658) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 8707836061681529323540) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 990889780730806308) (lf 155655)) (node (lf 10847144912193109418018) (lf 1008919577168183374) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306960629901) (lf 1080963973643927606) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 1004411581708681284) (lf 7584210991) (lf 7584210991))) (node (node (lf 13490004101) (lf 3178869) (lf 93465468141610) (lf 13490004101)) (node (lf 133603213631667) (lf 8855274904083629555728) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 963880277192114248) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 76974940848136) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 112163272884252) (lf 129749620686904) (lf 9731940489)) (node (lf 532543) (lf 1008908577555300380) (lf 532543) (lf 532543)) (node (lf 9224371956382669815962) (lf 945860934235734024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 9395535884) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 107214598209590) (lf 9003002018643323879512) (lf 12550627475)) (node (lf 57730333745223) (lf 9150503890549486485550) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 122610311200804) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 9932406804) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3342675) (lf 107759119400996) (lf 1597587)) (node (lf 102816082649227) (lf 1008923977362178134) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 8265069188806141919290) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723048) (lf 14966898758) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624369291) (lf 3408255) (lf 134151828045866) (lf 13624369291)) (node (lf 64324987297813) (lf 9150485859658302554128) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1117004865827668044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 1098953083654012936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 819750800632234030) (lf 7969939303522319876164) (lf 12013756563)) (node (lf 565315) (lf 1117002666804314140) (lf 565315) (lf 565315)) (node (lf 15101305051) (lf 860285394758287372) (lf 15101305051) (lf 15101305051)) (node (lf 8657969249) (lf 9002776796880513089548) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875768844) (lf 981886984287633466) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118760746303624) (lf 8043618184630142189620) (lf 118760746303624) (lf 118760746303624)) (node (lf 7449944167) (lf 1062972118746890278) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 9932570644) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 972892974139195428) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 864770297587531792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 9150485886046581620800) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 14093533247) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 878304191582781456) (lf 118759201898546) (lf 918813498284261508)) (node (lf 93696104730988573316399126) (lf 9150666003643397701648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584173128) (lf 1117010363385823316) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056411) (lf 9002893888271801679880) (lf 2056411) (lf 2056411))) (node (node (lf 12147925125) (lf 963877534318641198) (lf 13288407110) (lf 12147925125)) (node (lf 125907840344261) (lf 1080981565829988380) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194929471084095537184) (lf 1004393986301149204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 8117450174931155845132) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 963877535526600768) (lf 1269903) (lf 1269903)) (node (lf 129206375243915) (lf 7896107282434980642868) (lf 129206375243915) (lf 129206375243915)) (node (lf 13282196226605860044872) (lf 882810542271004722) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178809) (lf 7969903248337021779988) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1098969576328593446) (lf 13356032135)) (node (lf 1974447) (lf 7379508356586416799760) (lf 1974447) (lf 1974447)) (node (lf 51132995624981) (lf 9150548936441364922432) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114419) (lf 16376389748) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 1080953530431176720) (lf 972886377069330488) (lf 11745222795)) (node (lf 1531963) (lf 927840484519739420) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 122604673597448) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105565) (lf 1062924286098735112) (lf 2105565) (lf 2105565))) (node (node (lf 14563860617) (lf 963877534721294388) (lf 14093713490) (lf 14563860617)) (node (lf 118211393167559) (lf 8264961095818015064110) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 14965735460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 134149814779916) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 1117002666804314147) (lf 1319057) (lf 1319057)) (node (lf 59929625468997) (lf 9150566944242804670516) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 122608700391480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 765703198936973348) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 107756703383588) (lf 1138821)) (node (lf 11745419399) (lf 1117005970372755534) (lf 11745419399) (lf 11745419399)) (node (lf 1062970472097464460) (lf 8855446061760190873654) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194319) (lf 14966882372) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490069641) (lf 3342709) (lf 7969876238833885413418) (lf 13490069641)) (node (lf 8929061900174174208146) (lf 7600923328666862616592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 1117002666804412488) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 13086916636) (lf 7748524331441874059332) (lf 1543675923)) (node (lf 1581247) (lf 105558753935388) (lf 1581247) (lf 1581247)) (node (lf 53332555816989) (lf 74773770788872) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 1098955282677268492) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 1099008059235991656) (lf 14698373275)) (node (lf 48933166948361) (lf 1008901980485746734) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 134153237332004) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 6567788569145960087572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 13288128548) (lf 1409359877)) (node (lf 1053937981793255562) (lf 1008926176385433690) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 1116994970223018042) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 990900782491205702) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 42332338626571) (lf 13086515228) (lf 1062942977796407338) (lf 42332338626571)) (node (lf 134702322573461) (lf 8043708236831480463376) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 963883575726997582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 7969759126551875895304) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1220629) (lf 864786796906020910) (lf 972885278631592004) (lf 1220629)) (node (lf 1614019) (lf 981896874993221660) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 891817738975625228) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 8707664920497642422284) (lf 2105585) (lf 2105585))) (node (node (lf 778273) (lf 1080966176089964602) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 7379562419573154644020) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 93464864161834) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 107762072190996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1062968266563715108) (lf 1105927)) (node (lf 11745452199) (lf 1008885487810871312) (lf 11745452199) (lf 11745452199)) (node (lf 133605361344659) (lf 8855355995265201438784) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 14967046232) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 918823943845543952) (lf 134152364916786) (lf 1171471)) (node (lf 855784546461073558) (lf 864786790262095900) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 1080987063388209236) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 111059801817096) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 972886378143219782) (lf 5838921751)) (node (lf 1026932878649893058) (lf 1080987063388209180) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890961569) (lf 1004411578487455764) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293443) (lf 108861046964236) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 1008913531800387648) (lf 1564823) (lf 1564823)) (node (lf 8634058124478226456770) (lf 927840484922605620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 11946156082) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 9932963860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 118758396592166) (lf 40133315338245)) (node (lf 1974465) (lf 8043591143241168617488) (lf 1974465) (lf 1974465)) (node (lf 51133264076869) (lf 9150666030031676768320) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114357) (lf 118760074444888) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892968591) (lf 95668450738204) (lf 14496235576) (lf 13892968591)) (node (lf 12550824107) (lf 1080962874132037660) (lf 12550824107) (lf 12550824107)) (node (lf 121510733439179) (lf 1004400582565707784) (lf 121510733439179) (lf 121510733439179)) (node (lf 1941725) (lf 7231790286609372577804) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 1008905283517022260) (lf 14496366680) (lf 14563942537)) (node (lf 118210990497927) (lf 9150422825756193669166) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 122608834625572) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 972854492306014220) (lf 3490065) (lf 3490065))) (node (node (lf 15101075617) (lf 927853686511222860) (lf 15101075617) (lf 15101075617)) (node (lf 12249052438445024641036) (lf 7379535399074901999670) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315742797) (lf 778296) (lf 7315742797) (lf 7315742797)) (node (lf 3260741) (lf 882798990016725028) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 120952453529636) (lf 1138823)) (node (lf 15503515783) (lf 123151745450019) (lf 15503515783) (lf 15503515783)) (node (lf 61028197556295) (lf 7896071256936496496698) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 107764958167108) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3449251) (lf 108863060230186) (lf 5033517067)) (node (lf 31339638579221) (lf 9150449830861283524624) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 8855446071655795523656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 81372987424776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570256915) (lf 123156241842204) (lf 8117477227315245695044) (lf 5570256915)) (node (lf 1581121) (lf 1080969471201902620) (lf 1581121) (lf 1581121)) (node (lf 53332555767885) (lf 1099000913752653832) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023615) (lf 6567806579146423091212) (lf 2023615) (lf 2023615))) (node (node (lf 51129505521685) (lf 900822190994817082) (lf 51129505521685) (lf 51129505521685)) (node (lf 119310502125765) (lf 9150666020136072118318) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 122606687027238) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 801722101290909716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 1098987168514752548) (lf 2483134469)) (node (lf 7315218469) (lf 1080987068958376032) (lf 7315218469) (lf 7315218469)) (node (lf 63227757764691) (lf 9150666026733141884986) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 1098987173548294214) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 107212047613968) (lf 990889780730855474) (lf 5167521805)) (node (lf 31339772796967) (lf 1008885487811330064) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1117005965339295822) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284696) (lf 7969795155348894924808) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 29139004465157) (lf 918829992434565166) (lf 9003002007648207601732) (lf 29139004465157)) (node (lf 1613893) (lf 113255335444508) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 9396019212) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 76972793724940) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 900825483422728227) (lf 778255) (lf 778255)) (node (lf 99740291179273090748661770) (lf 7896071253637961613364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 12819185706) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 882786897804951572) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 134148204068900) (lf 4764803079)) (node (lf 16040452263) (lf 7084333429808762830864) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 8265069192104676802624) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 1564776) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301739535) (lf 89619862028304) (lf 13153894456) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 963865983540641820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 9150566962934502342742) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846266589) (lf 118756383326216) (lf 16846266589) (lf 16846266589))) (node (node (lf 1761431) (lf 1116999921649516590) (lf 120959835799626) (lf 1761431)) (node (lf 1026932878448541828) (lf 7379508373079091216430) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564941984) (lf 105013293416468) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627507527822) (lf 918844286085726280) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 9150512901047276126260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1004421476105519154) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 8117513229723985657876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 134151559610406) (lf 1188989884648439812)) (node (lf 1466419) (lf 7084369458605781860368) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8043699260418551283784) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 134153237332072) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 100066497314844) (lf 16375513144) (lf 18143082815497)) (node (lf 16845856939) (lf 918834384642424860) (lf 16845856939) (lf 16845856939)) (node (lf 121510733373595) (lf 1004410478170505224) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 666609717644263436) (lf 1056863) (lf 1056863))) (node (node (lf 118757323341960) (lf 864791194952532022) (lf 129757136912476) (lf 118757323341960)) (node (lf 7896134315035445444742) (lf 7527172397661583638574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 1564708) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 9003001976861882023948) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 981896882039767116) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 8855301946572114755638) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 122610042732600) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 972870983906312228) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 891810587452260388) (lf 286725)) (node (lf 6778429477) (lf 113262784577614) (lf 6778429477) (lf 6778429477)) (node (lf 130306960629957) (lf 918834385179476022) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 134153237332024) (lf 1957999) (lf 1957999))) (node (node (lf 13490004103) (lf 3482023) (lf 9002812842170206535722) (lf 13490004103)) (node (lf 100617462112403) (lf 9150404794865009737744) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 8265069196502723313736) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 7231754255613330292744) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 107215269134364) (lf 1098997064119550008) (lf 1224996691971784712)) (node (lf 1532085) (lf 900822184887795740) (lf 1532085) (lf 1532085)) (node (lf 8191345281055680184474) (lf 12818907144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 76969572335628) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 900827140072210486) (lf 8117540285406610391122) (lf 3959660571)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 118760074313764) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 801722100888141844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3227987) (lf 13153894436) (lf 1335435)) (node (lf 3959808043) (lf 131954482479188) (lf 3959808043) (lf 3959808043)) (node (lf 131405532717255) (lf 8855337977568157040698) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 1004413780866187334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3416479) (lf 120957688315946) (lf 11476787339)) (node (lf 31339638464533) (lf 8043681215233716191248) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 981896874993287244) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 972852292208590856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 136352529055772) (lf 13154189380) (lf 14161191059)) (node (lf 1581217) (lf 963880277192015900) (lf 1581217) (lf 1581217)) (node (lf 105180088500219139439820828) (lf 860280996711710732) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658034801) (lf 7969759128750899150860) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875818004) (lf 927848738104918074) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 972888033719779464) (lf 7379535397975390371892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 801722104512135188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 852004) (lf 9463472261)) (node (lf 164933992267788) (lf 810727101253779472) (lf 164933992267788) (lf 164933992267788)) (node (lf 102157552558725185994768402) (lf 8043681241621995257920) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 1062960575552520266) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787525) (lf 819744752043212816) (lf 108863597101106) (lf 112709673787525)) (node (lf 65424633159703) (lf 8855419019271705673744) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 981902372551442516) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 7305793433487435923464) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645083369476) (lf 95668451049518) (lf 115462009143366) (lf 10182981059645083369476)) (node (lf 97926681079912863791333380) (lf 131948912214044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1099000914021089292) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 927847087293972544) (lf 1564833) (lf 1564833)) (node (lf 113813212455051) (lf 7527172400960118521908) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860044900) (lf 1098983323848310826) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 891794097059708948) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 801731996895559718) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 6715425569931664982032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 1116998268757901376) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434528969722038816768052) (lf 15838576735) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 1062957271447273528) (lf 9731956871)) (node (lf 1405189058262908980) (lf 864790088797028380) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1794139) (lf 1004379691844468744) (lf 1794139) (lf 1794139)) (node (lf 2105589) (lf 7969939270536971042824) (lf 2105589) (lf 2105589))) (node (node (lf 14429905047) (lf 900827139937992756) (lf 1062960569982451786) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 8855247898978539700270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 105015306240036) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 120955675049996) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 981894683016511560) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 1116991671688134708) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1098983324385181746) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 9002983966861419020308) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 97863514603556) (lf 286727)) (node (lf 10847144907794593103878) (lf 1008919579315667022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464516) (lf 1116992771199762486) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 909834883244310596) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490004101) (lf 3195253) (lf 1062942977796014122) (lf 13490004101)) (node (lf 6863008549520194945170) (lf 9150422809263519252496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587207) (lf 981894675970031688) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 630578721601978376) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 113260637044764) (lf 134148204068920) (lf 10805715085)) (node (lf 516155) (lf 900825483422728220) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 945832893064970252) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 963870386754863158) (lf 1062968266563846232) (lf 14698111123)) (node (lf 48933166964745) (lf 927837186387722286) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 12818645028) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 972858889278357524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 1062957271447273508) (lf 7158066364012550996100)) (node (lf 129204361715851) (lf 1080981571400237142) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 981886979388637242) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706664) (lf 945864786217418822) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624500363) (lf 3441023) (lf 972870984980430890) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 918813494458548240) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191327264458147414166) (lf 8265123241897275113548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943320) (lf 91268592222216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161240211) (lf 878301994572759086) (lf 8117513256112264724548) (lf 14161240211)) (node (lf 581699) (lf 927853678659469340) (lf 581699) (lf 581699)) (node (lf 14832853197) (lf 1004400582834143244) (lf 14832853197) (lf 14832853197)) (node (lf 8657969217) (lf 801717703244398604) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 981891933633462330) (lf 270363) (lf 270363)) (node (lf 118760746287240) (lf 8264979113515059462196) (lf 118760746287240) (lf 118760746287240)) (node (lf 7047274567) (lf 1099000915765919782) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 945837291111645204) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3293533) (lf 1062964968028782628) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 900799095143366672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 918839882737614912) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 14093639762) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159850864778) (lf 864780748316999696) (lf 120958225186866) (lf 112159850864778)) (node (lf 100617327796375) (lf 810743593928343580) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 1008926169741606996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056379) (lf 108860778528776) (lf 2056379) (lf 2056379))) (node (node (lf 98966046916740) (lf 981880387217866798) (lf 129755660517446) (lf 98966046916740)) (node (lf 112713432342661) (lf 1117010363385823260) (lf 112713432342661) (lf 112713432342661)) (node (lf 12987084341976450695200) (lf 122605479067668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 882782499758440460) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 981890282822516800) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 8265042163909842763828) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860028488) (lf 882803389875388466) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211577) (lf 115458653700116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 12953444497) (lf 7527082309176361648144) (lf 12953444497) (lf 12953444497)) (node (lf 64327135158341) (lf 8855419045659984740416) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 1004421478253002834) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 108858631045176) (lf 13892706443)) (node (lf 11584834533905444192282) (lf 98961684070428) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 67626072694859) (lf 1004393985495842824) (lf 67626072694859) (lf 67626072694859)) (node (lf 16443613405) (lf 1098953083654569992) (lf 16443613405) (lf 16443613405))) (node (node (lf 10805747849) (lf 981883680853491747) (lf 129756465823826) (lf 10805747849)) (node (lf 127007486189767) (lf 837765193840148526) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 107764957872164) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8117513225325939146764) (lf 3408145) (lf 3408145))) (node (node (lf 1581217) (lf 1117002666804314179) (lf 1581217) (lf 1581217)) (node (lf 51132458639373) (lf 8855446060660679245876) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 108864469516344) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 11140382756) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 111055640920100) (lf 1204357)) (node (lf 15503581351) (lf 117660831105108) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 9150593966940080570422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 945863680263340100) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646729) (lf 3252619) (lf 8117450191423830261802) (lf 1646729)) (node (lf 8929061901273685835922) (lf 864770298930003984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 8265105225299742343240) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 666607515399782408) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 117660831105052) (lf 7969885260326791331908) (lf 1812111379)) (node (lf 1564859) (lf 963875879145439260) (lf 1564859) (lf 1564859)) (node (lf 51133398294605) (lf 1062954524547579912) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 6272640659568023879692) (lf 2056383) (lf 2056383))) (node (node (lf 981886983751221386) (lf 1080971125167358006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729259970569) (lf 1080959575597416494) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 6567806583544469602324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 972886377069330468) (lf 2483101701)) (node (lf 1053944578863022218) (lf 1080983770423492698) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 8265105217603160948794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626565) (lf 95668450910254) (lf 9003074050948594499626) (lf 42332338626565)) (node (lf 16443154581) (lf 8265069165716397735952) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 981897974504915022) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 8707628889501600137224) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 29139004465171) (lf 878307492130979886) (lf 8707836088069808390212) (lf 29139004465171)) (node (lf 1630403) (lf 1008918473160097820) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 9002812825677532119052) (lf 2105569) (lf 2105569))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 58829174300683) (lf 7527136372163099492404) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911047) (lf 122606955462698) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 7748515297854340235284) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1098997064119549988) (lf 1006706695)) (node (lf 11745452175) (lf 1116971880478375952) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 9150503900445091135552) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 14764728412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 918841536031588368) (lf 8707836078174203740210) (lf 1140973579)) (node (lf 1107989974220161190) (lf 900815587817930780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043081) (lf 1117015860944044116) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846332141) (lf 7748542312855034740744) (lf 16846332141) (lf 16846332141))) (node (node (lf 1237139) (lf 1080959579020197934) (lf 1062958370959196230) (lf 1237139)) (node (lf 918844288368394372) (lf 1117015860944044060) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 12819005460) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3318163) (lf 7969885229540465754124) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 1080969474624847936) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 8043708256622689763380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266891) (lf 14966734898) (lf 8255266891) (lf 8255266891)) (node (lf 3391803) (lf 129752305074196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3178861) (lf 120957419880486) (lf 1188959098322862084)) (node (lf 1974417) (lf 8264952072126085890064) (lf 1974417) (lf 1974417)) (node (lf 64327672078421) (lf 7600977402648716738632) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205941) (lf 1099000919121363032) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 107214061027356) (lf 14764703800) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 1116991671687872540) (lf 12550824091) (lf 12550824091)) (node (lf 138003542139091) (lf 105012487716872) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058959936815324) (lf 81373255860236) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 87970997764232) (lf 1008913530995081268) (lf 129756868477016) (lf 87970997764232)) (node (lf 127008023109831) (lf 7379562416274619760686) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 111063492804644) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 8707836057283482812428) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 112161125466188) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 7379562420672666271798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194637) (lf 1826872) (lf 7584194637) (lf 7584194637)) (node (lf 3293509) (lf 891806189405683748) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 6979780644) (lf 1204359)) (node (lf 8486322024707295297670) (lf 123156241842260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 8265006138411358617658) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 107759119622212) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 3506553) (lf 8707755008982864412714) (lf 9597722763)) (node (lf 64325255864371) (lf 7527172381168909221904) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 9150593976835685220424) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 765686706262540296) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 123158389325852) (lf 8707773037675025088580) (lf 5570453523)) (node (lf 1441187619047669792) (lf 1116998268757737500) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 765688906225369100) (lf 1958111) (lf 1958111))) (node (node (lf 51129505521677) (lf 900827140340645946) (lf 51129505521677) (lf 51129505521677)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1004410480183771174) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 7231925398996240449556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 13556596772) (lf 4630618117)) (node (lf 7315218445) (lf 1117015865977405536) (lf 7315218445) (lf 7315218445)) (node (lf 47834460741651) (lf 7527172407557188288576) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896947) (lf 1099000917913403462) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946263557) (lf 783715955024183312) (lf 1062947375842525234) (lf 1946263557)) (node (lf 31339772796951) (lf 1080943082922999824) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348809) (lf 8265123242996786741326) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437720) (lf 9127264264) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46731190509573) (lf 918841538044854318) (lf 1062957271447568452) (lf 46731190509573)) (node (lf 46734412161093) (lf 1008919572671741980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 14966423564) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 1062926485121597452) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 900825483422752832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 8043645206227906461748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 11409285162) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 9002893894868871446548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 1099008059235991588) (lf 4765048839)) (node (lf 96218744414351) (lf 7379481334988652527632) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 963875879145603136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 852063) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154239499) (lf 107212048072720) (lf 945863679390810168) (lf 3154239499)) (node (lf 35737953558581) (lf 1008901980485435420) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272265) (lf 9150593984532266614870) (lf 15101272265) (lf 15101272265)) (node (lf 2056429) (lf 120955406614536) (lf 2056429) (lf 2056429))) (node (node (lf 12282159251) (lf 819754099167117364) (lf 13556842570) (lf 12282159251)) (node (lf 1630279) (lf 7600869301964008489006) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909216) (lf 1062954525352886292) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 8117477196528920117260) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 918844288233209928) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 963869282075836468) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1004423675128807474) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885118226438) (lf 3375473) (lf 8707836071577133973542) (lf 1188989885118226438)) (node (lf 32439284441139) (lf 7379517363785671557136) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 8265060189303468556360) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 1099008064269221996) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 107214597963804) (lf 115455700910136) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 100061195714588) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 8707529812508821061644) (lf 1007727) (lf 1007727))) (node (node (lf 118757994446984) (lf 878307492667850806) (lf 134155183489116) (lf 118757994446984)) (node (lf 8486430125394151096454) (lf 7600959373956556062766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 778276) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1062926485121990668) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1008918479804039244) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 7527172402059630149686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 122610311200824) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 93465468026916) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p32927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c364829681e303c4076802e86930cb41a452b186321a340ad82d8a55f14dc398854ca55b4a6c31a445b8676116a955c51f250d4aa60ae928ca54f11cc897525f8e5214ec952843b107e210445588a710a620cc92f81b109351e3639484c70a3e4a540d3c1e510be069c3f6878ca50f07ac94352a583161b1c21d84f0a547024c950c1ed02ed4a7e05c922d0349154629b855086b7012c1ad529d8a8614fc272529b8c2618442c552998632056c16a529790ae226e44e889aa52b14dc0f2851f0a994a4e12a8232a5233fa489e847123154a3e38487110ded498e1968043028e498c1a4445b8cae116a946c5430d260dcc259528b9ac239cc2388e2488b704c422d52898a32147c67052878a6e1cc42a6921d06494a160268756a3cf013c8f352838382072c0bb435d87f60d72940c1c903ae05da93fc12708b949f62a0854308ad49ee2de85b90e450a0e0ff8282a4f30cec093845aa42b1cd490a52778676116a93ac5af00ba172c8f0c07d0f6721cc3b3c8510ecd1d6e0f6817e8c7f47843d945b381b60942162c5b30c7e0b142b682110eb621a2939c5eb015e08da938c5930b95186e30f861b0b150d1619683448abf1d042af5155953e02e45904f7b9ef644d41c891169ef70e5c1c591549ebf2b2c05c8b569e8b3d147af8f4d07c63dea7afcf451ebe0f847a84f61872e164c1a44f5f87ce3d167b08f5f07da3d12937c7110e0e1b02936c15d096149ae1f483e5227549a62cc834a8fef21443fb52678382072c0bf5265a37e051a3bfc8510efd498e3fc87818fbe1e02930c141034d497e263854ca4bb1d142ae525b8c1a0c4c06d824ea4b314dc396854ea4af48d43998722a4ab0cdc2a285430705494e3a292528f7f228c3df52538a7e07d42af525183da493e0758110830319b42c5417d82fa070c0c0524d8262117a164c3110591492e01c834700f249263b087f0a32f0c348cb524780720d1a922c0a507ad490e3f0924191561eca91fc1c703b2044291ec5370a9e069491dc8550f0b229c3c2523983de48de0ae817ea46b1b2c364858a81a7178c31140cf819e00540695233814a0f62918d22f225248a488d522fa45e0f941f18f6aa45f45841f88f5ca45b06dc082522b831213ca914c3eb07c63d1a219c54501ea10ca913c0a507b548967648ee307e23a32911d22322520fbc7b5522387da0fcc7a352219ece45f41f89124a43f14dc0f591970a9e48763f4885b90ba216a90dc04d024200ba90cc15b03de05fa90bc6c703160bc290ac6110e45484e2a083170daa1c8a908c05106b1483e32b813105254836323858b0d1219ea905c595041148262da805f06d1481e03d92058f361d864528760a40704948cd520180ba01f28ffc1f90f321fbc43582090692197c2e546c38d9e1c8a35fc6c30e121afa8fec7350ded47ee3fd87eea3f3121433451f7808e043406651f585f607728f9c7f310f7225c43d47538ea6224433451f18d2e059c16c48099012228c3f751ef9012228c3cc51ed82de05a40ee51e98b0e15cc8f3c40906b94736239811b0291471634b8167096146fe3cf877d90fa1df23fec6cd0a111d5e05180c88e9b14fc2af4749867217ac05783d88c4f16443b087670e9a1d5c44788730cce15a42e54007800e00148f341bb8146095411a4121824604840ee407580ea46fc8e280370d460cd4018835d006e169482440758376036c03a80dd01f203548df91cd238a47b401b83ff207e174c1ef800300120ef4405874d0ffa475c81a88090e9222344358409208a36042c791ef073a189c82191e9209547be5918ad70867188421951ed8062034a8f5c5450c4210da8f4c4770d4e473a1abc33506ad469e10282b5234d479e31e8282a3cb056c0bb47ab8a8a10ca3adc75b0f55200e4288802a3c71c1431688a923c322ac43f51df914620228eec33506b91fee3a487fa8ebb001c00085b1041d1d3e3fd88a310d506ee07c8037006246fc8e281bb01a61a8e2059048837746fc07c80370376412c313c037006a3e3401880c9004a0adc0a741bb8d460f7c01b91bf238a0ffc81f85d30006002406e83bd101a1d3c43188090e9221dc01a8f8d239a163c03a80f9036e06cc01980310bf2032401281a30f061d7445481bb0c4d470619a91c08d4746fc01880f901a5189e446886b0b1e172c2b491dc83771a74351858f037a06ec00480070c4e170c38286390ad947763318299029d476e8e5880aa3b305740ee47d38eb61f4a3e6c7cd05cd20a63a98828a3af002400091d58b5e0d9a8e9c40706b947462e5886d8e9a21b28e7c5cb0ad219828e6c037208d472e3a687fca393203444b8826a38f0cd41ad47a78f4e22943e051c5807200dc81351c3914a1e9a8e0c5a706b946fe01b80331e1946f6092814e90231d5c40847a591461e928ddc5b10b9546e6093814ea36f04248dac8590ee7221c3b9416582c2059401751b382c6057c01751b182b2055c01751af81b6041a8d6c541078610ca192c30d064946ae05c80fea353080412f823095732b0455e84c11571469e092864d0525469610080230afa087a768c389072e0e4c76851a3840215ec146821ea34327f48cfc43b13f54676032806903b946660279198a33701340a74e81a3363a0401980371de13a068cd8e93007a3a028cdc03500760104741519987fe0d728cbc1eb0645) (ReplayFast.packedGroup 6 0x79405c92cd25f221640db877302094ce61b093378d0a055424e533582b60b62976c60b25d94cce06e8425072218b2998c0db26594cbe02680caa65b0c9497e8104a6574c0c994c88b0c554c9e1e181950a154c961208f24a647062c36382f29e4f3c9c12090b0a64306a49698104a63f062c279428b85160b5298ec15b05b548b691681a8a63716941aa5319a5fa0c9298bc60b08454c562df8380a627073408853118786142a987c09324a14c360f9855ca5f3079497c530b878610ca984c1e901ba182c315888910b61dd440f8551020e109425b807106be0e9a983c3c3260b065436a850a8c5f0db421846298c5e1bec314530383c64c02975c1e50a42153c9788855178a1e1497553018e5e0c9297fc227049d4bf63ba87e8a5f71cc419252f9a59a4bde91d81a8a5eb216c3dd52f3831206a2978c731064a4bbe90e854ea5db037421152eb860a2ecc06092e9830e06a2973c0a501a14b960d4923b0a9d4b8e305836108494b8637c832491171fac44552df83e2137c3a64be78a462f9a124c0c10bee092296ed2d90aa14b6e2a792d990b6222296bc8170ed94b563078250a48f491c31652d38ee61e22968c8290fe94a961f29026a53f074c0bf5293a36a041a93ac0dd17b949ae3fb8794a4d32194429525f814e02bc3d551b7a36e4b3292ec1bf10d1492e082862b248f1ddc445523d8c2a10d2915c87d0ad9488e30a8634a4430db4259521f81ba041a3eec7dd10bd48560988657052909163d78244a417004c00f814ea3ff16748ff4265863609928fcc1e1253d06062d18180a39f16448e751d58cfe497a162c1fb058946ae1c892749ec3079491e48b1865a492a457c59723f122b6186921e9157488c91048a983c246aa453c539254922961f5926a914700e47b046cb8d96485244ec20125250d7619c835c8b670c4c2d948978a7e4972448c32d24d1221e196924690bb14e49154851865e4752422c1f9241506ee10181ba849f0c4c12743c186620f023f6c1e7235d153e29b854e86c70cbc1b14369865e0da2165c311059508460fd8210841b07ec106420f83f6083a128c31304a10936189824c877b0cc41de42cd86220b32129c31304a508260fc820886470c341914321861a0c8218fc30d063d0d1e196834686870cb41a1434b865a0d2a224c33308910d96197836486cf0cbc1b3436b865e0daa222c33308891136199844c888f0ccc22344f38a7213ca211c53d08451e463f687908fd71fb43f547dd8fda1f723dec7ed0f791dde3f68776837f21740df483190ba20c23c5c85d0f15205642e8814903f217440f47df90ba21123bac85d0ee900463ef80108f471f7c3d147698fbe1da23aac8510ea9213e428884e905721444154885910e221240ec88710391ee644387b88f63221c3d847c5913a1f1241ac89d1069201e44e88069083229c420482f914e20ba409c8a710251f5e45387d68f5f229c3d74865915621923acc8ab0eb120fe455883e902f22ac40b47d591561f523e3c8ab0f8d21f643e8890909b21f4426483d90fa20f23e8c87d0fa1212e44b884a901b225c406476b912e1daa41dc8a510751f3e45287ce90c3228c430474791461d1a411c8a310451c16456870490d322c43824867915e1c12432c8a90e0915b6432856c90c7218c2b6486190c215b23cbc8690ad91e56433856c837f1e540df47938f2606fa3c8c797037d1e3e3c881be8eb31e3c0df40118eb200423aac75500211d463a880108e971d2c00847478e8e0042967c05123b90bbe18782ee85e30c3c17842f3861e0bca278c53909e1126629d8498893714ec24d449d8a761272210c53d0841109629e842487770cc41dd43bf86620efa1dcc3310771112e199844a8a9b14dc2a645498a6e15222a5c5370a954afe10192bea3a70cd48e952b78a824ada957c1eb255d0d6e19a835a8ffb15043fe455f8a7e157a8f3c33523cd49b62a1926ca4ff0cec93f52cd83d249628cbc731232d491619c9244a49b195c92652278672489a90bc30f242d48ce19c9232a4130cbc90451e9809e47a2908c3352421099e18d8266886f151421b4231840608c211ac203046908ce1018232a3330ce48cc4359866a0d62282c5410a090d5619a835487bb0ce41ee43d786720f5a1eac33907a910c62a28430885f151421744358a8a10d216bc31905ad0b6e18c82da85bb0c6416e44578676115a180c3170601087e100821e846f080c11b51a9814e46a2147c205051d0a4e102829288bf0cec22f4459867611621c0c337070112d62a184b48967150c25944b18a8612c216ac31905a90b6618c82d8852f081414b4291840a0a4214ac205052908e6101823887070cdc1c1437f866e0dfa1bdc33706f50df619b837c87b30ce41ec43db86720f6a22ec33b08b912b62a184ac895f150c257455b8a7e156a8d6c615235914362a0850c8a13150428445078a82141a285c5410a15156629f85588aaf14fc2ab455d8a7e157295ac33725694aa626c92a8a4fb0cec93e5273840649ca8e2c5432389483e102920ea3e30c648f852cb80a24702964c1b703454b1e0c48beca58b010c1a4483790ba20da3e4c89d0f914b0e03281dca583046493152bf84ae029c11a52bd8efe224a95dc5bd0d75474e2d291d2a57317ec2ff858aa56f064c3fe42658e4609940ee52b580da16fc1c152b3840a)) (q (ReplayFast.packedGroup 6 0x34342478467194934466d194711a2207540e38355074650fa688c2211a2151ce00b91dca8e301c40ea81c7287f4774028817699cb33946d1533d905220026ecc595267a21126abc59f054608226a1d20500f934e629e80e3037d34d61188db09a5b08cc6d84d2782320a84a1f4ce5a8de0c5c39081d906320c6c8ee83550026005400b803100a2012c027821f0af215ec2d5823919ca10d41ec4d1f90561e82672c31706320a5c6728d1f0662026c6ab8d071c520e146be805d062e0c6414b81f91a4e1fec3a383690236046424692771bb1349e3af80bd00f5347e6dd823b1aed33966a18d1f1a6a34b469c8ce51a42349c19781ff0542046402e809d108a1d543d0546f86320c6ca36c5bf00da087aa35c041054e50faa34c579003a087aa33c5df244d51961cf835aa8c71e8c1045461809a4b9aa2fc5af06c5517624f945b80c60e02a2cc09d0bb20efaa2bc6a708fe199aa2ac5a723cd514e3cf887d0cc5514620591dca89f0c5c18c944d8262195c14b544b80960d62a24c40b06b1511e0ea81c702ed510618b831b2881511618b831b17e54af60a392bd0ccd510e3268290a883028c118543f828e46fc422543d8b4a101c1aa543b872216bc02e8368a873169c1ad543780824992a1ad1bf041150ce1c485af24e150c631a942f86360c5413d542d893e49e2a15c645023e1122a14c5a7284f0e8c1ad5265a4ca0822a12c667284721f43cf54218c7a199aa0fc64b24fd50768da93f2a837183431554198e5e4cb60f3932ca82f114c25a535b8caa4d6aa0acfad21fa0ab480c54138e824c32a08c1f102ba156c38484b2a81f19fc26186aea81b1d1c3bc8146a6bb038c9ae540b82ba05e29dfc1e901ba4efc2a85409872649c2a03c0370b3e0aa4a02c07d28074814104434580b600e403e9249068950060ca86d50a114ffe07280e7005d4df639b937ca7fb4bf4191489783ea225a9fdc513076645729fcc1f30e994fde39893f2a7eb07a49ba53f383d215429f8c68502aa0b2a9f7c7d70e094fb62d08348a7d74da401753e9a36600bc14382d8a437028c101921aa7cf07940c4851525ef4bdc2a653e5a7ca44343559194a7cb1a9c3569110a7c7059c25a53e18cfe1ac28b2cf45114a44741f89164a6d304bc09581dca347468c9b453df8426099a9cbc2350c324e5a97dc1eb0fc24bea9eec62101ea10d29d6c15527594f6e1139322a7b3028c9eb539da73a0d1a9ebc5e104691ec63068227048e1eb43d892410fce093c0d99300a7ab07ac97d53d3844e091c3d687b124821f9c12786fb06492a1e16f8a86a7a3193433d53cf82e6088a9e6c1e724b61cbc92087e106454f2e0c4851924c14e9e36393a6a6cf21949b353c9a36a04123a8c7511052112a3c9c79302094f1e02380c8a7834f040c7828ea78b016c10853c1a41e4f0414853c38bd208da9e0c6550a114efe21193bd903a21629ddc2d50d220a529dcc27f242d4ede444862aa76b049414753b382ce12ca9d8c15d09654e9e113925b274e0bca9d7c22724b54eb634282c887970f2c0c9850aa6db182c3b68775102e22249b653ab8172492a9d4c50b039a1eaa9d3c7d70f694e9602680c8a747057491053a184fa0b62278c18909e14e7e0e6850a8f2b109421185af0f2a0efa9cec5cb273721b43f8539980960d5a9cbc5eb0f554e562dd8380a6231b349884bed8e6a2fb29c9c74124e94e463a092dea71f0dc4218538d8c0218d29c5c4df24a54e260ad817aa70f1cdc96f53858ae2160433d5383906a215a9c0c7130c694dfe39b9274a6fb14c42ae537ba36a48b29bcc84110a94dde19281a90f161fa29bac0dd02094dce9a58348a6e3194434c536f8c7e18aa9b6c425071a18b29b5c64b24f14da616782928f271dcc3c94819908220629b3c87f0c554d5e20b88218b4e19ea3dec35f08491dde30680db1042205c3bb87bd10fe4d5a9b2c60d01b6214c42c92410ee622149abd25b26ae04129b1c81708454d863478722a6bf0ecc9aec60f08454d6e3288722a6b3183c1275357847e18aa99ec5cb264f21b43cd52f18c7a2182408c7e910b615423cac8110f294b7606d860d24954b1e96b8104a45b036c08251d98e8215725f9c5e104652fc619f911a97cf169c8e34bdd8a8647625e9c1e7017a4cb25e2c22705e52ece26a923696d307ac9784af7a5ba18aa53dcbb317e609dc53d826d16d2036c57b8275178a078c05c8bdd17e204143b7878525d62f4c067922d17ce3d9a916c52d258e4cf25d9cbdd17e22bdc5d98a7b04d609cc9a78b69178a2f4c2fb860d26552ece57b81e117662f1498187e90eea1e2c9938bd301762f9c916532797ba2fc4975c7370a6249d60f8855c97bb2bdc0f28bdd17e609d413b826d178a29ec5b480b90e624cc25f6c60124452f763968af703ca4bac5e9927514f609ac139830b16d22f14367860d26064bc43f4850f0a2a207c5f69327032a2f7428580e326a70ec4211527595ee1cb49758bd303ca4d4c287851517da1b345d98bc5017249d25d9caf704d20c145b48bb326ab02e49a35353a5f22bda9a8c04f06ad4cae397932aa69f1cdc298930ca4eb0c2c996932724e94d36104934b8f461fe29a4d1b50aa14d1e06d8227020a496c9a2d2410ed94d0e0e98176a6831b1c1d984f2a67f038c212533d8a1e14c40d480bb17a54cee36a850ca5f3) (ReplayFast.packedGroup 6 0xd1a67fc64b0b1533ee154820899cb00e46724cf787120e5c67f4cf1862e0c6418d8851846651a411841fd90a207f467885950b2635ba678ce1d0b42363a0fec1fd1cb90ed633a86ba83fb368c42883b503fa33c46898cfb008a08243cd886d19ee0e5ca378319063634342d585af043e37bc02a94069a1b0e5c93886a91be533de0fe8cf1076a0114104879b10da51bc18c831b28fa33dc030821f0ade15e468686250c0934362e385c90d520e246f74cf78cb651bc67f8cf71a0533ee6d1885119f634341044cfb9b4651bc4288e0b0b5e1e6c4368cfb1a22171a67dc79b10da368ca3788511c1616bc18c831b0c4a34442e5839119f601846a4821e9a27368c428946f1b62344c6d1885103fa1bc47114d21823e1d1a686c0371a19344e6d18851076a344c0fe8cf128de011410487a10fee0d246908e3d1aba0adc6a94d5d89061bbc71a4d498ade15e43024d219b4621440fe8cf1076a011410487a10ece48041108d0699d7506c31f85b2876b07f46b78d651b1e0ed4a378d730de236546b586a928650ed6a378d731b1e0e2443588730ff61fdc6e48d49076a362c6758d9509020d241a1803f23ae0f84690841b1aee345e2ef923299d751bc6b983190636469410085a319d60d241a3846907c20fbc6c18d771a42192c09385df014a01342c5802f00aa345a675c03928e10ed6a378d731b1e0e2443987f71b92352443583b50dde36521dac7fb28de35cc1c485af065a1c5c0e7831906360ed44518349068633ac000803f23ae01841b48d21043e35ac246857b1a2e1aa493c8d770a1a0ecc66943b58ff60cb4237847b1b06361ca278d6703fe18f443083b5110e35721dad46f1ae60c6418d8de1043e15ec93c927f091a13d41b183b51aed37862e88055003a0d9c20d83b507b235da6e4c0430692121c2418d950dde362a6b2c69b28de35cc6c79471007246aa68dc4f508ad344e0fe8cf11a261bc468d4d5d82e633aa68dcd8f1b2a374453d86a91ad5344e0fe8cf128de1c3c38e8d651a2638e471e86bb28de29ec3548dee9a2739146e48d1b1cfa378402282090f421dfc3b387f71bc60e2c1c38d131cea05cc6ae84870232051a6f1c349090e11ec6ae8e7502e648046894dd18e1e1c7435d4dcd890e4b02681c0451a06082268dc389008a1c3c38e86bb14f608846968cf79a361aa467b4dc98e1e1c7470e8e231bd61aec6e1c6a914f5364602094049acb1bc40fe4d5f872234b602e940499e30a647228cf11ace35ac14f86f11b2933c614c8d2d19e20a6c3788e0699e339143788de683fb33c40fe8d7d1a5b0a6472282a3055237220feccf128de07f47058e1d1ade16bc1108cfb072200dc104879b10da172c688c6a91bd533ce99385c683fb33c40fe8e291a2233cc6c880451c0608243548d038f3621b4a194cf39a22340c6be41fd99e23974a3781fd1ae63744022944f1c5e18ec23782090ea61e7a0fec38919e6513c0fe8d911ce201142378239a6e608220fed44f071216bc196831706320c6c6818d830c7611bc696821f0af215ec14b8025024a08e46a48d65008607f42ea926b069134b61c4832d062e0c6418d8055003a007c030829719d6160445182390fde35940fe8e469a0701140fc83890b5e0cb410491ff0f421e6c3fb886d06920d1ca1985c90cba17c44304cf1a8de0c5c18c8d031cba370c696829919e633c400f8061052e19347118e3d1a36365401c8dc7041133c6696829919e6380418b83190636087c2bd8297024a513c14c946f1abe33c46b98e2f1b9a354a6afcd911ce2357c6e6c045108a11c49b94cf1862e0c6418d821f0af60a5c09281130af2513c14c8cf11b06352469ac47124c533c602288451b8e33c2679d46f1b9a37446b3804519e62112696c317063639146b38de31a6a15e411e8d2c99e7371c1108cf29a6b0c5c18c831b043e007411e8d349c8b0c5c18c831b05220a3c2bd801f043d380618b83191c46373432682b30521370ea378db19b62382c1c88d0c9b6351bc1c4839728f1340e6818e1d1a23363c73d82211a2651bc71c838b008a344472283e3110e1fe43d1820905363802688cd11047a370a68bc5790b5648cc20d83669a0736c468194769a1b088467d4d039a06088468b4d03a8f634341108d029a1b34441108d0ca8f70ec4a3d547da8de0c6418d85ab0b5e087c0308cfea8f71c5c18b872106320c6c67885790bda087c00e8230a8f3088467f4cf1862e0c6c11e8233044233c2a3bcdb128e308846754db19b6238a6a378e289b6336c46be4dc78072371a73fc62504f536c601b8317062a36c46e3c3911b8b01746a14dbb862e0c546d8c84505320c2a688c317063617ac057823899cb1fe43b4807c90a3368ca37831706320c6c672856f0b1a15c42b985a70b4a087c02a801d003e018411c8d1128e221446ca8e7f047a371a428c31706320a5c18d823910a2359c6d8823d1bc521467148e5d065e18f40ff8385062e0c6c11c85af28ee1fec4308e4710a2371420d85d307b236eaa3bc7991afa51d601b82a31089391e2d7832f1c8d51c66d18ce506360c642b7821f00260d5aa1fd423115d391e3fd886110a217642ea841b07b2391a688cd1719d6343611e8cf099d34c9c2e44ce59b463394a388d110e3a51bc0ea84b709660c6418d91dd0026005c028804b043e33a467f857b24ee))) (q (q (ReplayFast.packedGroup 6 0x34962a185451a49530e02282389ac7150c2a28d62a983028c11a54bf8532515c6fc829b2406376aa5ec4691c2952ee95a82229cfb11a41f08e7ca973025c1d454b782e60ea2a24c5a5009e5122a5ac5410a8a02941ee54b3809e471aa58c5410a8a0ffc92254af871a0e2470d54ad9aaa34fa8dbc1e9236d339667288869aab35546c0539ba73649c2a04c39328124e6c1a354ab806646aaa53c63b0ccd36b62a185450b6216bc6d64d559aaa497411d8dc09c770e5c4434dad9c764ad46d64d559aaa529c73454a9855229ea706c05b1c19529e1208d80a94b2d2405c8ac09aab1bd46aa54a3872e0d12a50c5b10b91527e2f082369aeb0e5c1c483931c5a342c3b58e549ac716c42d78d63256a35d2713c1eb0e620c8c90e92ae88871d1c22188609aab389c6ad4d4d8a8615142d885af1a9a4ad46aa4cd3a93e334a71fce3f293f335c28a8b489c932cec28a8cb29c4f515c7288e491cb2389ca4dc46b1cd95266386871b292f1aec94e4e279c92396472184e9292e39247308e6d0d5237da6d0c5430a8a16c42d78da1256a389a9a4c1731a1d38361cb8ce48ed7150c2a2876a9b3f4d24083419f8a8615142d885af1b3e4ad47064079833e03f403c51d1a3a2223aa4bc70d0e361aec71f4e8ba8ae386271fc54119a536a62a185451b524ad47194daf8a8615146d792b51c7d39e62748cd29c6f049414a4dab8a8615142d885af1b564ad471b4e499ab6525c7248d8d04821bc473c4e499c92513c38a949929363a2c728549d8a7e150428c851f195d3a2e2348e8aa9371bc471082411ae152660598410a9274b643154e49a9261bc4724549781664b2c37884149c0313a470054958c9a049415a8294a92709046bc48678d5e226c4335451809e1694a285297a52e1aca001c3e30ba6209c414880d0fea0efc0018890a923018c92a548f8a7e1504a46c4090a65522e2e983e709d20ee2a43c5430a8a521a3a9c7530fe9522620592caa90f018c1cf837ca90b101ca41c5a5259d52061f2834aa8ff005c22c525d8a82151405785eb07b9125e3268294892b0feca3d441d892e125420f841d24b951f600e80c8a8f715042a283d707aa00542b891dca863150c2a09430a8f30bd4185547787de0d2aa38c2d905b60a24a37c21b0b154d6607193588ed70e849f1476383ca519c2a740c3899e20ec3f8407980f2030c3b58762a8d31cb49669467a5b218b29dcc6c727de4ee2a31c7f90ed24802a2bc5430a8250d2a27c64b24f950d60938458a8630cec9264d37855a0822692cd37256a3492a06c5410a8a50162ef83d4a7c7018c1be531580da4c529e8d2970d614f1639d86c08d871cd4361534da7361722989c3930b26341a960d36924ed49ae0e09312a4c71644a2b523380be083a6b2c09b07d2359275bc23b1d6d47fe2b5844a8c83190432282f0a3af160411b51a58e761ae48b3c7190c693a2e21c850f1d1540ce36685049d17141427483e9194d39f62748ca69cf71dfc44986689acf178430244498bbe0f621a9c5eb07b50d46027804b00a2169c2d2835306a211246b38e7b08e63db273dcd6708e6412c6b3847304824612732c25504693976006807c889339942248d679ace3bda6f0c5b100b6083a6b3cfd704823e322b6c2a31f4511262b8858d0ade00c400b8015002639ec6f08ea50c76046c19981f9055a39747488d670892112c24684e707020f6c7448e8b0b5e174c3a9856c9acf0ab46b3882c9cbb09047714de1823616346f08e5d1cfa15c42b79009054a40ca1b3c5af072201741b350339ade1de441190329cbb16348b385731cba0a641558295204208fc17a8ff29cbb15bc2c69167023615c472e90338c76046c224844b091a139c1c083db028e1dec3b0903319e240ea819d033072240d2819cc7924020fac8195167823639f615692649bc3046c73e92651cfa378431d88950cce1aa47834de19cfa046c6f051578b624f1273ec2ad05563c1a73dce7b1cf93bb62d783910b9539f608d8f1528d63d0273dd1851ceb09048254e659faa3994738d19520ba09047c04e658ae216342b780311cca416c7768f7f055a39d431d811b00620054009844908961234273838107b6455c8b3805d013639c2732ce651ed139d6a31882c9ce30ab40fc811b06665032732c241208d39766f0882c9c8f05742574e458d2e4f8a71ec03d006e3a1a71cc2b527a138d63258e2f89ea49fa714c7310a9d388e2d08e1d808a0822708c59f0c7a082414187bf0f31379e6f38799041215942b082830f4e08326f3c7a50f7e379a705c1e326ed381e2d080452699380ea1a81489c03047c322844a9be704640a148a18fd622826f7c7f90f0205126f5c4e90895379e1068de38ad20a0a6f0c781028d372644686629b7b00740664dbb802e00940654db180b601da6d1c63b0cd1365624e835f0869363ea3188949b1707f46c3c20b0445360e02d807c9aef1aa43334d7380e2088a6b7c11b028d35ae20294669acf1e8c4224d6589d20efa678c391240107f66be8da319e207f469d8cf7847636f20fecd7d19ee368c67881fd0816399411e8dbc9a0f1ab42e54cf79b4608846838e111b4635f472e859503fa0f7ca378cf7068e1fe43d18d071afa36ec72e4d079b4608846be80371a0d3576390870f2861354e2d785c89a27004c8e34d118c9649da686c2092696) (ReplayFast.packedGroup 6 0x12561d1849486cf18f4141413b87124b12007c00f1caa513c728836712de3674007838d091e36941af85431ab604ec6468221075925be09a94ac86cf0d9ca27896f1b3a5154a588e5917d239442748e4297d339442a18541091e1184663496f801e395244fc11b1bd50d9e6ce835f001e227c6ad94571b4a0d9c11083aa86cf1c6c38686c1295e39542a18df70d5a0d9c64c489f913e08846d2489f826a003c6d54831a89e38621b4c0411c05003e0078e151b3a0da41c88831027636046cd8df690631bc47348d5b1aaa36946c08d3f0b4e01448e3823d1b8206ec15b8581087b138c33d4369a852342a007c831001e10f44b78be910620da40078d9d0712164c09d804302360d243fc87810f46110444f814497d305cc6ad443d9b3a164c01c843d1aaa356c3788d231a8a371c104829b047a34bc69582f5292910f601c8d9d0712164c21e496f9b3a0e242c98ce719da355401d844102764dca44fc6f31a4606846c64831801e35b469882410de2381221ec13b28c60d221b4c00f289e35046fc8d55007636741c4859302760d243fc87a3007620c2007cd9d0712164ca27800f06d204ec02183490ff21e8c21e88319b0a11061538208887b003ca278df886d3164c6ad94571b0a0114a5f82091b8e4d22007cd9d001e10f42208d5b0de2364c70283690536480c6f24441801e1bc46ce83890b26010c09d83490ff21e8c6c98209054e381221ec00f1b3a0e242c9854105320da409d804306921fbc3fc88230f4608246c98d6b0dde10f21b4c3890b26356c3788d93008a08243d0876702e60da221ecd791b1a38041598d6886d3480468c400f9b3a0e242c98da5001e0da46ad804306921fe43d18d8104120a9c150823d1b9636dc17a80a304aa08c21b4cd810712164c19e835f033e01141a487f110da172c34d94b72539003e6ce813b08d2356c0268369001e0a6421e86f31bfe0a6c8de8dde887b1bcc6c64369807201140b98cec801f11a41c48593065e067c2a08831113e1fec21e8861001e07e40ff83691ad210ec15a896e887b0e240cf85430a8210f4220864506d22fa402e82b502e633d244fc53f0a821e643f78209068e36341ef85329063164c2e885d3296a35e41048dc702e63412358c4e923fe359224ac5430a8249f422c8573002e471a1dbc00106910d9e2478e50827704ec24a8367076e0a9c6f6944f08e237e21dbc367092a01042ca813b1b3a0edc3588d5f19f91ac6a2780410b2a11c41c48d2d1a1d0ede1b3944f092a16546ce853f0a861ac423e84711cde340c34d83b68d6304ec70a43b7812e13921b3c495027604d42a1854106ce389415684731c320cec9268e250e1a1c6c15c86bb1b8637b21b3c4950082165409d81351b3a067c29f85430a821514243847d251639dc19d924d08b249f46f48113004a18dc2c082a107ba392c681869b09ca0d9c04b8d1c86cf16540fc832f00ba08243cc87fb0e8e21841db8366892b04ec24a8d71090e365a24ac495289e361224ac13b08e235c2244c69b235504ee09d857324fa169c72884731cd904ee09d94271caa11fc2338e51289e39b209dcd9d1b5e479c68581351d02125419e8d8100ba0e44287832f033e07e42ca920123561d7c3b487610ff621d43cd836706d2172410484bd0cfe1c9c15682a702761ac43a3889f1062122421e8861076e1bcc7254dafa4ca36bc72c5265a89e3964718c4851cd9374e1b388030f4136be2368e509b57075c0e481789b3b15142a18da5256a38b2689cd1306f9366e2ca82a728d600346c84d63814604349d24d37808234da692c385238d051e08d8467028d33be2398666833f16ac2d885af1b3633bca48819f1a4a36720cfc5b10b5e067c6b182a71b3936a60eb81c902fd366e2d785b1033e075c2a1871b0a8a36746d48daf1b56356c6b1829b1a4a4ad416d91a71b3536ae03894969a4b067c14c85af0b6235546ad8d251ac60a6c9018dd29b53067c1548d629b4f150c2a2839d06f51dee3b0877a9b43010408d92649a9b1fcc680c87b0bf1067e2d785b11a0236a46a68d551a4a38c46d38da108c2118c2328dab033e51546d74da18b6216bc7188da71b3a35346b18d5b1aaa34940268d011b5215842b4853f0a8208e40cf94b11b4253146d794cb111a225441187a30412001422584e9291a36aaa62c1d70392169c8e39255812e05fa11cc045072608e2718cd4d28ae356a6a6c1d70392340409a817a9a033534a4b8d009b4f150c2a28da7256a38c2680cd010b6216bc92a8d551ab634946d6c125056a466a680c5b10b5e36746a68cef24aa50c42b085ab1b5e531c6aa8d251ac600dca4c8209298a1e843cf8dad0ece21f4a288d012996067c2378e30a98f3534a4bc1352501353692a94310b5e1dac71881731a9a531ca64811b0ac2051c3be87f5292e067c6ba8348a99715842b48d76a92f0e8c386871b2852525aa63c5af0b6211c4239819f285236ba92ad2551a9a531ca64c0411ac5531e92a8d4d0e3616bc38692810ed6374c04b8d631a4e4a7435d944f285238c4238819ea4ab16c42d785610b56358c0b98cef006e08243d087671c5a34062a1854506f649541c2805500f933be2a185451a024ad467754c5870a16bc2b082090f421fdca62819f073a38b2a62c5610a8215141a383df07c649146d04d9d8a8615146f892b51b39)) (q (ReplayFast.packedGroup 6 0x440e876910307124382aa6c3810861552e2bf85850c4555263958322aa8b0cdcaa255478b6e0e0aaa2c3392a1e550e0758430aa831ca43958c70aa7f166c6c8553d80d2548a9f4cedd22920e448ba4d9d9b3a4fa2647c5150a3e323aa9dcedd22460e5c8ba55078b6e0dea9f5c56f27d50596a838164980b0b9460255278e561cbc6505525aa4a549c26184bd18852e0e26584c1170554e626584c118894fae2b8862280df1c8438f871900de12d419d93eaaa1f15f4a8755238e421c4c38f870b2a4554de2f183d8aa6b1c8438f95338142027c0ee5531809e03228fac7210e3e1f14a7c91f4aa5f04b417b828e9ef719fc1b08f7b093954b62f28234a75b09fc9d6552b87520ebc26c8382aa5302ac0ee5527989a12ec633552598da31142648c5eaa4749ec10f5517a362545c0175297898e4a5aa4bc013003a03424e7c203040a273ca4b8998aa4300741bf52698a6e49a46af54efa9de15323e2c5e504650abe0c3865f02820abc3e281a28fbb07940c394d10fba0bbaa8fc5211ec154761b08551277a4cfaa8dc09102b61d6aa8cc177029605349ff5517829605daa8ac44f0cb1544e1728e26a96b15ec2c086228e0b14f494e86c70e091e3ea5a878eaa23180437b550f8b06188a930c18724c12106100820505ad1c164208704aa1b176c3024d2d8c3a34b2a85c01b00520342a84c65f028202ec7805481a9024d345d9550786760cdc2565505840a0cec32b858a85130a2416c550385124cd20b2c16509655406325867aa9ff10ec8a354fd8026087a9e8c4e127894dde0f28a4ca52f1ca432f851d27a1465e297850a913307ac8cb47c78d024ddc13f9297113206c43e382c897d32fa42a554fb887214327f1c4b31fc612b2a7cc0a7046953de93b850ca9eb45d48918389229153ce94e8819258953c606094d2a9df2154060878529a553b687c90eb071243729e8d3d10a910fe619f83f89f1714e47c554eb8e521542a74d0a9072e424aa73c16705b953960fa937ca773055424d500f8e161c6435d4f8b86224ee20d3c1a70a9d36966d28f8b201e41722b6c56d20963e34a71c2a520112fa691d8be8a9c30c0c14b82b8a9bf3da43548f6ca9bb3a347b483971e8d403e15282ad201d536e1828309052953664019232a23b145c1d9911c9b8f371c8234fe382c211727e2cfb91f8a0e247f1509da13a0e248494dc79b8e409aa6bc0c10a42534aa6ac7610e95534e0f292e8a5df142c282818f24ed465e29092ef232d534639685509f231cb42a44f8b9b4a3e426d5cdab1f15533e296850aa99b4ad41d442cb8f920b2a7bdc1b908493b467bd8ed0a8073a948138397208d01dea018076a99716bc6ec54c9808a0d2a03dc05d00f6354aa63c16705b5531677191810722453a919c5b52465524686e8ebf071643aa0d7c12d292106b69b4845c835706ac0d781aca97f061ca5bc1410f1952d63e482c894fb29f41708a6aa07b336463282e31819401e20483569f1740f47c582a5200d52c605080c8a95f1ca494b54ad8a5e1bdaa4ed043204e0e547525497832a0c02a3bd24901013ba67529477204d3b467748ed11d95525603584a50701524617b82948f8b1f143c3547d802651f2a46d04b053e4022401c7a910064822408c1eb1021520626a93b0a8ef0e2c81a5473806a3a8aa31c2fb046d505e092829290231cc4408919680f71ecc03d51938d52464a934c6c724d1504601280c8a52f132c94b8550a813084c16d53b384264c729bbc6810d654dce44d888284c30984311535f82520a4a9a6c06306fd4d269a68346a683164ca0452c1a89e4b02725c68f1c9535de2c88d7699cf144467342398b2608e2708c2a31c21349e0208d2699d718346754d038b26340a6c8c2a71b21468e03491a2a663079c99851d58982475273bc47b1ced357e0f28d5e9a5707a46954cf58a2a33d2999c10d278d11060208440a62300fca40489f88da227a09dc59302751b0e18b86c2a5cf00fca3b4d39862634e2962c0e326bd4a760c59340a517079c9164fc98b423f226cec1631b394996291949c9c7b011471e524d8d1e505a8ffc4d5282143262979310976707c45d948a3865a228a7f5c0eb24793f2602283469f4f16bc2d890709c77164c71d4fa1809e0ffc9734ec7872a11f41a44e778b3a0e541a44e6f89ea0f6a725c5890b0e0594017837509653876090814e9c330f1c07784309c0b01242d3839f238d380e2c98e1c9c031a5c9d942c98d020b226ffc2a705563ab26f5c06b06f937962f183dc9bbf16dc1bf4dcb80ce07726cec21905b5108606e84209b27372c6c98d9d0722449a6c9cd931d91372e6e58d931d8d372e6ce91129b8f0e2481a4db79d1a3b8c1208ea49b5f04641b4456d8ada0a8415690d48adb15b47ec4dab9b560a8c1508fc89b573e8415690c89b4b369486c82ad1f4d369615182a11fd536761cb838b2299364e77083891d9d36369ad82949b0b151407581dc9af3080419b85bf2469357e28a854c9a83212c41342af84fe0aba697c60b01ba1fa43f38775103e221499981069a5b18642c54d2b81b64f249664d1d83ca1cc49bb48ad8e6222b268cc0dd0c1610923a2c1f50e8a156a687c0ad09fa0f6a682c0a3046d33f639986b89063119c23f847d1062389267ac18917d1339e25c88a726f2152a5f4c1e5035125be22c857328e5) (q (ReplayFast.packedGroup 6 0x183c99f4e77807239daa63c03710894936348950299331a5ca634c9782c24932221c3330885107629e841c80f300cc03c4c8d991a325c64f84b9193130de61b94d0ab0f1bc415c51f3847e422a1a1c5f923e60d0a992cf3920b7422c11d90189c930fbc79c4cb19c9232c27fac0e301824f4a64bcc8d098e325a646cc91192a13046464f7f9ffa4c947b5823b20913c867908241047e3fd2790cf21047a3c22755d05b1d563dfaac1d58322260e348934ddf80c6377aac1c38707264532abfcf6522b60f94891557986da3802ab7cc63162a1454630484b8a2a311a3f9c52510961fcaaabc3e11eb9555628d8521199d55160568501032d34362d080451a193d262398f489eef010c0228f8c9e4f3c9c7bb5021a0423a7aa49d16d228e0e4476d53259ffa42aa95bd2ef0892009493b92b6a5b71cb4a498f90a11f1cb496d862a9117222ca3842618b720982846d01f047a4232810cff3047e3c1a7fecffd047a4c927fecf0d047e3fe279fc595072201749034e9fa0423cfc11d908e9d0b3a7c7424f279e4e3ff411f8f10a16308fc1208ff89d3f08fc1208e9e9eef42c47bb823b20a93a3e44593009d133a241c48e8e9117222c96c553da56e1122a8cc5a52a193ec68d892a09f5f167482e4fab9f563ec42378faeaa1f102437b4d35823634d2a7dc5990b26416a89fc5950b36168489f5101a0920f8c81f50dfa1be121c2389100a1bf43a423990dea9d318f43344c97897a325aa3bc6790ce24a6a85ad0dd1d7e0e5c87c4eb7a9d23aca037c09100dd3a16742823d1d053aae11d90b49d233a4475b8eaa80df09ac037822303da55540bf4f27847a3c9a903c037240e08229f5d1b102fd4226443803928ed40561c0806b02fd01beab6806e9d3318ec33147d98cae555a037c09100dd1c7e0208e98848f166c104406f84ee09ac123934f00de1c7c0a5814d044655bc100871f02d61c642729015096a0cec3ec501584020cdc3ec471f83da070c0bb406f83da09dc1358247269e01bc39087130e3e1c2c062810b018e551480a817703ba052c1118201005e01b484483a908120adc37b50898e32139425a908924a214bc280840ea4a30c1c0cb508987fe471c21893eaa02b056ca9e4eb19d6208f47504c53a11208f480a4c398cf216a2123d56d048d30de3969466960b07945f4424784ee09ac123950f2a96024458287d8983b136491b4b0584d602440f694fa9067145465347d983da04440e19518848f09dc135806f0e261c2cabf81ed0122091c37b86790ce20adcac0930f2a8a55c4696424784d601bcabf83070f8a02440f680eb04ee09cc38986070a1e494498780b30a66560c06880252a6a0284052815d02b610c4286835f087249dc8f48c37048e12dc1d74247848e314c5888c5703ca20ca123cb05048e07943ec8c1c848f31c42fb8246960b2c1456a8b1d0bee089c8554c37986e12dc0be8135187255e459b8b3b2afb131c5984c3983561e143f1930327aa30e2abccb692af130de9438c372af255f261bd28718721cbc9818e0b0fca061c41a8c3725ca30ea61ccce318721cacac2c1871c15560e0a681772aaa088a60ecc1d18e955e656f8b552af22c32928d57f01224942aa6c4e524cd49460f680eb24a2525caa680d1029a5602aa6c61d2a6a02940ae954cab0305dc0be815d09c955fe30e861901d61c2c0f9855d0a5a02449288bb325be489ca4b954c95ef4434120901e8fb31cb457b47b98fb21ee49ac4c1daa823072abed287166d55ee9b48458aaf317dc3d855718032009c0684af78bee2bdaa78c22726b153bea6885c528cd3f762e2862c9f773f742378fbaa8e31cbc19152d98e5e18aa62ad2d90c51307e1c58f58848f2dec5fd8c1f18d2089c0aa8685048d01be38c85db18aa180c13582772a8a0244a3881ed269e55b4183953d02ee05fcab8814b029a139403793ff8402088a037c5db0e421c4c38f93ff02220774202840d018a065c282849f089e01bc2dc858a98ab09dc13585db0c0a4fac0f6809129f6494260ecc55163a3074a778c20848f091c24e4c518e5a2bda60ecc550a422c72419c7290a9a215c42a88350f0a4b946288b1729e23072123c8330f5e091aabbc8350f0d55d60f595738e62154490e93d4aae3024438c85db04d609dcaa2860328e207b439087130e3e0c1ca9e817702fe052c0a684d92ade102c202840d018a042c1d481dd0b6e065c31192ef06e21624a8b556f83da551498781112a964ffaa9ec0912a7a088aab6c70b0e320ed2ab5c5b11bb155a64459300a8e351bc42081c3018a031c8d9546f908251c2144c84102ce531c144946e8387070c0e98110a9f7088caaa81772a6a0534068423988f608e2972c67f09310e9e19b8335074d45961f290f0a23f060ca7d4f4583d24b92452cf4522ca22941f983ef223d4b9605d852125c9559e2988418aacb0ecc7ae5563a42a3912ab0c05f04214a36946858aa7c3145c38248a191424f82aafc4d502f5557687c86a721f9556e87a91790d5245d2aacc1eb0aa1544e28f9512a5871c8438f953d2586087a44cc73111314e8e26c93a2aaaf04c422e4ee98a5a1bda543cee9055229f6895915107163b92533ca6714fa2a72533ca8705ca0b8c5334a87950e29eaaaac15b2a79554e0e0855c84a7038c12955518712354a5f4c18717d1553e7c7803d1df5) (ReplayFast.packedGroup 6 0xc6c07680ad03b95a662dd868b0705599eb338f68ad2f1a2c2584d17880a345a229c33706e6058425884530b155a562c985b126915a4e80f86a720455a4639b85310aad456e8ad83e51ec90f4e1e987aaa9871684a61435186ae0d441aa568f82ba1a2c26d84b0a77b037425f92e3277a572ab46c1e50a2a153ab45c5f70a42423aa75c1e929d5368e31e829f1b45539e34b94e6a7370e5c9cd8e3aad1307bc8f247c78b8a1f1ab43c5b11a0d5a162df91f1043d13ee2f384fb07b55a0e05785eb04695a06af0845cacff13f4299567d89ea1172b3dc4e3213149560f8815b24a959e6346931ca633079c05c9318a5fb4bf4081559b8cfe130cacd5563aac647c2b3bc0c91efd59d624092e6a6a71fa440f860b01ba4d4c06e87e90fce1dd444281052ba602cc2f78414a6c3150c9b04843a6b60a5a40ec52324c113ce0608e0a83670ecc363818b253a13cc42181b3103a108a177c18705dd4af631d811b257957e617b8296ab8717dc96c4109809257e2081c10303660422359c7270fca1f9c44d88852b861aca3e3c4cb0e5a1f1a9bcc0dd283113ce2a7937909e54ea61e1852f0c2a4ea262acc55259906b607a95e1035959ce394854eaa5308c40539528ace3183439694672b9559be39693652b954d560f09354a1bf13dc22b4faba1be3eaab36c7d91c8959ae1d19398938727144e1802eacd3088464c55f1823e57c2952d2a5207d599e89383f12301459679c916521b956fe20895bf08313ebe2c98faeaccb0fc482455b1840656c2143c28705a9598e26f9099812e05f27a8cf21213240bc11d8f50acc307540e3817e9b4716c415e85cb10d61e943df8211001a0a0a6bacd751cc1363e2cf8d8f1b45597e08d8473089718ec225565d87fe013c065565b83e205eab2cd5cb243a51c2278c51909e1595e06d8792acab0c6c30f8722aca70adc0bd52f783ca4bdab28c7370a5a155ab27c52d0ff9593629783caac8b064cb225611808e5842b25c7350c6959262969274a4431a2c26b9220ac6b58d41d256478b4e0d52ae8c70b0e1257429d1c36d27461c642175635ac6a4772b22c18f005d590e1e4852f0bfa103a2afc1f10abd58fe39b963eac830dbc30e8434ac7f07c43a6563d885e10c438c81d30969554e366850ca99f1c4438386baa73f10bc2188713273d4cee0ca933a8da71cdc2969553299d1b4636886d30b15544639a9510ac7703ac21a563980a2471a968c59d25a158de24f84f51cde160422b563580960eb2b19c73d0aad58c62ee85df0a0932f63538cbcac5f00fcb018809068d58b63188722905720ac449545d874251722ecc53d0a7202742ec83c0ac5714f429c853b0a6e336c1b68cbeac53581cafe9614ac4f1854b12c73b0c69588e39d96218d161ae2b0fc7a10ece01fab0ec39f06ad586e8f783c0ac3302949975617855a531ab01c53d0a72580ab0ac5390a6e1492968c46f06924b44b09c5390a7618ec2224d418a7214ec31d846b2c26350422256138a7214dc2358524ac230294017560f814247b2b06c01f24ed582e29c853b08de18ec44892d10889582641e8800ac0f14f429c85d30771517e29e853b28bd581641e84ceac07026c1dd5601a5a257fa293c1a10a4d57fe29c853b0236111aafed1df109157ee20580ce9a4b014469255f9824e00ba946c335069a4a32afbc741244557d602e8364abe701442d283fd23b957c632282828eb71ab41cc85ce8107020c3ad558d8ba60efa3b1c60b0a3e1d8a9c1c4db0101497ea68938309391e3e30a925f27ad045e071958c822b045c08a81190f1d57be2968896abdb19b43398d2cabd70c64346872286a702bc1a955e580da5792af4c1f10ab1579e34586baa33b006401380cc9eaf467410f4f4b9e963d5c1c48f74abcb16fc1bf53c385fa4f0aaf1d35b05215786329864f0e45577e32486470e4522860f3872b11420c8aaeec6cf06014b560f093aa9bfb038c96a4dfb9bfa37ec0ee55db8d121a1c2c555d986be4f72aebc5e11a09575639d92b90d0e19b435d55d38c1618aaae7c1e72b9d4dce9b98fdcaba30db491081d30869573e9fe8106ab9b1a349d955af84f603d431095aeab971cb49f955c987a210daae3c7330ded57161b693dc8d5f1c9c9f9885710b2226c44286af2b871c043164cfd8cda33f2ae0c4a900d60e02040c68b096501fe040800100fd56fe2ef83dcab7b0deca8395bb8b761c8aadcc415082256de2d291c6ab6b130c7bd55b38e7a13842ad55b18402099aad7c43324e6099aad6c1e71d1d56ae2b791c6ab53019c1be55a78c1a3f72ad2c1e70649568e0f3872f1a5e0c927eec7271fb95686113958eab1b183c9ae958d04a13dee30587270b8a18b44418889106a3deaacfd3fd0209562e19a83371b2546feac58fd4a2a7010410491bf02853f0e7e19153090644527bdc81f1ef556762b79595ab2a10baacdc5c50d6556663058e8ea6334c64084559786f656561c080670f55564e0288356a9df1c9ca7755919c6e08840bb558fa6b24d74ac6c81f0f75003e0078e60a65307c4270873d0e990c863979329064136862d084711b411d8e39687629edf120c2388f6eab173ed41c48fc0ab13147c2888b18aa8343741c990f89d8f00d47634db1806a36c28d1c1292345475628891d484c3179413054fb8b4253eaa81c7272a81533e36694cea67f))))) (q (q (q (ReplayFast.packedGroup 6 0x14c48d043a78a7614e422642ed866a0ce4abf4207866a0cdc7688337040e0a641768edd208645242d08d0d07be00a400d833900ba481c07c83a691631dd494543a7819a456a190ce0d1c750bb619a820721c20cd481483351d960cdc88b805d280e05f415b9138840f0e9c19a833712ce0bb488b8ecb205200dc458820721c20c8417291ab226922c619a89670b0e00b414990c50542272c7dc42ed874e0cd419d82ed139641344f14321874e22e4011827504e6275446942ed874e0bb44b389cd0642433414d82a30b4200a400d833721da441c02e89c913d61bc488285f7048222c479d80f90191272619b833b1c8a279413a82770046234c45089f10d1a4f12190c3a7139a259c190826d04ea09dc49d88d31392276430796d313c1272613a802304ee234c0f393d5063e27a44e482e505a24f444f849d981b6008c3f487e10eea4904127823b25150c861d389cd12ce27ac4ec8437117209ac10989e111a627249bc860b04820c824ecc3a7139a2754a8d88d293ab03e490c827a93a3494c4f449cd8b0e00b414990cd0b0e00b4149898712ce0ce419d82a104fe267c4e58fa51f9a3f6c27486f31fc1272e016801b029d0bb67538ec106763b9c1d389670b0e00b419b829b1d7a0a4c14a8e4505da27944cf843b13c5272616f82e5130e59e44f849c588de530a4e0c60d0c1625fe49f843713e924de306860b142a10dc4ae4907a3f60d22468c7110e0e1af22bec5b52ac113be0f384ef020e035489944ef8fda487c4a144258192104a211c2750045024e1398023920e108c4e289d913aa024c19b88d10672550c4e488b9126e038c30794ef0a6e0c4c2c3802d00460cd42be833b03ca14842a58853102e1094962836113a2273499d899b1c8a0a5c4e58183043e25fc19f875920de0b0c861442393b22754049833711a20ce4aa189c9117224dc071860f29de14dc1898335067646344e089d1120e14540f2854b10a6205c3ac8425084605441b089cd096a19f434589db0e52219427780911db60e2c89049c1a31a27440c489068127008c4e088d117e20cd42be80932a5546362978c5097e30cdc19c954293b3234439b89d91382137c9fc49d9ad9e2744468934f138a0cdc19c83852a8627244e583b317e1234645c827b005a008c014833500360ce446889c30c02104c00d80290191234646896d493370ce419d955291a327644ea88d103d222e449b8339067602f491696bd0eda089c40b899b258a46324ecc3df2da627644e456d783d20412b6ad6d313914f260f493c90a9d279e0ae89e6ada70cdc19c96beada302541d44bf1938a0cd419c8bf113815b3e2968c50917309ac45c56cd8c0a48c24f3c33706761354257499f86720cec4cf933b13cd4b4e9698cf4ad97264c7228a2cad9339144c448e39192391447156c78e52152426584c111a647fc4715467a8ce1522b62d6c5147e1cb452156c58e4e1ca451e56c387c6457245cc269117156ce47f8e45122d403682c900d053e4072628c339067640ca42ec60b18a1206698b881910b953be26289ca917309b445c4f7b80520cd400d8339019210424ecc9c511a200a400d83390da6241c06589d10176559245cc8b9138a3dec4e089d9067e272a7bdcf7b26130cd419b809709be0eaa4ecc9c513b215d42c183350c0a17dc8944f7b9172271446884371392276419a89d50e5a3dec2fb93089ef723440f4860b13823dec4ed921d899653ba7bdc8d113824ef44e6833b2d1d22e64ec84371392234419a8337243a01c47bd88b91b26270245cc0711172138c1d348b9870a275439681e90c1622e419589db23fe273433f84c10aa24efc42b885310b220d440b87731a324fd402e809b006601f43af89cb0e8e054c21f849aa3ff0cdc19d815d09b212ba7bdc0711ef6137c1d34f7b886e27244ec89c103e20cdc39b85310ab647fcad984b7139a3dec4ed521d93b24874396872713aa276cb60c5312d7707c4ad9569189ba5a4290ec8d113b210dc4e4860b01ba0cd419c921d13aa5b0c29881070eea2224b5d862aa43b48744e880dd2d815b0e0f08906ad8307a4083877310b24b3428889caa43b0ce419d86cd120e1414287852f0a5a27144ea80bb236d10de3108436a31b4cec4e84437866e0ce407a8436a30f05cc35f5133866e0ce430a8436a23b461c899846f2319446619d84c5099212ec51f968f1459445639893f7243a56927e1c33506763f0c19f91152232282c5048517087644ba88cc33f066a0ce41b0911d1455445619a83370676446488a846d1f653f0e19a8337067627f44fa89fb08760d847e156bf8c2a10bab5ed3f5268a4d628f5c0f523d55aee2f7840ead7326347228a16a42b09b411a4497892e485409687fcad03132c2628c668dd319ec2b644ff8e4613fcb4046dd8dd21b7439146778cee1afab5bc15b05b616ec34b945aad6b061c29080c125ed5ace28f92f69fa3448c8bc84871fa15ac60f28515034d5abe7ec847122e15ab628985210a3a2d0ab55c5bb0d16516ab54c41b07795a5e30a8dde99ff0cdc1b98cff2d2d3f9e2ed85dd0e453e967f38f8f05463e92b53c7330d815a961f190f0a09b40a482684711f1d5a8e153847d29855a86325845ca27f1c6438586c087a703bc1e9502fa27e53ec817858f20595a7e33686730b155a7682986a920ad464e8c9918ead37) (ReplayFast.packedGroup 6 0x25b447346a1866a0ce43008531081d06ce47986a10366286c51a872913aa0cd419c883f13fa1804209840f0166246c287818725ed20fe39489d50a3a20fc47381e9108e15444a8885f11721facad2483f84f22da401141b383661a84433883f0845211e0f494eb017a4dea41fc8db13aa4abc429883f11ee4a74b69884691ef236c47989d5066e0cec4fc91d513f63914497898891b7144428989f8908f23cc4ea8a0723aa25720d9c8670d4227fc46d88f30e56288c28b96d3141e4a740d988470c1e1fac4aa95a51da1236e4ff8a230a2e22e44aa96d329e6283a433c6a111e6219c300818b066a0ce420784130a1e247c05988db0e56382a46dc339066a180420980290036008c13c80c890cf180447989d5066a0ce443389151abe145442a8785082602cca6948678a2223cc8ea87292da61b1c29c830f13aa0cdc19d88671456244448b8e4511fe24bc45c88f70c1e2194429854890cf275443392ab1171219e28881e513aa23cc6af88550f0a49848ea96d3126e219c184892a90cf23cc394830f13aa219c4c5860f24d20c244b0486793aa1ca4187868124d2183c184896a8d4323cc19b833906765b143508a27147a28dc8ea8511145e39144cb886711b622e44ac860f2c7a284a46dc9d5125d219e19b833b23aa28bc72289970d020c3c4ea926912451a86b6289d50d42286c51a8867141610dc5f889511f72239a433c8672482182c46d89d52ab2217c3f581eb0649236e45c895101c64bfa433c9d510a64a5448d46a1ad8a0c3c4798337067614e436386a11f4a288c4f188690fbe219c4c98e45145a10ec46d48678a725b144f188f31f4a21a441b8a2313aa1e44516894323fe288cb6288f3066a27a42e2886708de449a4a1c53913c63e9443487df11b713c448f479188764ee2350d6c511e62754350879117e2236c305860d140e250c8ea8511117225764c5892f85c6389a46dd6c511e60cdc19d88db125e253633f86812d7124be18789d524d2245246dd6c50d421e443638539061e23cc4ea833706764754288854910a6219434088db0b8a238c4c38e4513c9238e19a83372da1236e4ea94668f231b1c29c830f11e6237c8ea851111c61a043c8886510a65b1a3c8c60b0c1a236c21b88c08d43062c3638539061e23cc4ea81e92b96214c350867f19ce1e42350c9d52b96214c29c88f3066e0cec3508a171c8a2634340879190ca182c3068ebd140d1a864ea95cb10a614e428887910d421a04432860b0c1a282421b894c8d432754ae5885303d226ec43294690d4259647dc88b9125d1e464ea95cb10be214c0f48337067625744dd88650cfa12d40a8879101b603744c849bb8c1618344c8c98b086e24ba4aec9d52b96214c0f4868110ca182c306895d11720b8cb2c495d866e0ce419d963d128524de9558022924f0cdc19d867f0d0226420d9c9270a2606ca493c30f11e63e949f08a2291e723cc49b8a0513e228fc19b8339137614cc51c89271fd64fec50a4927924e26ec51c818912ba27c451f81e5145224dc502851d14865b1492c8f6110be05043f58a7b06124c0c01149bb86720cec99d89bb12ba27c451f892703ca28a449b8a050a3a27545f4495d924e24dc0608a0491e723cc4f88a3f126e2814514851d13aa07a42a588590ee602f4916895d086e4fd450a474f8e9e3bb249bc9f1147e28a419a8339218a290cb62918d147214448708859110a43b44ae893711e634ac7f0941a926f43b44ae90e110b222144299241231a28e48628a43126e27c4b628a3f13aa2fc450a862b26b208fc9f38926a1db431452190e110be1fac45c9303124d43864f88a3f1452463451c8511218a5b144ea8548a18b46348624fe18bde3f82862ca39124e06244f88a3f03ca28a428889d521c229ec0a090c50f0a21542a550e193e228fc514851113aa0c2475350c58c020cd419c81a51fc302cc209436186c2451a4f8ca2900520cd400d833906763f848628a05124e27c447980cb017648c47b18f470dde28c62378f6c93e35b3c51c8737218a28145148335066e0ce419d954327f228541d9911b22b20cfc21d89f109a228c2862c5311fc30cd419c8fe1209b1044014801b269e03227f0ca290052006c50287372d9e4c3451c8927019623cc28b80bb1ecd3f6e4ea89231f7223da6afc7291abd3f3606e80db122210dc47b4fb983d259ba4c3c9870b8a265a4b0c337067619fc34089609c1b183ca8e48679f4a38344ea89e30b8a219a7d2c337067619fc34096ca93170cdc19d898b1c8a2822471c3370676238a497c337067624bc722894c94570cdc19d867f0d0256ca4c8ca2b1c8a2642753d2870045276e06e932c93ab276c25b8335066e27541d28ea713d138361868313117225524eac9d5097e12e47064ee786c24cfa765c72f0c593a9e88c8a2293c7182c3068a0f086e25524edc4b713b6278a4bfc0dd01b625fa4f1c9d513c612ec2618ea693c7278c25e932913e1275625b89d51d953b4613888ea9d973b2c5168a17096e276c4f284c9265228c2765ca17096e13144ed89e49d831e143f193d49c1b38344f14ebd886e2522753d3291451383625b89db866a0cdc1d249d9a046424411d8f4093ab0cdc19d8e4692db02e4705496192c239144b649cb856e272a4e6c68d05ad272615e95f10f82470c2be49678236454a226d6cf13ce)) (q (ReplayFast.packedGroup 6 0xce600d8029019a1532049c33718a209e400d80f90052033404985750b060cd419c833b00e205ccb478423114a181401180b513aa5b4c88a8fc31445108e01181e713aa27fc4bf929327ed0cde04984e101f202d404989d500520cd400d8337019258cc298842301723d2a211c9d5066a0cdc48680bd1e950d8601189d50e5e108c0f38361086e1fa43ba8587040e01c408393191f99161e2708092886f008c39795a486c3008c0f389d52ae60d82212c029066a006c19c842486c303e431285750052160c19a801b06720d844ff80cd2d990d8607c8625231a28d4049833b2d1e28b4011831d016a0cdc511843b04f610dc1b08a0e88471ee4016c02d11d6024413cd58b016900b601189d52ae9008e0498587005a22e40118273084609e446087b911d6536c95888c9061223144ea8305119a22f4113827f0fb9108e01188b904e6108c4778a270f7228f40f489d5060a26dc7ed80b90a3e2fa213cc423004622e43dc827313aa09e47dc81e92b9621543c28949060a0c24499892b1fb61f3e28f92608f734ca40494279917209e43e740b5816a238c05a809304e6008c4ea8091040e1384aba89e8816b024c05a88d30f7213844f487df13aa22e4011893b04ea3ee44f547df81261ee427089e913aa445446947b98f72275446988b9004624ec13a89eb1f7227423dcc9d5040e01c404987b9265227a23dcc8d303ce275439885510f7221644f08773086e1fb449d47cf936623ac4aa8a3d26aa247a1dac73307691ee606e8d9e8e0b3a14748448b8f9e1e6a226c73f0e7609ea13cc305004509c632f82e5114102de245882f0f69024e04980b5866a0cdca5c4093816e09c4484809304ee27aa049c9d511e609e44f480b5133e357c42f87eb2606024a138c0b7066a0cdc0488d92816f09c413c891f016a240c48a80b7121a463448d851113aa0c14753427184f202dc05a88f300520cd400d8339067611344d189f913fe09c446b80cb2676146439481890a6602e47a68f6f1ec113ce182827a889b3dec014833500360ce406486f5082509e64f380b7066e0cec41f89fb04f211344fa930906c2277a226c83f016e09e4b698a03089a4c244ef444d91e60cec2e2916c84f302dc4fc919f04e302dc05a83390676268c99d89fc816f09c405b833506720cec88d915904f211c48b189cb1f9509e619a83390676446c237915884e309c4b678271016e09e422687b90e0a1bbc1d984f312351c1638296d3122202dc3dc86ef09e7030427947b9866a0ce49184279a7261c12138c0b704f2143c628827084f302d419c833b04f24cec4d9833b06724cec05a890303ca266c0c188f30e5227542a488550f0a0cec19c933b120603040d442798e0a5b4c1ef87b904f214cc05a89a7016e23cc2c3802d0aea0cd400d833b060e19ec4b5865f029e4a4213cc8f3016e02d41d989af124e0c14183802304f225ca3dcca350766283a382c44d07be15362ba8583066a0ce4b6644f3866a0cec278444d87be542a195c7370ab909e6172929684e3147428b8a34816f23cc05b8a270e4e02d44d4891506760ce499d8a1b060a06cc01140b791e602dc395833b067202d44d4933b143624540d9c1890a3613ca05bc0b513520cec19c933b14360f7c011827911be02dc48a80bb2da6559450340b78052006c06640b5816e02d40d98c510a1e266c0c1918d2d9e275413b82732d8a008c7059287018227fa05bc0b503663144287918d2d9e09dc486891f12462fc4488860b13aa17dc96d40b583663144287918d2d9e23cc4ea8271123e243448a88bd0e5207a42a6885f0fd6113449180b511e60cd419f85c5224d02d613881b3121222f47e696cf123e07a44ea88f30e523144287854d10b21dcc429918d121a14dc45a899b03060c3c19591ff122e1d64083810500b202d405b81530d43535403e444d9456113447d929705ca108a226c72906125694011427183664634628850f2d9e23cc4ea8271089a27fc39481e5252a21543c2926112d20c2449b444d83665b3c479844d0e56108cb62444d889a008c0d98c510a1e266c0c196cf13aa25b4b5a88ea889b09c401481b3231a006c065899b03065b3c4798587005a15d4184867b029e113447594b71189113618489d52a125ad44bb42718366266c0c1918d2d9e23cc51189f911be1ca47a241b383661cdc93a81b3107e1a840c586c711e6143c226870514065b4c4fa8271127e089c3dc82f284e320fc48688b904e21cac4b688d68e0b06cc41f83350672542c37a9230889b143c0d9883f0d4223cc19b83390e4e11343ef87050c0e182c2178a068fbf23cc19b833b12991c164fc86c70a720c3c014833500360cdc19c886910ca1c143ef887f140e4c7c21b95431292032c914941a889b23cc393850f036620fc35086c70a720c3c19b8339067611344868a2b108e21a438287df1222229cb1e8916908f0cdc19c86070c1610bc488444d8c4a06cc41f86a111e615d42c183350672542cb66844c89e33d1c5188f62889b20fc3638539061e1134393833706762704434867f0d025b244fd444d8fbe113427846a1836600a419a801b067220fc4fe86a101a248c2350c6a1036620fc2ba85830c0920fe19a83390a624132350ca1b036623cc19a83391236061c35089fd2a16148c06092310de23db432f897306121bd401194130e56) (q (ReplayFast.packedGroup 6 0xf642ae88970da6077c0e08301076627cc46a890b1386268407180b927a50ece11583b3117623644658ff5119d0ece1158203017a3c9411389a513320ecc4d64989870e3d624c3c3b12b1d25fe49c817892f701ac6e5497781724cb2383c70727010ece06e81e7017a2f4c1d981050df64d8c3b6497381e600ba256c4ad1c021a3c14942538c1e094a4b5c0a101a1200e0f2968a8b9f200c2be45cd8b9e15842e645b78b6e56ea00dc01b2d3d042600d810892d3006cb0846d180361b424b0c01b2c89257600d95d492b7006caed4959803657b24abc01b27d5255600d8fb092a7006ca3b4951803651ba144c01b0511253e00d8d9c929b006ca8b494b803634b24a4c01b2435186e00d861a928f006c95c494380364a6a4a0c01b24ad060600d8180927f006c906493d803648d249dc01b236524e600d91b0805f006c017458b8036162a329c5c5281d13deae892de88bf194c27b845e926f1304aba4935a3ba0eaa499c5151a3924c610190208f9f07943e7433988ee0ce2497c60d1d9524b6036968492571c9cacd492987ca58ba493c1eb2cb1248e2ca8cfa92070964481491f8ca6437a48dc4df24a9245e09695f8922b1b348cb49138b3a59d2488c5a11f5d24362ca8440810705640414909814a5972143c15f050d103620680ce8c331a1c67e43d38c320f4a078c01b049608ac07842af85c20aba0d3c1e5034d240e2f291f491ff12fc70648fb8c964b0247bc5232aa923d62dc92c291e708ac113896291df1cc499848eb83164e9a473c45d1ff503ae07587aa91c702f42fb924a81271cb404948df805600640a748dba7aa490c12848d79332061c48248d383ca4962466c22b1193092c13d48c58c1a1cb49b7925a918309dc50048bf92f626e445ec2050402273245cc9010172232a453c20504024a62433c15d27051d46396860b248e4fd2115c7510456219c1358269119e09b447686d511b2182c0f580270406006445e486790ce1d4411586d504da09a44eb89c701f2009c101801911720374305872d25aa2412433c7510456229c0f486d501f2009c101801910ce0354ad88607117b3a3c45cc0c91ff9219e0f4873116d24f54ab984b710ce506445bc0b9121d229e453826d01ba1cc499680b9124122d625b817e914f1b541368a1090cf1fa440f87750a1e4de4ad1959926a6487c68c83f300e20d7c1d689dc8ea31d4411586d5141a09b451d826904d6274c47481e70c16080c9bc90b11d1d217e8be9045047a429a423d5dd061520fe39a938c905f0374ae74819a012406414e8f8c9027147c46e47eb902628cc3f5891c9027204c48c85111225204e28a851f14311fae28c8a1e840f079c39782068fbf079ca3847b98746088a3a8d2eb045609ac115919d04da147236ac0f50c4256c22bac3b3103108ae11586d52ae108ae36a822b0a3b16142bb86050f7108ae36a893d0aea24d4115895316d214744a3422b8daa24f413b88bf017a1d4445b820503ee080410187410fbe1bc437a8f0d1e4a3cc47b38f191eda157447a85230b3e18f415181c11ed219a4aee85b1111a24c411588608fbf1ee43a8c6d504ee467236ac6d50c021f7a36ac5750daa1fac49c8751117e4d3c40989528ea303e413d46d58aea1d444a9934f04f61d444a987eb0daa15dc00c8601238e559a3a8c7510aea55cc49a47eb91ea15d449a87eb270e254c95589468fd720bc2ba893511ea255c98187e7110a1b543dc85ef0fd62504987827a905f12dc9c88953105e251c26384b912b6588c4a5482fa722254c30087350daa15d401386f3082a251c26384b912b6252c33a863502ba488418582ed1bc9204e26289468fd7182c96c47df8daa1ee61018f7e8dab006401380c90aea24d49a789531d82006401380c9269e254c47a80b30da91e4639a92228ea315d449a81e311e91b5667a894f05da24c4a69851f128d1ade0f58e8e8b0f08042c1c097044515d610282010aea4a6449645758b060c14498827f0aea08140138203003209cc2c390131fe21bc4808823f01923c122c3c575040a009c10180190b0e0a9c36a86b70de2421c064823b1e6d1b561028027040608f41208f97274a3c7235bc205004e080c7d4908504764e9479a4587840a080c86090810de208f485f4583861224a22bac57512b60c144988205004e08041018019061224a494c892d05c209fc802908104763cbc13980c88aeb081418489290aea0ab4a714575861224a41828931040a00ac1008019029e59e4496827f1f0e0aa47ce42ed832a0bb22a6c72b2b9d04f609b813d0ea113be24f9314886f006c39d92ac884b1ad435b87228847159c6a643f9a62a5ada1b0c043023637bc1a4433b81964cbc023940a867311ec232912e866f11dc23a846122610cd60f281e303c22a62176c20504061b5418042798036074c07780f302fe04240bd42079a5e51c2066c59d069102d6113827f2101024e0f492dc805b208c44f40299d623b0a011c6850f21006e3dc802d13aa00a400d80f9066e024c1038071004603341768422804703e419b8361016a008c0f389d504f1024e19b802303ce0d844ea809304f355cc51e4093812603e405ac6010849024e19b80f90052006c06680930a1e09e40388423067202d4038802313aa00a42c1833504da08d4277876f0ee6204c42c93f7144602f419f8f2107f1) (ReplayFast.packedGroup 6 0x1dd46b988a889e702e41848307004e006406482c3076608ac06d802b04964f4c2f7879104f50b0e1d9822b01b60c4c10282010406235c48289990172089c1638d291e3a3c5c0df82c302a20b544be43b383ce078448242f3849e1becad242dd857e0b0c83142c78456089c3dd87db0583093c37f8bc483bf06fc1609080831717bc911409d8532062c13a830b0e6a1614013802b05da080c10295dd039a488c30a86010139066e7838f4105463cba0c5c8cd0316066c013801901920c1416e81df11720b1c78342dd840627620efc1df044e08aa122c6cd2959062e16e8205004e08041018019048a0aec4e682d705aa290438881cb0602062c45f4245833608ac102820309e609144ca827f044e0ecc1548ff0848b13cc0138019031703240c5819b0456089c179925b076617bc3da82a9048913ce115824b04f60b740c58577004e161400c80c905e617bc3028305137226d445c89012d8207844d8872d25b90bce102820305e60aa414f8f0509233fc411f901085e7066c1d982f304760e3e11f905e85e7066c10284911e6d0b760c5820505ba0b841c782a9053e0bcc4538f05017223f21c7c2dd05c2066c453899505c20804111838f012e17144c1449183360a6c1798f148767081410190870536400a1c7c20521b20a6c82e42f3804e006406442dd8336009c101801905ba03244ec42dd8456066c125827b03be089c0138019058e0324783830511710b1e0cd81df040a009c00c823b0546032479741df840a080c8408ff3054642420c5c22b06260814100820311da18340ef88f10e4e0b1c472853905ba231c16b82d50cfa1c440e5830111961b1c0c593ef17890b7616388e511da077c47887270456183412586811f1613cc46542c783be23c411582050402080c17688cb2532231c17080b483bf066c45e88c703be0bb4465827f0d7e12dc17688cb11da08ac27088e91176089c3ee41df91ca22ec0c488ed03361afc27088e911ba1cb40a096b083370a642c485770cf6066c0ef42c585c21f1a0efc6f10aee00642c381df238e1bcc0138019019210620fac0b91609077e8ce851c833700ac39d86f12445041e39e87ab085e07143a684dd09a60e0204ec3db0f5500ae11581df0c1a07d417980db013a00acad6941927aa1f84920823f24b502760f4872d0eed00ae0ef82f303364bb468c809d09ce07d417981e903be1cb429b822b0b1200ac1018fb926ca153c27584ed09d2041c1628241047e239a162c4b706be08ac3068313040a0804675862b26ce222433e84911a72054416382dd0966263a083c1e90456036c39685370c1a0c4c9fa87930eda4db4249924110ca094416385ce813b0bcc0ef819b1a324bb40fa81e90456036c396860d020e1eec444925b04a2506c31685b10b1e02741629459101e202c7dc9365109a21b41c6854f0a52131c2e542c587ce0fac695409d8456036c30687bb04a2346402f925b25da0274396888928360cc4115860d0e5a2224316858f0baa1eec12885370626081401381f70032200c11f823d01921e547828643058a21a20cdc22b138e0c1448793551349041e0f4822b01b61dd408288b703d2036c3ba8105020e1cb442d854f2b9614dc18992ed1a32026c1f4838f0766124c25c81bf033614a442491df2b1a516446243b381b618341d9887f2482496c128945923b648221d9c60d283618b4ac691db28750bce0fa822b11b20bcc4678305061222ec46588c3044e4d643dd878b0f9e2372179c8d903ea08ac0ef93d50fc249049ac83b3044e232a0fac22b0d8a077c0fa824b0c4a552c2c4802b05e60c541828739123a243c480853f11d6089c48c958f0d9a14b41d887230e8a1414250927685e708ac17981de8d8b07d445d42f38c4a23220fac22b0496077c312954b004e008407b86d30dd2236447488cb030e14fc115860d044e563c9ac873707621ed492087d70fc221fc17993030df21b1436388cf0c56239418a81f50bde14b428287230e8a1bdc25088fa8dd3077c36987eb1026009c00c80c90dd21ce4010857f070a0dfc18a81e10456036c12586252a9618342c480b926aa48b44d889a50eda1dd429f881711124b8c7ee89ab13721a2c26987230d9a3f8a409c22b26aa2662374c1e10456036c05c81050eda1dbc92087af24b61ba411389988dd318942bb8585061223cc37483df0c0a081410185f704923cd414d8e9e8dd30c24479822b044e26c44d0899d11be1ba23f5c22b01b61cbc4bb46e98b1208142bb96910dd11b4e0ef83b38c4a08ac12584f283bf08ac4c580db10260ecc0ef80270406006436987eb131a24143988bd312161804b3b498d83d208ac4c680b9245a1dcc3f393d513321b3c4e747eb845626c448e80b905da07849168a330ede06243c287eb035126360f4822b01724b4c916498b9026077c45d88e911960bb44728515060a2da446748139316077c11588bb11b223a40f28187044e4d643dd87b510b61f5c5e286f91026153a4c5c1df0456262c506891d044e078405c9359268a48b24c5c22b01b60ecc13a898b121e271c3988976931708ac11396bd26b202e492092fb12091b4e13a83b283bf077c1d9c8ed12420784508822b049602e4916876d24824d6411384f31369077e1018027003203247bf8027003203243a0822b040a00ac0108585040617bc36f86010dea)))) (q (q (ReplayFast.packedGroup 6 0x35b467c81db03ae14fc2a181c903a2353c3a28dfb0e9a13941c284ad1bda1d3c70486e98a6a398400786e9298d12b609d8e59291e12b23a7d4571bf20e1429a89c48e9b1a6c01b8535027639647308d55033e34c46ec948f072e37b23a2c1d7039222d2358c59d0d611c562bd867a8a8b150c2a28da7073a15bc68946b7806e4fb492486b68dd3481435bc0371b0514d66fb85350276396437986b71b2e0aac6a546b7854e0aa46b045358d6e14d409a82991aaa1ba41548d47240637a2374c1351aaa348c9018d688d6f04ec3798e588d630a946e6462ba3be208c3584585857a57c229ac29f0536365a257c48f083e4cf4a1542c78b420a9c163441f891e48221b0c59f054653a2163ce07299106fe2c98043069504ee29a81bf001e082c9e781bf001e082c38d81d705b60b1c09d8535083e14fc2a085432502356c04b84e50cea19b437482a7053a0b7cab78305052235a2163c41f0a7e150457f8c090a2a302a09dc4af1bda06fc0078e61083e0b1c1ef813b294633e209dce61095e37b42c9832d037e513c6fc8535001e07ec20f876b02e637c46ad83890276017c021811b06c21fbc3a381a101324ccc6984535883e18ac29a8da90b0a06fc2578da9001e082c38d81d705b6398420f81db0a8607240e885451c3637ec0bd8085012e469c1be8ddd1b1238cc14d83892985161604b85848c571c3438d86c08b0f388c2d0934b299114d620f853f1c7d12be29a84af03ae07240bd4535895e06fc2d382c70a1e1c3438d85410a8a014429a86f10d820adc0a7867b004a16041ee9333082914d62578da889db2d145a084c1169112be25781be883f06fc276841f08c212bc72a44eda97a107a190ce610642003a249c35f0759107e0df826fa89e39420dfc70d0e2a143c37b81bf24ba151468b8dc11a7e08ec6c041bf837e526c72894570b0d06fe2f782c70a7e15042a286011c8606fc5a28b3d16862d1c27584ed0c161adcab7830516160c3c2a28b3d0c1614fc5a2872d0a862d040eb85350e3618ac9b3887f0d0a1f5457f93a105e106fe16386010bde14fc2a185350a8215143a2851503ca331c65b8cd10e5a182c747956f060a30bc187818704de107c9db885b037e124c2a8426f8a82151465b874d1112207c68c933f157609bc5c9474d8a82151465b860b0e5a18aa3a2c53f0a82333c27585450a7e32e4163860119aa182c2f78541265655bc1828745061e30c23a2c74d0a8a14fc65c860b0bde1c3429a871b26ce1c9c3a2474d8a8614fc664870d0e3619fc3a2c6bb19ad1ba629f85410da72f8c5f0851515dd1b162ca91528c8701046ec45d58d7613922c3ce311ab5161629f8543191a132c2bfc4c3199113ce31b863b0c7a49f46ed44af801e169ca138d86895b355469843f38c1e236a16ec8590ee65b5a163c2dd0a820b1c1d9c3b30a3e20ca1d9cb350a222cc2176c5810ae6181216ec2dd1c860f8470a82ed05ba390c1f494511a7d0b76a0682dc8657004c6de42ed85ba39a41f38e4285bb15042a2924528f60b7471083f31a650b761f683ef1a890b1e29f8541058e2d1459b851716a10b1e29f854124ca23dc65442c3898e4a5215fc3170a7e1cdc36785b6835b18842a2831b03590a0e34293b883ef18ccb1641dfa0be3e0c11d90b68317150403786750e661b3437b872302c317f4301895a820f38e4b3c91a681c31d3ca1d40df8b3a12041f68753112102fe2568161095d02763fa87f1005721f443691ce8043100c0674019813a08ac01088c306120c1c46788cb1176078c0c380190fb61fa49708bc4803308ac01580df01c2008404e88c311760c1c4658187044e0c2446781e3004e006406488b3040a07dc101878b020e062c05f8281114e231a0c5c021013a230c45d80c111aa0c2411583071196089c125820504063fc413d82410c02421205fc1f70042027446188bb0406081445980270032032418488cf03c608ac18388cb044e061c01580e101be041c05f87550f861ea43a3879901822354100818b057e08242b2828303be3a7c15e906483bf027401088c3061208ac12581de857f027401088c3061208ac18388cb044e092c101900103bf180413d418b8402080c2f782411fda24c415e8de30421041e7818f1d034604d402081192b0e1d1c7958799048d00ae010809d118622ec18388cb030e0c24163822b044e233c0f18313040a0804101802b118e041c8308db303bd041e11583130402080c08382dd037d041e10082031b320af46da402b8042027446188bb060e232c0c38309058e233c0f1822b0626081410094e705aa23840a8853b037d008604e802b04560c4c10280270402080c00c80db031600844b2830511e6258c47c80c9030e078405c82c71e3a34a40df8f1f02a20afc16a895e8043008401385850afe0c74161872f0e561cc44bc8a7b12ea185441f830b020e0bb41ed42c3863a081410195a50fd21e2c47c830b01720bb4aee89710306070467a896d12ea143c195418b8456036c015802700320c2418380c907660b0c2798901044e161cad287e124821f5492d824f27b6248437f89190e6a2f140c190c9121602f40c593d28b0f1cac398892526522472179c22701b61eec3f482f28a3b143c93a44f386120c1c013801901920b0c27985870a3a1fa22c3d5a527aa1cac4d893291371147611580db0402) (ReplayFast.packedGroup 6 0x56da51ec0ab28c528ee17a82910b02341211bc0ab046d114e7258453192d28e6026817c946f031c0628954946b1ba433d4a33829a25324b5c04d12d528c605285ec945f1c6438586bc929f1a5c4a74a278e22289a4d6c9ad0f8528b686e86a9225528ae39a8a17095928a695d86bb0d1a087a17ec5e905f9289e2f689ba94471cfc4184a1f8e36034250dc6030bfa26ea50cc00f0705285e2db83810d1e251a17ec2fd04652856386927694270f1c3d54a118c02033a507c6df138928367ba86a91ef1282e05c8af490671cfc4194a09801e0e02503c02501ed281627986c293971b844e54a03a5de115a500c5fb0e6a17fc36f89ff937612b24fec4d902f127c64f88e89072e307a4fdc00f06f927e617a91f093eb15ec93b49f38d1a0ed24f8cf431e9e0e4474340bfa41e02fa4f5c48310c927a643284872521279e9b086930b1523ee47d8c72931326247a1838d1e9d26261c9898893cb2794812838d205927961c983872071278e54b8ac105c62a024f0c01b201d277e68d85ec93bb07bc35849d9a30a1aa48c049d7a7ca464a4eac6d12a29274e250845693a311c42438f72939f1c3429fc53f24ed273677a8f0108de3be24e5c6ed0959271e79d86a71e7927162db837e93871aa48a883911dc9270675f90f9072243aa4ddc6950d22162a285c9610a1526e625192b4936f08dc2c082968bcf179c25649b59eaa3d1c1c48f689367414c8148389206d26c634c84ac935f0aa468148e78212239a180c4ad0602150c34c42fb85f60c2a4d6c2fb03b926ae125822b06361bac2fe86030e1a162a4d4c6df0dd612b24d3cbf705c231324d2c1c503a6230c0bb44ab80d612aa4d1c0a701ed268601f8924829339ec0a4499f872e3ad24ced09d21511b26364858a933732446478b249333256c35d4997818202f4527499581722c3a4c9c16b02e207724c8d4df1e71263e3d595e51b25263635485911b45262e34c86dc93071d24918497d815a11224bdc20b03fa150c16887c70b1525e6aa9853292eb138c34c49718ad217224b2c8e51f1901ee1c8807a92c7121c15694c292bf1aa44a4c923264e17324a0c5af124924c64ad84d2813b1a9c23d809d1ced24962c99348924305b40ba81dc923b13cc10f4919a78a1afc2d1895a921f04940174905821e042c0ee4901927a1bda47eca7f155a0b8c54848fb85c22fea47cc2e314f523ce4b0850891e31b4428248ed823223a615e8de691cf513415c48e5854e0aac82547178e2e142a470c59f1a6d237e62482e318052376b0484cc91b720f426648d9815a02a42ea48d78a860a4a0c8c19111ae3d6c11d909e91af08f41208f2287bb179c1ee47798236068401d862b0ef2052246ac63b113d075e0eb84cb09862faa467c73f0d79233646682a705363e8a466cfad054242ea0c8cf0b207608fc7fb418d8322063401744ab89564e52465d58329e923260e29342918f0c640ad81dc918b1a3427196a69187052c0a680f0917f0e7427748bd8e6e14c42ad48bb83e20574aaf48b98b42532245bc0f104cd22d612a96828b0b0a7c2c2406980d201940ee48b3872e530a454c03b03424732448c591237521a664c845a90cb21944348fdf09023eda434c46908d63efa432cfbb1fd1212630a87ab086653e2421c0ab03b920ce34686ba90631a2c26b86c090270c145d7400f801e25ea2dbc00f0b6d07de00781f6884b003c21247eb801e578a3edc00f2d351f1e0078fe689ff003c27f46dd801e1b723e1c00f2a511e5600788428eef003cb2a4755801e583a39ec00f2af51c8e0078d8c8e37003ca99470d801e5782374c00f2bbd1b2e00795bc8d87003c7ab46b9801e57aa358c00f1c39175600791ec8a8b003c3614543801e4d6a2a0c00f129114fe007936884cb003c1324535801e1b2a279c00f24f5134e00789408243003c09044ad801e1c8a0eec00f03b912564ad86bc864310cc9cb426f801e25ec1bf41c9801e080436b86e30bfa49ec2c5419f8b224744333413b8e7a134cb10400f827635d4007413b8276395400781c91cc2164c0b986b0827739840078393027636043bb800e8277003c19e84ad08c609ba007c1c90276396470a804b23a6385409d8e590eaa0fec24a800f1cda39a47218e550b2e174c190819f1ca1125670a800f03921c3429f85430e360e8c2ea4321801e385473681c9290e38b424784651cc212dc0078e6d0e1a150c38d86a70d7233320cfc1c9290e38b4197853528ae50c424a8d5b09e6375c72a81ff1cc2067c915926283af2f3c2608bcc83a312fc666400f9c2a513c0e494291ca239540e494871c5a072409d8e5928aa012c2d391c71a7e355401d800f070a14d420f88050f02051a0e4cd0b03920e146d481d12931072609d8e590a7e150429981c90a6a0f7c6868e151b5207442a28e6d039200dc29a859f04121e843b392011c5907463aa83df03924a040e883211c29074602885a7238e0e1437441c99cc2075c0e4817719da07440cf813b1cb204d46aa8d23291e1d546b883df27360c843548d968eef14d4a61476b9a86531a3aac13b1cb214fc2a085328d63356c29a8d351ca2513ca188e6d0d62375a3a7c1892d611d3626384bd17d51d165f184c117bd12b641884ad1c4a358423194571ce512b6418847b08ca3a2c6a841db806e37620e8c1d70392074409a817683a3)) (q (ReplayFast.packedGroup 6 0x3c2c5d082e505be303a4e8c8df193d27364e889cc9e172e845fc82e118cd27464e88f491ea53c0e7818bce9e0f333498e4f03993e0b946244ac380b616c45614f0195f60b8c5964ab1956202e459b4ef98d561ab47c04ef598c6302c1718cd691f723ec53d8bc105c62e8a5d0ca7b17760b8c5d04c1398260b7c6364c17801e077413780ef005d23ee47d82df05ca305a5ffcbff187e0b8c6414ed193764c72765c05d2a7d340661f8c79153e320c63d8271178d269e4d38d009087029c4214d019a0229ea4d2c9a504cd3b0e11e8f989a032e7c1718bb48f3b34043ce4ec1802e504275ed4f913593ad60b58eb38e364e92758c99722a928261c08a09003a065a753d16f08e23f5a74fcf6308e23bda27fc4a109fd3a5e00f80f7025938b63448e2c8a8b18442a24e91a4ee3eaa4f0c6db0849184613b80190c22184c4f04e8f857a3cc24c3c227130d26564ca8a909d170a9485c4e8981520f6a743d08d2219345e0e98d169d0b02f40608a552aea2932211c6cf06150d1e1a38423124939ee86e8d0d2031314e62990e69cef438c686901c958747842e4499fa15e267c84a40cb8e36032a55ccec5055a3a5a3a6cab90e9a2b0c25e8aca958b004c1c0474d898e12e4562474594f61d343a24d519aa24372739d59302f939be00f806889170bac24582089cdb39b406080bd14a539b659880b9155d39a639b86f50aad2bde57b8f3c9c6757947194e61825a0a4a6f8cdf1217539660f789569cab03744bb4e5186520bf42564e4b838a4a7a724cc4d2aea327a721cffb1e1e08fc8274e3f845e099a3a2c74514f538e687d82411e7138ce64c837b1bd616ec16d4e319ace54341334e1d8c423872716c68b0701389e8219177047a4292712c23d212938868218f650476429270ec0f504cd386eb1c84129c2b12b42db869880d300740cb8068871f3c541c7900290d321a4a264e1186520c9c17e88510f8a46a425682d313593836096829691b70bfc0cb466b8fea1a9c46d46658cd6159433249c7938e3d02704c5a305da19ea703c0dd258d37ee0518df984b254b26fbd08b21f608f480c4df1a1fa0a8c80c4def929603aa67ac0b919e937b6096829499d733ac86e4de9929610ba6f3cf6907123d526e0d0c721860e248684bdf9eea2f7c8c7450189f2140420845cf891e173a6d1c635244654da6a5cd4b1b82368a47bc8f7168937968238f69048246026f1c6431fad0fae81f83eb20912fc65f890089bbb167c8ca4ddb823e00f47084dd78dc61b5c4ff4dcd8c42551a6e5c353086537061f795569b7b0dbc1e2858a9b6b10cc95a4a2792c214324f5c6d10a1127a638c8a2693cb0a54a5a8722825b04a4096486593d2219424289ea936727944d94d9d9b3a440a6d9ce6f0b0259f22f1c5e307b536a639986ba8303060435f45e7a96a1ba22f1c5e30bcd369e1ee8de50d71116627a84589b473d1c1f4911a9b2f449c6cb915e9b3f0c6434687c68e931d24b414d9d9b3a43941c390ee9b3b0e341c990da9b331ccc4cc49ff863227fa6cbc3e51ed113ee27d84ac8e934f743a44d8d8e321c4c32c894a9b1311a48c44d318e6634c26c0c94b086935d60e48d738b461b8c3e3860480df01bc4d44d71aa9e00ec788409d872e02720e4c603039109c625e827084f3071413c4755813e1d52329c7270ca50a2634b82889adb013c803428b82be0a2a161c729058535a602293ec9ac3100cb0c44f789a213da6afc4f507f615c41ed80251ab715cc22e4095811e022404a8019005d33fe2ff85fb04ee00642c544f3841613ca040ccff0101355623992bc822b0c4408a46438b62190a4c1c3df13053546b5290fa9a9f2594a0a4d4d8b0e448a49dc2d9108224ea521ca4304020b526a5d15d1ece0f9489249eb88da27ac8984253a482205c129935d044a0ec42f64c05a4f214324d3c9a705be30126a3c01b0d7904b609681dc8aff15fc66b4d45ad0231342638c429a871c3447849e9a52227a4953886483a3131426581d09a7f3b7c892839722f534e638d8a329a6f1a2cb5349478bfe1cd44a3893d26c134d64a184ac95771cd410581fd04022aea4f3c9e70959034602680d09a670ae418382969a63256c24a86d709590f5e05683d69a5f05340a5802e9a5b490c6fe4d2b8ade4772279c1fd09e510de8d28673086d34a631a92231bc9348e1c88ea48e2f073c38b4d1dab1255ba3bcc46d0ef1345e0e580b112751a4e34989929a2700942244d0b99e6211250cd26b247e493c50c4cfd9e8e08ec8494cf9989e55d46544caf876632bc6548519166d0eceb5683b292d7429c11d90448d2725ac93545c18d261702676d2a51e1933ae72490f688ab11543fe4ce78b4a512a4fecf6d047642b2387c04d0d6101de01b80768a831c3c390863480d701ac2a089fd070501ae035815d070533363849166998f0114b4a4cb7847a09047944c8f8d7650a43604c51a15208f48234a399472255a617c2a929850d0e2cc84810685307e759823d1d49302649c802f024205ea601c2411ea92fc631e904a97d3310caba8c9097bf090482945039e2608fc7ff44b5839612d4281845c96873a7c8f98f07047a3c7a59ec15d0d312aee10d8aba961708cc11885792a412aee2fd85ff127a27fa540c20b03fa1b7c48e496592ca239647282a91fb1290e4dd82d8948326ec99a4a3f80a2) (q (ReplayFast.packedGroup 6 0x270c62840e581ca039c63996b3163d039eaba8b9b16ae338c6628d2d2605039677a957518cd02de5748bb5179e4aac5e5407b896e07b413b81c3022249ac92792a101ca039c0748135049e2ecc26f84e113f601ec101822529f25a0c9eb8a330af215c42c086d12c72386c6c98983164231ec6418bc716fa31dc3828c7d0cbe4d6428c843b016d01ee127807b0dea281a03dc24f09be07b40e192a104a607b40e18bb313f603e403d87370de64c32129d37d2b25093e0e192a103da044407480e701ca493c91f926b096e233410194f904c608c4b4193d7146615e42b885810bd2093c1c284e309b254ac3688051259e243c20a850f060a272c34c82bb0ae2088c10585810cf60ba41298de485d3070c950813504ee4a1c1748a7b177e3ff457342e983864a8409a827701f23ffc6f8807f0eca1f441748cd72a0631843a78b1484a7070c950858124f215e40f68a190ae219ec08880e9249e09dc07c8911178240045ec8b6504a61f849818af2922332dc7ff8df100fe1da443a891119ae337c6708eed29fd335e4c889d90cbe39d2488ccd705ca318a127c22503da044407480d5249e48fc93582772c7209bc70d89831b2631fc5be8b2118f23204306824f0a3e4bd47c848cd84e63dfc0f6811101d2039c07281c32542493c935827727fe28cc1118847119a0b44063c6eb018d1c1663c8ca319563294ada8cac83bf082c0fe91e525061b0a063c20b03fa1f1c6c4407b9fee01ec38280391ea101ee4888b430e0a3d4428180c7032201ec84486a90bee077a6c4c6eb0dbe26a412e8d888a7f14fca5a8a148e2b15bc38a500586164a8c94191a3108d28a65148b28818f140c38281911fee32dc0638eec945355d458741a78a3e069a4dbc73314510bfe055812d05fe26da801c0ab05fe475c6f6500197864a1c5f740c78f6601fa062c0c5018e24e260cc223262a364a5d2c2df05ca306247cc8f917493986185831704d626ec7308847298215e436182229fff3b9475282a31d7523364dd94169033233440c4dc38556370a543c6df0a0913f6543949087af13f41eb4ffdaa061d3a7fdd31504ce3874a8347538b3a1d4a4fdd26b247e27ea4f4c9e92669236e18c88c7025a236a7fbc5030e0a0e440c849bb8af626ea755d315044532de2ca85910b1e417a46dc0ab11b51ace2e286b28a073aac2818cb71d55377610482471bb93fd68239181047a42a2289c5470a2632c2796c23d1e5902fe70080be9a27344c7944ff197464cdc5f54f4f9e1a3db41568ef691af3d3c46b4cfd99fa409a07bc09f01ed3fb63868e148d2b1a543bb4feb8f8e36224bfc08712fd3fa600d895b0eed3f9e279821e9fc70e742184133826607040bd4fe18d5a4d027d2cfa5178103fe0f393fd01fd097e12f89a29fbf02a46c04369823611b41b44fdd898e12f45a54e5d8ece39727b9c221075d38fe90593352a4530168f58f7281e703cc9c74455831e11522e0c61d0b8117960768e3e84c71794131490f840a243a460c8c10031289600c8277144901ae035837e86030c5c1804a178e12285a09ec33302791b463688c048d2705cc34944538ae6114a4c7c385131d3f6e0f09320896b1c4425a497b840a25ea0c5c52f0315020626b808086870fb41a149dd862a2772508c27714213f36111946d07590dc63108a1306e23d4a7e1d1251a1a4112756ca1307053aa67548ead09023a8a7dfc0b915e53eee10988b69a2f345c16c4dcb9b9638727dbc2231f63084c13d4faf817a291a131c26329f13eae1098c989f530884a6648918d52224278bc7091e2d304e25c8c129f4b07a45354fa39f2e29ea7cecb570a3633827cbd55b16a7557435586ad23052d260f493768a2714842898b52945b28b48934aff95fe2d241718b149377087c111495182b626ec4a84f8b87523e1ea3682229f0704b4147472183c202ec92541d983b21c843d54d438722452a1b7c36f0c3a10ba38bc57b0e2e350a7c0c7ab086218741c04f599eb212142358fce9ef7477427994fc9ef3291c2908a769eeb252c3d54f73885e10c403295229edf3dbc01dc03b00823c327b7cf8d007a3bda7adcf5922d611cc7e94f599fb245c4236917e9eaf1a3c9364cafa2e645e42359168922332bc48890310b2240b27a9c97308693d3e18b828e9a9b35348214a13805e25cc5094f4d8b764dc24fdcd8513f5281e39b930c8a933ed47ea83971d390b7616e85488aa7482c3588a07029d13ee2a984fa9b6b36d41d44f498072010c74948f78d4e198a28bd315238a51b21d9c3b30a2e23da7a2c49f08b53d0e5dd881117c53d0624f92b4896349b438e84b09e7b54ec79e839307323b2279ed127072a3b8279dc427075136266c484ac92e703bc4b94f37a846199279ac06508693cbe8c1912b072e3b9242ec1e910b93cae09687949e5354f4a024f13899212ec66f45c186ee1702689c45724ee344c9774d8989e6188a657c9110b3e16548a043398e1a49e219bc339066e32bc2408f12995f0cdc6c4913891ef0ecc47b8cae896305742588f238e123c8a19cd11d067244f4231918a8a2f32bc28b852316a13c8e388871913cd15fe2bf8c8c9e4304bcaa243138626595a78fc0bb02053c7601f8f0c9e2f1c4438c871d13cd15fe0e8857e9e2711ac8964f118902412a787c6112c493c2e5a280b91579303e27183ae9743) (ReplayFast.packedGroup 6 0x1cc462641d983b2411c2c9902683b316542d0912681d710cc3a7861d0f5603bc21785bb01d60dbc0ec8ef11de64f1c77f4f23847a4242789d41d2dad3bfe2b7835b08253bce30e842f03b216ec4d44ef1a3ee26a47bf4eef94da02e4574474f8c3a15e4b41874e9b0749bc89f85ec8f670e64b4387b31b053bae14d90d484d73a341358f688b8309dc00c85c093fb27f482549d58d1e2752766c30b062a26a275ad1f112f6326273ad3151c3a56a47fd4d2183fe348216bd2b505ad058e0b182d49cc33ee45f14599872a16646724e498e121c4438c893e8a831504014942e9c8b00e406f454194221502683c3990ad2159468340bf817e116a54bcabd16d22a5a70dc42f04c610c26f5c2550445073e0e581cf135933862ef8ce09ba3353c73d45e58b16186c2f24cef8c7633ba6c7c8cb269a3cf26c5c3fd26351b262ee86c8954b2ab455284c11551032e014817102d6032a6a8c5a72965353649693149a8f0a9c6d04d39ac3e2432699c395298533ee2cf803719f534b601a8d2b855a363a670c5a507fa181266fc5a5284d32360b88c8c99af1a346d44cb180523b02646c0291d6931de014827a98c31ecc9004c51815a2482612c04729624e9404f85d49827304c7778ecd07263baa609cc13072a0e5c8c84c13a2820e6489c4c0793ce0ba249fc4ad084a4e1449f4c05a5fa1f7a317c9730c5d300665b859b23012b161aa83570ade2b12480c5790ae24e144804be9842a09ea034c06922752efe13d825b04452eae30d827a946f29cc5b08be117ca23ac5d54a33a99e1bda50cce331c89281e2cf82a928a608224fdd45b1d5527a6b4986ad0d564172127c24f1961270e0f491ae9383483ca0093c0937758d41aa46b38d661f7a4dbc68b09b61b020a4c63d0232052211ac235108d262e1478291004a475a4c1c241203125567798eff047a3bc2497d569125d251e39981610bfa351a488c79f10fa199ca10863b2195243e894911b07ce449246fc3ed2d8523368da81028f1b49dc93c812b02f51d8615891bc8aff021493341d18afe32340e88f128ebf2ab405c8b2c8e9f53e43d54725a8da3cd410f47059fa235322e0c5c1128d0c36188830d17ed1c0638094ae8db314545f046938816543a289c6eb0dbe17f44f344fb9eb23d6a255d04b066f46141208f6c864345f47b38241208909ae1c88f54849f144c7ce42118b6208420f6c4a70b76193c34c41df848241ea0e1c8fb17421d142638c12818b15bc0ef409185da35244c5408388c211dc8b84029812200a4b308091005207b40bf81c30642020c9a894b30aee0312041c0291e7a0c840f6817f04d609cc0e18e4b02fa1c3c026815b246e499c0418277056e088c75586bf04021b0ca9189bb181203142de8d492c7649e4052824f13960cda190c1ed005205fc135815b1f990ba62db8380843b4404813418b8a3e2b9a085c56f2c7103961be837b002656aa03dc60d00f500a6048802880f7079490e406bacda47c2014c06b00f600a4a20810b04d607b40b589ac80d70394139818b00f607b40bb81592506479403582e904d60872174c10b03da3982035c07b0052028c1018955009e01ac1d484e481cb0574950406b85d201ec01480a31bf2080c08581ed23ca05dc51b80e500d50ba61ce82e880d705740ac81572882028c98a8deb292a12ac03583211b9615ec93992772802484c27d873309c901aea2080a329824e5c2bc806a85d301ec01494b30ae209aca6040e7980e32b41718c4e8053039c17480288a7f310c60082e319290ba603d810b25d6362c349425388d645b2073c26b00520874073424f8e0a310c6008c9505c6354210ec1ed02ee05640ab944723ca088c4dd8d33140e1cdc36c891c81cf01ec0f6817702b24a0c8f2827302163982034d02b047a425a014c07b0052514408581ed04d6088c100820b03fa01a41d48f8b043a01b40ad8d390e1d01a6111820b03fa09ac139807b0052042c0f686f101ce093c1748693024201a2127c07b021609cc1358223041607f4073802903da1394ac08693041607f4100806f0bfa180c79140e783da093c3879580805301ec073802904a60ea408581ed043a01340b5871b0242088c25ac20100da00ba129c31b06323e2a10ec1ed23ca03961358f8a8053088c10581fd00f6042c135878d1326060c349840901ce0d341ef81ed02d61c6c100827304a6013c1ce8fa109b2138c1c280b3096e09dc07c874f0532052c15b82b1005e27a410e88cd286a14fc2738725005209dc07c84b518a203943548316805300a403f875f0ec2477c3cd88df1fe6516480b48df806e531c6ee48cd91e249423c6c201009e07b40ef8a371a551d3e10581fd03da1ac480244b5a29e3b8c8248f3f23010c5e856823d2095094e7d08fe281cf039c0c5c25304d601ec08581ed062e052c15b82231ba21a4c034c9b704020c1c0c58068862f09ac174c1ed0446077c2de83b484a701ec085827304d6093e0f6830b0e660c5c367824f0e1e4792127c31703da088c48e8a0524164a0a088c5a72c71039e11181ed2b0205ac03d820b03fa1c6c13b93ff02161c3c519806d120a060c02684e5129e048409a826b04e612dc0738307145239245f4878d170a309446f80e9844e422a073c2b70306082c27280b3096e364c7d096391ada30142b984b5298a1bdc39289c101ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56120a6cb99015a2e5c13a8b7916c20b9401486150e82488c41f86f5019e2e2c98d8cea815b2e040568b7917321714184814d17220c140148a6115b602e40f08b6f030e53945c585f70c5222243c59003034505365cc830515b600a453080b903c22d842e2872716de061ca728b8b0bee18a444188891102226c3c587af281e068c1568248815b00a45308b81173208ac35982e505c607c45b08b6b203640848f2814d029625cc46380ad04320ac40b140ad829a08ac0a589731a5e02b47c05021973200a453080710e4e4c6456d501b91760ac48f850178c164caa809c02f08a223ca1eec3dd0dae10527f2c25d04f5108e21186f69f1f27fc46b4f8592aa08fc1208f849bbb21146ee41498b3e052277dcfe51df609047c7501180263e02803ceef14da2ed45e8937917910bc60c382f0840f2de45cb8b8f040e29826e2d4c7006e3712802ca7317ca2eec9bc8bd4a00704d445d4d0fa7c6516c2bc80eb1a1e339e214892086770e8c67341c7838e0cea696c1c71a5926c60e389b09233071c48c4e0d838e3832724c1c71c9117060e385c091b3071c46c40cb838e032a612c1c7184931460e38c509087071c421493f838e24fa603c1c7180d38460e38e108a27071c28942e9838e0ba27f5c1c71fd502460e380909b13071c6c442ff838e0bfa7ffc1c720051c3e0e3870e9f07071c7c14fed838e3fb2500c1c714010ce60e383388aa7071c2a94f2b838e3caa27fc1c709fd28260e38a08982f071c60b4a35838e28d270ac1c71c2928560e38a149bdb071c6f64e6f838e39ba2f1c1c70bc504b60e3812c8bcf071c2f34d73838e35ca4d4c1c7135101be0e3806e93cf071c4f34d31838e34c24d6c1c71359272e0e389ca943f071c50f4a0f838e283a4c9c1c7132524860e389209457071c51549c5838e2712502c1c7140924c60e38930920b071c482426f838e09ba0e4c1c70391003e0e3800e8b6f071c2db41f7838e07da212c1c708491fae0e387ea8f8f071c3e346dd838e1b723e1c1c70f851e560e387948e7b071c39e4723838e1c8a386c1c70e191ba60e386e88d97071c36546c3838e1b0a6c2c1c71b091ac60e386b097bb071c5ee45d5838e17522a1c1c70a8514d60e3853489a7071c2694121838e0482256c1c7095907760e381dc939f071c4e74933831224ca295c7410a5649d27f9caa301722c92766c3ad2965043e0e3821f0d86043ca3e4e9785c62bea15ac2b5237935d65968c2919422ab49aa8b88974f120c7f94b5d8cbe3f624f2c1c713ca009474b49e194da2f445748ba726aa2d7248ec0b91655240e52f80b915ad0cae0b08ecc84c32a8454495a114bd07f656b8b072b422c8a069cda9038e5a9c4f086f12d4e034c014822302ea05b44818f7f2a6a4f1a069c1c72d4e19b433987330a8a00a400c81fd1aea1c4c4ac861b01a6098448e832b1efd35d60e389e12d4d034e33681fd09c600a438980d283fb071c6ba40d38b720064379867312b207f430d80d3081e52cc20a454593e64ac466b864d0a8a0c140f7815b2cf25644958454593e60c2cb3c868d005215147d84ffd80523ec27fdc3932d451c0690e85c50e012a4e05c93f48cf300a454946718ce219e42c54c09838e210c6044f759a9e510c40c4dbd86be4b9246fcdbd1ee90f8646f916107c245f270dd3dd2d06386a7f9c4811fb13f8e0148eb09d7b071c75e4f21810a05da6b7cf21077d15d62398d6e8a37146c2ba49e993d25a7480d4fdf810a022c0c64db3921a1e7c43e82a70d5212143324d7d8d523f626aec79f10fa33ba67bd6390ae650b25bec2ad0e35150604b83ac86370fec6d941d5810a022c01741c783aa071c18d85411aba2df467b8d7c9abb00a46ae4d3b8b264e72533c02914cd15062a08d3a9fa3192ca1649198b4624644a184249f9b099c70e8dde9f3b127c6884f918d523bb27adc97308611d4e1cb87529e6b127c79a47538086121c3a94f5989ea0d4a333c3490fe221b43fa887d0cce15a49384f3588b20094b1b4f2189ce1172761c3972d290b7639682dc8ea71d4c06647b79fae3b0c7c6474f8e9e3e3401a8ea485970b2c3db43158f8a0c52774c60d04a122c605e88b105e50c6618c86970a693a9ea13856f28b93a7e20480ce9b67357c8ee8015002e36ca72ec7990f3e1fec43e836b0ad222ba69ac59b1b2243e238dc04111c250dc72e87a08677057438d833a9a4300a406745e5855a165c31d84732cbe208c446866888a716042294027804e1792646c3331a41073e0e681ce93ab150464649518b265542453c8a712a116262c489d48eab15043aa4d178e6e3ba25a4c0ef2b91097e032825e942f178495f41fd84ee006410581fd0e6a34d20f5c1eb00522d221a3c58f068d1c7638e8a16827b050409e48419082345a27fc4ff14290fc61f88ea69ca30fc474f4a358b4e28d218ac3151ca1114e2c48452867700a419d48f78b2223da759c5411d6527562bd89d49baf168c6eb401b8036571a77fce331c013ba63668ee89de73c8420b4ef180a246e2691c3db1fbe0f52611d0471a4640d25bec5e1288a3af24d8c73709a226c2049c273153e17bc1828eb1184609a413a8b7d1902024c4758c7f2bde31f2696c603127a279a311c5db0c4525ae4b58f66862f0c5c8c2474f806e010474e461d88e634b21b7c36f0e521cac624436f993e) (ReplayFast.packedGroup 6 0x33ea09dce6b07aa34f40848003009e10241ab8d7f1cbe06d409d8d58836b14f423f8e532cd60e746848e2b1ba6585a09dc3d51a7a000c08491e70aee013c20483571cd604ec727831b23d214f429b812724f2032c0e3862f03e21afc7cb8cc4827711bc23284731c26394c6ac804f0812032a001c10907aa34f40668e671cd6000c709813b1c9e584c41291cb105a1e8c204804f0a720d5c1c28d7f0bca397ca2f8d591c560e7c3b08d0928ea375209dc10907aa34f40018e130812013c29e85390a7614dc18d91dd06ae15dc09d8cb9199e3324228862e8277000c709810907aa34f4204804f1cbe0d5c735853d0a7606d465a84d1027632f472941b5a3d21024027835709ee20fc93b831509f204ac0f98d848007042473580cd1cce165c1ea8d3d0a7235fc02280031c9e06d41a587ef23be25147208403037906d60018e4f07be0f8c7208f59047a36fa001c0450a72584cb05800307be179472094611ab104260668e671cae0fbc0848e1307da585442687f5117235fa084ce5707de03347338e6b07aa34f429e853b009e04246ac840106ae35fc1568e5f036a394cb35839d1a1238acb0b805d1cb906d60da84951c560e7c684440187be0ffc293410987aa34f472b83ef1cd610047298e5f036a12540848e2b1a12393c1cf939907be3502293d6291c8104260da8e2b092a3424a3280630aee1d5408444958d4e14ec29b8399099a20f441d8871111e473a200c3d513aa34f21f7ce6b07aa34f423b84851ca627546ac43e5873a33da1eac0cd1cce0f061208d7e837b13d465341b58a7614dc1c686a711ba517a066ce6b036a0f941e08e130b3a0e1469e89291c82033420083ee819b00fc72f80cd1ca611ec0de40cd870a00fc9688e4f0b3a24a472085df1cbe12546ac80cd0902395c27a8e2f1e6a0f54744923d05d912561c2803f25a2393c2ce89291c82121c72f80cd807e03347158f3507df0fbc72b43c187ca0e140da8e6b07820e8c1ce8d3d1cbe3424715945f100a1ffc3d1880d092a520c6ac96171afd12561ef83fd2c0639021e0c3e5070a06d4735853b0a6e34f472983c107be0ff42038e411cae580c23b9605101d0f0672981b51a7a0f9473584951c82026c29383c10d4e397a1e0c3850a7a14e429d8537099a20e441d91df111e0f042b1856b0cc1149e23f94831ab1125672981b51a7a16941f28e6b0a7214ec29b85df19c209dc39a80191cbe125435385270bb259441ea836d19b9176665980bd1595149e2d289ba87d336e42ec8e0e87cb0fa470985271cd6167433583e50902199a381c3891cbd19ae0da8d3c8a4f19ac72041bd8a7614dc0de43e98cd606d473585a51a7a39041f4943d1cad0fa629c853707d2580c407884d2c72356424285268cd706d47358d3d0cd6362c709466b87de199e37a8e5687df14e429b891307de12043f943e587ca580c40493108a4b1674333440d870e3242066c389019a47eca2f41bd872619ac06641b5805206d473585390a6e06f438180cf081a0f7c6df8e571c8212042ec95fd0a491c0eafd8e128dfb0e24a2f41bd880a033a0dad3d9005202cc2f787030a7a14e40da81bd0dfa25cc6908405086625bc55a924b198125ce13693d892df575c014840d260925161f19606910302a462843159b7649da165c2cb0b6508ce11983150f8615e42c0815b16790ed60b083b488530e042148bdc907f25bc22b47258e0e47f237fc4e30d7d19066c9860728fe0d5a303cd9306a2524a28ec6a919e6248a0b1c4df09aa13840148162886f004c00e897e84ff079cacf42079f660e347de4163994a31e46278cad19562abc26186b2827b003c1be40ad815a4ca40b1802904f62e5409e802914c2058c5cb820716d608ac0f78309060a2b6c5b08b6f01724be428a827f0a1e14845c98b8b0d9a27041e58f310192011c51c413d82c62e5c396820716d602b425b84db17221a1421b8b79061204f221bc029222a29820b1c20716d6058c5c0827516f210dc5ca851d096e55d228ec0ad1a6e1afc5c88675097e2d8416f8810886f02b4270855e840f15140564163815a138c2a281630e321a2c34485830e4a4ad410f80890759058e0b180d30159058e05684e30456058c31885ff0bf634c20b1c619086d0536303883e815b05345c58163015a4e445ca820716f22b6c178c52116d1081e13a8162829b058c0569391172a058c0a68b990e52058c0148a6115b625dc05c893301aa03745c991ad171d058e63b80ad27162e5c5ca8309173207bc0568097183a2e44260867f0e4e04f65b08adb00522984ae588590ee621543c288530faa215c41a81e9128a02e4b6b93e7036e06e406c80d7060a068c24d8b6f0c8204f2056c0ad171e2e641038b9502c609d45bc802914c21ca406e82f082c72e645c08b950996058a103c0ad1732081c5bc802914c22e3c06e872b05e325dc56d4207840e13545c880ad171e2e045cc95b504ea2e5a103c0ad17322e3c5c0802924a6157c5bc8207172e56d41718b911dfe2daa056cb81173202b425b84cb2c7e2e52056c0ad172a14740b1cb9702c62e645c08b950b8a00a4530872927e6214c3ea81e9186e1abc38086ff06120c145b08b6f15b60a7c178451d815a2e5413a8163aaea2de20a6c27516f102b60568b970e822e640148a6104ea2de4395814d060e2b6c5b780b90a3a)) (q (ReplayFast.packedGroup 6 0x153437d876d1676205c3de88668ac7012408693a52962027c2ea4561a1663df411d90588ab307bc9c4453d8b222df229dc6a700820ab44708dd90f3e15a443e92628a7311aca5342658af61924132821e8a6f2334a7545278e523c4a283ccff0ded13d62cd879d11c1134614d89c8899f05bc60443ed87da4112266c0370e3d125e41188d4892b01046954455a4ea13921f0c3e1121d11461e488f0888f0c4c391802507de04b2102c0a3278d009e0148026822f264c4908052804f1bc401382b30c9a045c14a830b004a07bc09683ef1efd045e3788116823f128c70a411785ea009c7bf40b7804e0acc379864d040a169c05b82950522125c00b80250cf647042238414817f31a4a9c8c6c816f169c32682b3040a02dc4a185a72c4a19ea05bc2b3016e049400b85a70dce1b6c10280bf127e42648e340bf8c9a0c142d38205175502de32682b30526169c3738205016e250c08f40b78c9a0c142d3820517561bcc32682b30526169c37386db040a1ae448089fe804f0acc37386db0c9a11441828ec1052602dc7d8827b0d2a02fc2d380272a6102fe760947d019e1bcc10280bf12d2103a05fc2b308a23b04182864d05263edc05bc64d05661144760829328fa033c18282f5035e1bcc37386db040a33341b28617128618542d3919b081e0ec405289691a521ff405b83a91f3a0eba05bc9c51b2602fc97584b7016e4c7410587b71452050405681171909114632682b31d820a52223c6e70db61ae44ac8da6880345bc82490fb1fae351c89443ef84ae08c21f4c39f1bd50f8e8da95ca87ab09dc00c8942876f0edcb5343d1a382005c68843c1849608ac30d43b78db6109435a861101a50c4e12c87c48007000c18943a780064d9a1c5c00323c50456001811486d7000c3c943658dce1b6c256436380964702054c0a9118d0c563998a328547442c80e82a3217906d631885ff04ee00642ef89a912b61b7c4f38a010dea09b40da85b71fda51b470a8f29062a0f4422a8223012a516a18ac5df07b600742c182e8836b26a437a85df036a193c7948435039a1ff474441b584ee00642ef85ff0dbe1bd450089a9036a09b413a89e70de2348c6898b49086a07343fe833906230ae411a41b592b6279c2a18f4d08b6245c2848d22823f09dc00c8a010c69042600181550622215c42988350eb2447c14140cd92ee06dc4b640c38dae2462033c13b23ed000e0848e2b1cbe030c0338e53036a384c1cb8d7f1bea0e9c00180cd1c9e127c7e88f9d08b6356440c8d391a1a03e41ef8dba819b03346ac84010536388c68f811e837b0a9c08d846d286d06d61d38003009e03ae1ce8be6818737d468480671ca6397c0618109000638ac6bf83a102e63564486879910460f54727945d093e3e749f1812f19ce03aa061c00301863424a148e12819b11c4b0088a28187394c033ce5f00ce033423e80430a7614dc1c980c3037903367098067074e000c29d853728aa169c0278e5708f20c541c284cf10724774a28919923be0f7c73396071c81019e6ac8067036a03340e0836303e2384c1d380a50006044496589152c550d8e1d3817f80524e92066c067005200641d3804d096e033449c81b51c2612dc0018e0502fd03361d38003013e029405088c717ba469c9b5836328aa033470b83c11b9d0d8e29c853b0a6e141c2ac8cda836b04247154067836a35641d3800300520064093941f009a019c1b181c106ca00bc06783a7014a24521b2d47d074d019e1d380290032049c0268109013e00bc0338e2a86c70e9c014836301424e921b1c0030c962f7493c41b59cbe35fc1c9853b0a6e393c2318d690fea20f426686ad1be9042672f81b5021216bc37e87fb10d64c4c6fa41098212394a0dac1b51c2504ee04f80a1124104260da8e130e060dac3fd87ef0ffe20341b281091c9e06d47098363000604ec3788e668277000c32583a7128a04ea1b2c36b0ff61fbc0da8e130e060d921b5c1b507d2384a1b2c3df036a384c1b1cfc91afd04ee72083ed014a395c27a813b1a3506d60da83158006169ca5983a6836b0e9c02780030b4e0e1472f945f28a247048cc87ff1cce0f7c0da8e4082130c5472983a706c6013c001942917ce0dac68483851016472c084436386c6384a18ac36508ce356418a811f08010d961b18e1306ca209c406836b80060e9ca2a8e570b4e14f4a28919906d6399a18ac827101a20948e58363074e000c29e8315291251542d38e671cae46641b5d48b1c810c5618a945f1c3d0d961b180030a7a14e429d95ff088e1114006856906d6200441e8365070a3564088831486cb14ec29b84ce86c714f429c853b0716118c1c38363088e111400283e286c714f429d88251052472c3fa836306ca15841db438b871611c422883ef023d11466ac8401874e000c6d68dd487170e2c3f787fb07d10e2e29c853b07de57fc2238445000a15941a483890716394c68a81731ab10fbe41291cb07d31bf472f43e3801a1594483836487ab11c4aff43c1a392047a1d3c3a71cce0f0469e43a78de2000a18ac38d1c3d07ce025817c823f191408f83a6837b0e4c2c98348836b2034b03413b89421b942f141098a7a14ecafa40cd814a028c1f4400387aa03347358e671a7a0424001813b1c2611ec2438e531ab201340b98029019634246b083df1bea35fc720960723de) (ReplayFast.packedGroup 6 0xd542d292cf213216941aa85a52a1a26a467085a5005200642b282ed1bd2352419d822301263ec414a47f3814654c23f6c025014622da3e3d0f508fa3eb23e2c9891e951ef606d872f2b4a1f849208d871dd11a4694c86911c6d1e763ce8bfd17860b8463a479d974a23e23c9c57b07011d6614f8f048eab19cc7f4473b8a9a37c2391c723008a00f47a347239e3a409a38fc03d1d1900fe01f8e3d1d4600cc78447178e66058425647038d125a9a374c64b14051986aa780411ae102a692087d501510a8e33082a28db700a4942469986fe135c1c145b99d1643a2257c15524bd0f662178f5b024a36321e2c461095d0d9e1e28de886b33574470432b8f7e1e9415e8367001a0842169c47f073214f2015c79f00561e6a130c59f05521aaca128cfa84330aa435494ca83fb1aa429240599e82127ca368d1b0865015e02b805906d502c604a83a8812709cc13480930b72188a049c269044202c4a3681fd0ade15c42d186030b4a087c00e83d91f16033c6c980931d6245946768d9713223db47aa89af1e8d072637481c883fb086413480b128da088410087390de20c2418286f50dbe0c9c2798a051fce07340098e6f28fa07f4195897d06b2263c6a5809283fb07f41ac870283fb080439c85fd0b161c5c1d88ce11b2635d44c88261017207f210cc269016251b411082010e720c2418286f50dbe26a419384f31fce004c737821905a617f42c586db0e2d0b4e30282ed2c621a642508934843326a436f86f510620cac34392b68163088439c8219043602c42b88eb50442086c10c80b10ae217f439c8d9f0f8e0b4c1c1871f064e4794a4183a88e3f033c3788305064e1c0c90881768163188c36f82011bae0c144198739095a27fc1688a1b0b4a02c406783a90e07364c75889911ae91bf60ad935e8dcb02e41b546db99c20ea208fc11f07511a567d7802e8cd707ac19a8b1a8ccf550487a46618a9a4032327c56d057229ea324c3c327451906668818912d918be0228f488c37010c02094728c2f3e144aa8f9304763e6a308d43f11c117ee6709519085d179676f8d4322f5176625682f90e4515961ce931b0bb215948b7839d06a117661ce849f158915961ce935106a20d542b7835700260e0424f8f63048241022a6c2a91dd512f604b92668107020c8b5846522fd124e7608757116d0fce02d86a0864719046c9860706ae0d546af84f9002e15cca7b42d789b649da160c39d02f90a5626c897484e3541452141b599c20ff40d7c6330369057e17a8d051476160414a81af002e057c4828756807f00fc01c80451d05093612688e5157109367508dff1d25071e1368ce0816347c41c185bb05ad02a60c38227058100be0e38b110152064c0588b33005e2cdc2608810805f064c0e38b110e5602a40588b33005229440f383230fca1fa441a8775049a4e4459084c307e601c40178afd26724cdc597835f27ba1fb456c402f838e2c4412693910162064c599802914a22cc4138802f15d50fce0c980b1038e2c441269391164202a4395802914a2079c19187e5106a07c41f98afd23ca088cac9931529210fce0c980b116664e4459084c3266e0a0c1af84390c0d093605481c71622064c395802914a2079c19187e5113602c45998b3912562c8448d809715fa093425e8b30849b02c459980a903261cac0148a5103ce0c8c3f2889b167224ac59084df106a124c99b40a98152071c58840a983260b8c1728afd15d6153459b83f3005f0c1c0148a511642159459c826d15b2036c2a68b3703ce064c3958b09064a1f8492087d5005e082c113824c805f1d040f8815b0162242c98e82d5050e1c4438c827d242e2cd450a8223011602145138961015200ba2b2c54d166e07c40148a51249a056c0588b33032656d4597856515b250241098e1d01ea1c4416a88db050a49cc29692ee8acb17140f3892e8a9b064c0588937166502c60e380b11621071e0c9869b038d064e59d85450a9a2cec2ec8b110e7e07bc1348193096e178c2b28b208bc7025c2c1926724de28122eccafd0a9a178c59c802914a207a459d85931666055434285d9164217949de925f165e0d7c9ee8fb915b1176657e85d905be2bac59d967b09c60adc35f45d99676178c59c854d0b262ccc0148a510bb2249a2f1c2750bc62cbc59d890b2c4e030e4ae85fb0bfe15ec0618d988bcb153459d84bf0b262cca2f1cb1116761cec2a685e310622ccc2ec854d2aea2c422f1c54d0e6209dc52881e9164209b456c88ff01622cca2ecc4b9166114762d8851c8a9b2cec9948b36838f071c2a68b36838f2cec13a81c703de025c60e8b330982064e13a8b39005229447dc81928a9b09d459d938b038d13de26095ca87e70b8c48d8afc838f2ce4590802904d2294456c95a710fe490492d8305044e2c220c9c26915b102c618e81931642164c59d80b1166e132caba41938326164c59d419389b22c440148a5102ba02c459b819305c62bf464c8697281255e41058ad9165e036c1f941938e5600a452881e706461fa442d80b1166e55f49f940b189aa157c26a81f1038e057448588bb1766012427b82e305ca2bf457591f11932471410d894f1c02025c3ec934d11b203bc0c98843016113de5d98071167200a4528854d165e13dc59086b309922cc22c9c4db1a6d15962628b308a9b079c06e882f243e))) (q (q (ReplayFast.packedGroup 6 0x53403886090e624c6457f46098052278c0a6809700e20f6c81e8c671a8a1ffc2d9c26d015905361ed903d0052278c0f4860918ce1ca4111826d015a51b40a680b3245a1dcc42c8551096e15046a2414d8052278c1ed903d04da02b4111820b03d2031457f80b9245a1db4920814d0b65182601489e315fe02e41ed903d0e6200a44f184d784da4cc405640c581ce031401480bd13c5031657f802913c6039c0628ef503d202b4290922d16d21dcc63388592ce50316073802913c62ecc57f80bb049240f49c882230a7e4c5406289f087b700a44f183db04923bd457f84af8e5e079c05c9303263225dc3f4957500e206dc3c584b707ef068c09a817c84930f6c01489e317420a640f88aff09ae06ce98187e7110a1f8c3d787e9102a1dd405c93790e5e17dc0d995c317a6092478f86290c12035c45994c72c360fda1edc02913c6319c39384af07b62bfc05681e101b64bac30688e301cd12be01489e31dea319c5fc8883095e1f0a441c0291cfd12be0f484af18b21d4405c8b148ea34fd43a887730d5a2164ae544af8d0257149ee8c5f06be130425747c38052278c1ed8ef503d2319c393853f1a8a534490e85c510aa216430587850ee6221462c86290bee039c57f87c309ca220c29786cd0786141424f91ea910755bc97c47c398ce351405c853700e21f0c0e090c902fa55bc09a91f88f87351463380b91e2614dc0db80712b02499c09a90c92ade3d821edd38703e20f6c2fb84d7a6fa039a1edcc670a7e171401489e315fe02e40f08bf90c52220c44488350eea040c082807101ba2ecc62c8c5f2a4a576499b423b89ae4f7411d8d930442386c4338f7f09ae232c3e1838507b65afa3e1cbed09af228c13680291196364c26b818d803205b40ba808b010a1f0c0c689a31241228e1c4823b847631da1c4cd930442371c26b824b10ce232c6c9825729da228c0ec872304121e643d28389229a41c47d3820d05760af46e082ff1241228e46588a31b250e269199079071241ba45cc8671369135e6e3886709ad22de305872d277d08ee4658d9302e653b40ec8dc7237e22dc433872304d20c742458d93119605d40b68dc710ce0c143e1899d1efe08ec3788990916f53b41538dc691470a9c0b991be90cf364c465873b80521c8609d93c689af267467e823b1bcd12e67ee8b5709722d3a1c7c38f2309099e125822b1812099a1c7c38f04823cb2118c23113f251b2040c08109ad114e12e946c869f0d3c229928c89af135c35f4713803a527c73a437d8e661b7c2db95e713f50dee1bd837d0af6583235cc4d908b510f6390843c8d2b237c6c046138e7e07bc13485e28bf71354b1f4507812e48e2218c6950d721be21ecc6130e261cd4013850684f337c439d948c83a72f947308a7282f70c9c13d40f3a97203be2d28ce1086217ec077834f003210c40e280f302f60e8c464894d1de20f620bdc43103a607140bd827907b1213613480ac907b591c98d8d168327036c0c9922c906f00a40e081cb1d664a0a0d8c8370eea126c0dc81b10209020e0418cae8a9b477c1f3958c886f00a400c8436892315340cd838f053e124241dd3bb26391a463128ac285b71a4416d457f8d8615fc10f48398b2252aa418d3e513ae43d206fc3430ad6037a417c6a920951d5639987548e4315cc390482d812e303a195c29f065520a62048d2083931b8c0e4449588d61252412c1591e41203e01c8ec2901716447c8468f8d121b02254c2551c21114e3478452825704ac25447ed802a1fb21f7c0a707dd133602284cc9013169ca8041cf8382073a17fc1cd05fd0dc60e683708b1315cc2c4480589ba26c2400c7191c7d1c762fe8d2c8dab1c4438e45d9870a363a289c6030a25032e02680ca85ff070417f437183823ffa16ac6d506e10a1614282d485a3235c16885d88fff53ac8da89c28eb328f4490474999d22432390c5810c9a29021edc5df04ee0064061872108920f6c30a85c1044613940ba852d23b11c864408222895312a44fa95c08337066c2a687591e291be605c8a6e8d73030434a455f817a030452b451b8c16037428d86f90e410f4605c92ed06ab4b5c9fa4311a9ae48ec46942358d9a4ea20c9c0a90ed902de13b80cf016e0a541ab8355002a15c490a8f7e816f1ffc13683a3016e07040e59283259e15c475e8800816f0a543ff84d90abe09d41368625118209dc0c9831107a2470400a86b912f21cd4b258953120202dc11a46b98e6a368a188c6b9052a0c443a48f7e90030a547bf43118ffe0e8c11184d90abe09d413682950622554c4bc83b306410c463838ccd08b64cd439a8535140a3f9c0b8801d06211ffe35c85410feb4e64739455f84da157cb358223018b4e440f89593018a0d5235cc27704da09d435c946d044215940c9817d1c96499c46392cb03e200bc7cb8ab318ae32cc5c680b911dd1ae6111804b2c39064e35c84e303251ae635c92cb0b4e064c0be839f2c691ae637f81938fea59ac3fa96470ffe3484ac98f6f0aca0d541ab858d0ae6005c0c982d70c0d064ea67900f0d36064c5e3824d0e661ae446b8da5235636aa0c9c73318f231fca67900f096e1a6c35c94e103264aac61f47ff89c21fd6b2386be89e713cc111433b8b4a1b7c319863104da28047bd4295852a18cc31885a504da4774009804b04462aec54042958b4a) (ReplayFast.packedGroup 6 0x99c7e687192762074471041b38d7e3e5c0d4c27914f5064e47e80bb1e022c3a043c733010d060e366964c82f343ec80c8df70482028c79c416392b2134a0a6c98321f504de25c84ec80e7182c03941018c363e2207dc6f3112d01ce393862c803f007c9058e9080372d14001801b00e630c407d8be318c64c0c3f287c90a8a302c16f93ad0b26332207dc01b18c6000c0398c31157a2d140c3872f003219d407d80e71e1625b49bc850f19720404ae385ef0e2e1ec431080ac82031b7c18a40fb853206ca039c00300362af45a28c630e5e4c640398abd0036000c08081b718c6079c5a293010fd21e2c271807101f60fda080cc630202000a039cabd00e602b406d80030036318c080c72f12ee2d12039cc9100062af400d8c630e5e079c50e8a2104960c1c5f193010fca1fa441a87c90f1657345a28f0b18164c644bb82df00e201d403981b70372035c0d18135026e05f43a584b709b6470c66493f102c6083a00dd329003607bc39f826914a62d140018545015a3ee425b85e3164a12fc2c98b40803707bc39f932904d20c24182814d01ee02b400d84b70202074a0a6c68901a504062a2821f279e151406987190d6a1fac2b640f7a416209200dc593015a15142f1801b146e040400c85930a8a1afc33686730de61bc4347858b0afe1a341b3814d28fa03dc3878f74829b10641ad82228203033c736853307663d9a00dc01900061a3c346801b01ce033c73687f51eca3d547a3840d0c1a200a00dc6cd0d1e14bc4a38087003619b4339878d08a1023600f8a08810f28bc35e88d10e2e4a3a001c0032652021a001c029157e33545a380b90006319439895a50fd21dd49fa8cbb12663344366885b010e1ccc51285930202332c4ac866d0ce6023421284ad12b6324c25e8703079e1b44b3d410199aa000c632873100522afcad287e910b6021c2c98ccb011a1bfc6494003968e000c080408799b22d1c0148abf01720784512814d0612319439595a50fd2216c3c5877502f2335404393f519a232ec36681930a1e148407390c90796060c0c781d5034604d4941419399aa00a455f8b4703c2153a0a6ccd900522afc5f2814d19aa1ca40c98269015a036c5a38029157e02e400180e70a424f220c9cb4719b200a455f80b903c2319413d893305ca552466887e90eea4fd465d88992616039a0a6ccd9029a31943958179a6fe2d1c0148abf0a1e14b4320414d968e5394080c10101cd023625f93f2810f335442d814d168d000ea728cd50006064c043400380522afc0f08c9301720c146198187011a33642a28c0d04d2164c0568003199502360148abf0996135c293408780522afc05c81ef060a30cc0148abf010e32ec06e81a919b2061c18794e519aa0784512836b1fb65b5c0a885150ede1dcc668878510b21b340d194eb079604d425b84c102f210dc0468cca8353061c1878029157e07844628a23181a332c0aa86e4810f021c0d48cd8810f539466a869b0e52070466886cd0c920f0c043850519964e7c41a8439098236f20e0c029157e5a3442a878519e906a627185450c25064e2878193030e0c14619419380522afc05c81e103521e243b9922d109904060148abf017607841348305015a064c619408799b21ca442b881b00522afc51286cd0a5e0f2c08083b107860f2465d93f3084212dc26584c106be324c665815d069e0eac043808d811a404a080ccd90e52215c0148abf27e624540e0852f0d9a0f2c66c877100522afc0f48a25096e132c2608c931996192465d80dd02020dd4809808d183904062979033089e4aa448a81cb03821b3425987090e321c7437b96531042105c1d580b300e20402360d047230645b424a917a8a232bcc577851115e11a2e1b680f286f7127c1bd41ff83f207fc8044683a24e41bc6f08ec88b6b02e49ba449d8b6234ea214c6f526fd0fe626f8e6884e7018c17441638d0616d424e40e781ce09cc62740e781ce00a455740e781f2058c655802f1cda079c18e80e718f24e446548cf90e624f5425b89770fd242640db878b026a068a0b1c02f0e5e079c0738c79260602e44bb87e9036e1e2c0d18135095e598c65440e7885232ac1fc8273189e1cbc0148aaf03ce1a2c0f8802f1cda4c649818977019a01c43f481b70a1e1e2c0d195e9026a058c8f280e68d174ca41fc42738d1609cc557468b885232ac13480ad005e4d541828c2a89af036c42643f9885232ac654838500522abc0f484d7195a1c042e284cb243a59c430580ad194609a49ee80e71f623eac1fc822289af10a46558ca900522abc3458c4f04d21cfc05684d71f711a2e6548593194a12fcaba44d7896e12fc360868b194910a621489f701863c3a214c275189e32b43958c4f04ee2abc73684d6801f003c214468da8b64052304c80d2b1916ce79191108a7f05d442181d4840b043410242498e121a3422a400382aa000a0a6c1e30a2a38a2062c7af029a3bd4124814d1dea2bfc01489e301ce02ec2d98c6703c207c49c8853f04da02b406d81050eda205c06780c52732182462c95f729be1bbc8ec46099dce4cfc62f835f09aa1f12124c249207916ce01485b300e20f6c81e87af019e18223d7c14d25d63bd22d9c02913c6053477a8aff26321cac1ed903d17424bac2d980e68c1309b406245b38b660c1c61a45b3916216ca0a6c02913c6)) (q (ReplayFast.packedGroup 6 0xa6c15e89c92be245243e0839f2386455c76e420380a246f20e9c06f00a21d840e985630445074e03782031de2074c86890bb20123cc486586a9007a18ec50341d39de208dc80c8f3903a628fc16942379de208dc82390791ed245b415e8dda846f196c14f86a914f64f3c35f420380de0a641019019208e3fbc80486a90839080e14c8203000200f479c8f191e623da415e80070f4e0842101c59f053208243cd886d0406434483490bb1e6222441c28a3f0482434a101c2990b3e08243cc82030f720a6451f82371c710b4e12090fa846f167c10487990f7e1e9411b9079057a16142be916d07ca453211bc63d0d52281a101d17520ea0cac87a41d38cb6088c1cf83a303a643d20afc59f1222082207cd06b21ea43cc87b90bb078a43aa068d0a9215a1a9c852406f83b244a4813806f04823d1a037c06f2126409c068829902be430c14d90dc81a30c0c379806f21260b5c81391271d92531c3cc87a5046e17ac18185810ae215e46fd912b01a203e436d8fb481f344ac7649027224e0b4c89185812c86272c30e89d3224103460379093014637ec8938203204e033c068949701f237bc7da8f3f05a6444c89183830946272a181c06f21260b5c81391271d92531c3cc87a5046e17ac05181d9224a103c0688fb5060644ac6d990dc860701bc84980a305ae409c8938ec9298e1e643d282370bd6076420780d11f6a0f8489285e91bf6039c236847906ca448489184a10dd108de0379093298206ec11b42d780de0814849423784961a0a0ecc1d90de228b20ecd0dd046e0b5c813806f212600a40ec8303088208247da92850e450c0e0379093046e0bd4861833921ba0b5c53d8303224e07643cc879b10da0dfc31283cf0b56171a1bfd0dd00de424c01491270de209ec8958255065641ba16bc06f2126409c14d82d6846f0ce4893902721ba01bc8498a170bc2575c5f992730626527c44e82370e4637ac3d5906f06fe0aa4378912a86ff009400e8a7b2ad60e1411d837f1c6617542bd83ba879f1784312921504da173400e878f070a0dfc11d433980de424c1e783390dae533a1e7c7191bf218c46fd900f1ae602bc37784108673449c81390dd00de424c50b85e10052080c19c844d27b24f5cb4184ad0e4600743d5895b2d32168c889823b043244aa19cc06f2126178410183390eaa44aa19cc06f2126095412590dd142e178489390270cb61afc19c95d7046e1c8c49187990f4a2484341433980de424c12a90dd204e0aa4837869b224e01bc84981d907ee0b5e17a90c280df4374813912700de1a6c1e7912b05520ce47da890d0f3e1f4420582d721ba409c19c8fb500de1a6c0ec83cf22560aa41ac91210082483c861863d140d102e15d82e685af0f3c19c82b921ba409c037869b03b244ac1548fb506b2448409886bf0cae0b5a19cc06f081644a41e7840d0dd60ce2206d127204e102c89490dd079e44ac03786bf081a248c3cf887d05521a6c0ec91210a721bd4892440d93aa1c8a19cd00f2bce0ce21e7c40b0de244a2037c40b22521bc486e9027224e07648958a2d055229ec206906f044601bc435887506561e8c8618441079d01be895840b225228b483784212242449c2d890dd03b222442e383850476189403186eb0dbe0c2418389c505d256bc253806e8843449c86e9027055207641ac8fb50562430c20ec32b057a1f32206d0dd145a44ac1108ec9224e409c15494c70f3621b440591130f3e21f401b81d9140e3a642b48d072242172c891838509dd102e11e902687171a7c35286a907150fde31e832b1b910f3e1588fb48793356c8e343bb852e561a126c24d00f20934019859f04121e6c436880b052a101c2d283bb2c7256dc27d8fc10026005c24f879324ed0eee354838503b60dee2b48a06849b167c2d28fad2c720e7487c803304121e843b38cf121d501e612680330b3e08243cf887d00f21aa43324079849a00cc2cf82090f421d9c03c8fd5023b1694b1c83e5070a00cc900914c80f30934019859f04121e7c43e87991046477c04d8295080e0f7c2d28fd52c720e141ce8e5b22f645b48a684e90c56359429c863b00ba0eec222811d0bae1a9403c841c849b1694a13824c86cf0e741bd424d9dca0a541c88407049a3a742428ede849b0a541c8824d1d4a0d9c20383fd07920f3c74e8edf0ef23b6a1e7ced91d36125476b43c9852a102c1c88ea506ce101c1ef8edf1d3a3a04126859f04121e8442781a11b5e3aec3ec84e70a510e467528ebf06ce1694b1c839d070a3b9401e859f055208243cf887d07223b4c3548dd9077315a43314391807a08647704367852a102c746434f89ce0ee2187c6c11fa90bde1c88dc483a74524866916922f241d414f89c8838300a400c82f70382074a17bcf972c7e1afc01482691bd6083c79e82f72bca10cc48481c71efd0bde79e817d2c7e1afc9f48a3f2b2607440ae84b31fee1c243888692841f00a464f8b2d155a31342578ca083a758fc35f81d3041e087c2de93b103a243d48ba904322f245249f48edd05523712107cf970d7e00a490c8e01041e07449f4420f955a313465087bd1711074e014931528da48e47d841c18026007472c8be881e302140b4816f009205cc01482210d7e09ecb1f81c103660c2c09282f701e207720e0c02902e601240b781691d66006469788c31086) (q (ReplayFast.packedGroup 6 0x96c6a6821f23e20b6438c824907f610bc12f8f7e80f30144b1c85712b6e264c51e8f7e806f308c120826a805701bc000805100560e8c1ce80f9021a0e44a28876104f2053c01b9019206a411c78686a9107100deaf99451290a04d42cf803704121e843b3815f21f23da48bd915f00f20474129415f8b3e00dc104879b10da057c1269145101643c20afc9911dda3d52095cde50b5e300c8a7410d80562754037800100560e7407c810d029605ac0b884df00520804028812b02be06a40b2819f07f63d4cb3f88f4835305ac0b882010fb60854697419f82ca0fec1ae83d70ade1b0a0b2c02906121c9413d415f84023d6c7bf825504be26b20a7cee522a2412c17b9182825704340b5802905620b6466683091f6104361ce8051237a00a40b8814f0d620094181810d12761c6412d8553085e048eb418f7e821b05c4028814f004a1ac4905825b043e15e47328f7e81f3138c15b85a704023924028843d10421b9c0b8816b029e482c091826480570004110800100de001c87a9175070a3b740159043006e1bc48bc8f9705520dec6ec402b80de0004003917700560adc0039043060601861208f64805701bc000800722ea45dc2c78edd21ea0e148bc8f97208600dc1548cfb1bb21e7c43e83b88013018403683ac800f001c34d84b700122d4c15b88211de23d5a004c00700120adc5a9400980a21d84003869b096e00240158f970dce28d2015d20b1b9a2002004c4b70a82001c25b81111f2d001e003800900560e141109639005212dc10080510ade169407c857f043e51b40f8817b003a0744666816481f31694014805124323ec46668761266900ae25b83850442044413681c08013001c1c281110011001e1008221000e00ac07c84b700a200a43b0810d0ae604ac91c8bb302be24b41368deb041e0d340678f7e82bf014472383ad276249fc1ab8709048904ae11080070056043425b92671c96014409583ad06ae4bac0e8412b8ade01443b0802900da0e041a680cf025651b499a88c7199a05ea095c3e91efd0436086814b00a21d8410080f92c724b3c095819f24f249340af92b505aa51b20cfc20101f201443b0810d025658e40a584b724720eb4028876123e258e425a84a728da114c1f489cb02f2217c18b8477018904ae9679639029612dc10080510256391c8e2837306ea49b425884b5043e114c388822f079a17b2095d2cf2c72052c028815f0b7e04aa0afc4b7075904ae100806d256a3634756410d80a21d8410081a901f312dc02885a7056e009c379867b0e2a3bc4af486471eae4cd47259267026e27744f581c321ee4a24669402b896e00242d38111056e4b2c77883ad0402392cb4792b50c321a52004c4b70d7d001e25b8051000e1bc43b081b2800f0ac415b8299290a17bc1108009000e411c87c90d122f63b8431e847704c1001e15882b7053252142f782210b2200ac80c8bf12012411475284772842067c313807f112a223c2d687d310da001c175402b8b220ac414c9485044200ac07c85cb03b621c475d8edf10fa18f423b8d7680573afc87b94c708ee00aa07cc2210532514407c88950f46531c38f892281f315a447b40099dca460c82590fd006e076ca638595091616b43d0879b0ece21b403f8007ab5a1732000c06f03a612dc07c800120f241f47f785910d4e002483586bf055229ec11182b120d218f4003907b290a41dc23b802b033e08247d3803d073e512478c400780023fbc1118241000d0026000907907323abc1c6907100c60e1407c907d0d4e3fbc25b805120d61afc1548a7b056200240939639079204ac2b7857712c205bc60b400985520e6475786a720e611940af803d000f158c78c400181f2001c00081b5044600242558d63062d002625b8f9705620a6465b8051046e002431e90d3047a09048418f31021a1d5a004c4b71f2e23dc2d881fb111a225444787a50f4621b46ee85c7001200f43ae8861049608a42e885f3215653047b54237a032107480441b581f212dc11b81b2820f0c5c041c0290ead000600380f9096e521435f8f97044606d40008ef114f6020c543810722fe458c73c9170820f041c1549041208a39e481f4107a1e643dc73c90f08003521414c82b1000245fc867841d21ed000615882990b4a16c408390d5201242ec16987a5147e0e146ec945100010b4e4358d251121041e14c85a5020e412c87e8595057a0b4c3cc8209007a51447b642d38f4a15f4a329150820f16c423b863d1a4a067a003c0f9096e411c8c1859f05a6521487c8f97020e45ec15482b108ee4344a1082bd111a22543df87a3000e355a169cff51bca028c9998222846f0ac41014107a30643e435f8f97295103e608882b70b4e041c77880f920320e147f7900920820af42e782d3206908462c7904881f30adc7788111070a169c083823701f2088c70282d70b2a1ab4b43886b0ff61e9418180012ad60a6c19b4001800200f4747821085af0b5c8a64337a196107c86340f982220b4c15b8ef102220e142d38107096e1bcc07c42d3873e088a11bd06b0b4e0144083906920f20adc77884b70d5a0a6c53d926f2652053c09186f320e641dc28484610da5074e03781d3046e0b4c4ea8111209628fc19b43039962466a16bd16d09a24342169c7b9046f45d483a90f5208645e42d38111056e3bc40839169219a) (ReplayFast.packedGroup 6 0x46dc4de89bf018a351416e813f0272035c06c86a082d700a447e80db189a2c3c061816b06de27449e4851f018905ae0148c4d11fa06ec62580c301260094afb816b188e07049758bfe8383310470392c482d706ec62580252bee310401489a70a562ffc41e80cf060e48c44c3816a837700a447e80db01261834626872711c62ffc97589d11a8a3ee2081c2e313022614395802911fa079c192932d0fd206dc06b80d90f161dd408180750d422bec0628139034506be4d3802911fa31340d7826d171206d4945877505e60c1c61441b580521d7a0d7c0290ebe3134a938ca1005223f40f389ed13de2cb4981897726321fa40db80d701b201d43c581a301cb1a8409c80c48187265405c8e96812707840f38b0e804b18040618025035e5afa012c6f11422009435f8f970126030c13b80e5074a1c8c5568601190602f40d4403f807e411a012c6f5004906a679c8f551ed23c3410c8f6c807f07f48254025807e09dc390802482df04ec0644025807e09d431986310c02337c25b8093004a352c0b7414b9a1a052c823416f812e49d461f957518fd024e01f80c30126337c11d40938186232c2d2838506b600fe01f80c3070a024c6c9403f8c020a5401f402592fa501422487fd004a13fa01fc601007d058614c8d4f04f20494168403f84ee033c06183a900de09dc312803f1d62053e7aa8e8d1ed231844a8414b9a1a250481a4149874212b425182728187053c30a80c304462aec0a440c3829e185439a85ff029609dc00c806307421b5451580c30dba35e42e08454829f052c39a814f0446018c1d08a0e829f052c2ff89b91af207da0a5c14b012e052c031969704ee006436a89a8829709b40a78223262a052c28b414f875e088c300827700320cea0a5c4a72bca18544d4414984da51b209ec5951a15044612e8fea80130e7400440618b4a4bac39b81111cd2543417686051a920e8ca4185dd100a01844bd822282234bac98d4109947e014601480610126512437882b900a2169400c8109080e17f46cc8f6f14f62644777810b0b8a411c8bd918321a23f5424281a10291042e5058a788213018498d40938c024c6a030c02901ca01841d186f1073a03bc15c8093250609a46f58846812709ec049822281cb180414a408187464262030c6f1057206ca028c0510de215b2028c33d005628fa00dc029003500c6018817100a2044435f4051806205bc0b881c5005201840288ef12d1e482c96585a700320eb438183830cda1a52028c031038a00a400c80610b4e4b2c337869502de052c0b88051006e1504111926f096a4ad41e5927f2d1d018601881710d7d00c6018967b00c2014401884e30d7e19d435840618062138c04b8e4a8063018495880372d7600a40408015002e00c4028804f009605f446484b709b6039408594cf057215b47558435027a2f2c5368bcd17a22f3c5cf8bc915d213ec0f094d101ba22dc39e83b1021104f60a780370d361794611859f04121e7c43e8539292604f46d4410b82fa232407284db1a22042c7558434821705f42129647250600dc3fe83dc81cb1c640694081806e56dc5f3831480c3067c0728081006e018466f831480c323248f280370102136c22d928303520184072869b1a9e042a030c12d01ca00dcb5d802900320ecc030816101a506a628494010caa3832085cfd322fe41148b5859f06b10396040864d285205dc33a86fc81031afc0be804b2cf62f9a030d5c723ca4aca01bc03709c61afc89f85a701ca0144030948506ba025c2a08e4b0f56025c27180290032088c95a892d04aa05746c1808081cb59ec01bc0370d7e04442d3835b02f900de26d80370352039446481b5021610d41fd8564836b403cb238be707f640420d4d429201e06d2072d6392b2604442b783fb201e565201bd43d1ada37946b6833d287a00047b784db01ca1a6c01b9049206a3c342c791ab03523a9201bc59509b603946b6833d0d3600047b780371e7243ac0d491ab1d7d00de6b6833d00023dbc2ca84db01ca1a6c0dd8ef71eaa0a9c8d594cb1d1a50a401b41bb9ada0cf40008f6f0b2a136c072943d0d3606a412081ba835350a40d441bba29e46ac771403789b6403c01b8385036a042c1fd831b0aca181a085c7ab2b2a042c46441b5acd6509c1fd959c806f0e14a1e84db1ada0cf434d80e50002353c7b780372cd6509c1fd858d03523bdc7b48f6b1e1a3d547b68f5d11c235542d781f9065e174c3cc8f6310c2116c31e8f308353509c2b9858d2cd60fec1ef8d6d067a50f40008f6f1a9e136c072869b0352411c7c69049206a412c81f85af1aaa0cbc04d85d32082116c22b81ff17e2139c30488628353509c2b9858d2cd635b419e943d00023dbc6a784db0d3609047eb91851aaa45bc2978456806f136c1c280e5287a35b401b94c4833f0cf4000416b983630a41718bf482cb074427290f482bf11cc29e413d8e12128450a412f9e5e121c2a4411d80de11a42408ba722e250b453e410d9ed60cf4912923111560f7c021813529f60e141a48ec71ca23d9479a83a881f355a4314407999de20ac22540658d9604f4097845e80c3014415a4009873e088c00485bf256a10cc10f4007844221a2000c06f000200ac003806500a256dc8e39177208615c403081bb1c4d01964ea96390ade0144adb9593005205ac3b0807900ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa8409c8479002f1bcc7b3400780023d1c77b800728523da47468f0d0b2a005c7aa826b00ba364479c40179e723bdc0038f4701d6005c7ce8f63023615941ef839d01ae3dac7b48f0d0b2a50a4746803b054e24340de946b00ee1e643d08f670016016c8ef876702063c647ae95e50ba65aa206bc0071e8e009c02840079e1a3d1c7b4813f000e0a641018f4e800f3da47b6800701ad04fe7b680070336035e06b80011ded001e0008ef711c23d1c01d87a10efe0ab42ba8f63027e057424f826b000e337c7b5415d88b6349c7984007827e000477b88e10f323d1c01d87a10efe0ab43cf887d0aea3d8c7aa826b065e16bcb3583df000e3d741fd8f670c2219942b585c509e9001eb3583df23be167c0fc85d310c218f479887d909ce51640038f24827f0e140008ef711c21e647a3803b0f421dfc156859f0aea3d8c0fc84851ece0c6ca1e8f5d1ed60cc42e9813f117e127c78c845b0b624bc4798413f870a000477b8f47090a3d9ca1e8f6b11c21e6401d87a10efe0ab42cf85751ec60c6c7ae85d3066207e47aa826b0b5e218431e8f7f1e62001e17a800681af3db47a3853b1eca04fc23984851ec63d9c06b8f6b080e0a5209fc03b03523db429d8f651e8e00ec42287a10efe16542ba8f631d4e1c6c74640d79e8e00ec42287990b2a07e42428f6706363d7419885d3027e3d5445f8f190b62035c321413f908a1e642ca81f90b5e532c06bc65d10c101de79c8f47027200ec42287990b2a01c40fc8d910d8a01dc1c2826b17ce005c7ce8f63066611b43a380d7030a3f6a09cd4370b2a3da2081c31b07f63d8cb23836308ce0e147468f65240215947aa40ff84aa214207bcb2b193a2da428f8002801f003c1788c9c801f549c0148aab01764cc49968b8701ba32242a3831d001e0384072400f80522aaca93800f036e000c291896c801f00a455580bb27ba03fc038800f17664c52007c43303e20f7c70e8dcb24e6065415f800e81c301d41098223049608ac07080750456030c0728213050e056c9d981f10e3203dc00a88431f7503de109828703aa088a072cf0300ea3eac0f880f70122084c94c845b27661c64014806b01ca040c09f93df01aa07340ae82e50272322a0aeca91161e26546218093020a1dbcb2787852796311a09fc07525320dc412b88c682730b945568ca10ebe4de2081c0f51c3a0dc446340e5805201ac9ee9006818708ac03580750a8e0dbc06182131f560394014929904fa083c0818e1d044a04e4aba82e503ad04e6548953918962c3c4ca92f90fba4f9c28785211836311c9838c3e8207401c1728a91189626543a88c4081cb01d410993b30e32151c0708deb1349038603a821302b60a1c035820f27661c6494c808b1f7614fc1598f9681872ddc5c49575098e02b2035c06b01c2030c13680e52aea2dda072cb831711030e07080c304da2e12070c0e101860dbc06d827700d603944bb8b2d164e24dc59440e586de31346228c49098207a42a888590ee6265408240e1818601ac13b8a9115522a94aba40c380ea056c01282772bee09b406180e115222ab45278aa10e560b940f180e30c1e29b419287e1248202a41288a8904160a12070c0e125d63f8a070c0252bee024c06d81050eda4904070820b1e0d038606d82511bfa1bec62089771645030e52f8b7717122dfc481872b13b501ae03a8c9904361a5c7d5827701860dbc0358c4d16ee3124070827715223eac5bb80db0d2e326410d80c318922c3c07293c90a42145461f8235188d039613b899481c32a4464c820b18823bfc6fe84b70f76216ca7540c3804a57dca40406b80ea326410d80c302ce47c4246802504ee1cd4b258319244638cc50c806b0cae09c41ec858d0a5e033c7f18f551d1a3da478680e105ca0bda061d66900e9024698a83810b764c7203ac0751e0201d401488fd0172040c0d7407582d62ddc1368c4b00522c3c0618bff032601d404895e913a214840678f6680eb12dc01480c317fe064c58788fd012605ac5bb8bf7137a26fc4d3830d01ca31240f8873709aa0314622852302aa04e41b580d501ba01d46208f1f0c421dc43b789cf106a1e1497480231836311c36781950a5a142209cc187060e306a03ac1b701ae036403a86a1027210fc0d295770505039625b8c4d137a26fc01488fd0e52148429b93c9036e035c06c807501ca547a061cb0f005223f4049816b16ee31345fb89bd137e26541368c4b012204fc620937f13a2057425b94eb0a6e030c42a88590f0a1dcc08281b701ae01d41f980c5027206b20aec02911fa05ac5bb826d18960244049899526fe27445878c4d02ba53ac29b885510b201c43c2877302fa041409a80c5036e06b628f81a482bb05ac5bb826d189602449bf8d4513a104fe6258c4d17ee1a0401488fd0ea20374624810503e222f43b8876d018a12dc26a8835102e311498b81550046126c1d88c47087240ca061cb0f01261a044de89bf29d614dc42b885510b21f243c28773020a06dc0dc80d701b201d416686a10502046460d81a5260e212a048c09101862742048c16b16ee00a447e87370a6214b40628bff0326311c0f88b0f0c4a00a42fb80cf0a36310431080f5035a02440ae8bb309aa0214045822104cd02460488c4508763dc2061c029189a23f4061850f161e4b3442a88590f0a1dcc8fc802911fa) (ReplayFast.packedGroup 6 0x22e402282770c4a25040a7c3df019d04fe0129049007a04fc4ea8fd6827f0094824803d067a09dc09a84011d823e7209ec02521f504ae0128113209204ac8c2813d229e01746c890fa827b0e746a8807e8257009431288e112c61e6c037886d1aa6453c0af88bf22dd049e0388385298a0e5c277806f22de20a46a8917d092a461206bc02500e200d431285b1016e0e14a62839700de20a46a8917d230a0ab424a813d22de1a6c1b3849f2bee139205bc0350d2101fe012803b048243ec0128de5004a00446db833d000200ec1208fd7054e00cc3128113121a0bdc3d0879b229e1dfc436875b22ee01fc05c89671be645bc7a290d280ff00ec1208025067a00047eb82a7002236dc17b914f0c4a044c486879b10da1d6c8bb839d0f421d9c1368f7f2d0636c406b8eab2bca08c41e9884880b300ec02c88730ece02f403f405987be009408986250b9a354c02c9019206a1ab42b2904280b300ec0a680bd1a7100f601d824100b2004401291811fae3b8c1cb803d016e0a9c87d40b79fae0cf401d94c31a1a0fc423e83df245e22ac79a917680b302dc19e8011004a00ec3838223024e09048c290fb007a04e41d78fd1004a45bc19e826d1efe5a0c0e7841322c2143473e86f3064100f6012803b0482460401e826d0c4a04ac7bf8059124904e601282752bca589c0354127804a049a05bc33d004a004401d8223016e049e1c2823b0f22579205bc03d004a1894120918112be43ea040d6951fdd0046012803b01020e1405b806f0002012c11080d7020600946f281130076053409380108227165410840118b6200ec012814d1ede18942e3886b10ea1e8c008805fa09211047eb4011a3be16c40fd826d004a3dfcb418385007609041f59035207e0cbc02f809b0ba6563400884e70886044c1e49040824f00946f283850d522f9c255410d804a040a05bc02500760534040833d047600941c296970c6a1d0c3a09625199a37941108393016e410c0b98f8d263a043406240b7867a00941368f7f2d0648c401d824122ee05cc7eb80b7058d043623884e5093e410205bc02522ee05cc2728fd7093e11c48b74081810209b4012803b1efe37940a69683044248bc06b80010b6204341f54081804a33341368625007601546f2814d2d06088406b81fb0b6226840378001016e0434824903f0b1e0cc42e994a110d6218431b8275024e5894040806a824f1c2c1ea8c8f069a01aa086c0250c4a165412087491fad035e0ef8fee80ab00947bf403b80aa3a3401d8025000e0cf406b83850476040eb4b964a81af00ec0128f6900aa3a347bf82211e3216c47b58625000e3c342d081f9067a0cb466394a107be48bc45585f510d649cc7ac886105ea3d8c3228f3080ab00ec31280071e1a168419e872300e2015478c8f6929ba2b0a02ac05500760094003833d1efe22d47b492311c750156038803b004a18940038f0d0b420cf439187ef0ff21fc48ef876910da3dfc7b494dd158617342e4807d1e321a6c13a85670b56002c02a88b51e723d74918806b00ef0ef420d952a80773ce40038f0d0b420cf439180771eda0aa4104879b10da1e7c3e880171ed2264411c943305ce3d947aa82bb1f0e3ce47868f69132200ea03bc077002e001c19e87231e723da43788f7f2d060bf40e7822124623c642d880291fc209ec7b2818d0652248470d8263029101de3788017005209ec7bf822300eb0c142544059ad0648ba00bc007067a1c8c78680171eca01d47aa838700ee3bdc23e8d690ff21da402c92011d1901de00380751eaa3c342d0833d0e4601dc7468f69091204e203bc24b002e01d47aa82211eca3c6400383871e1a48cca6c87a9091a123c3fb8f631ad24dac23d8f6c80eb005c7b280071e1a168419e87231e72016474683952d463bdc03a847b08ea118c7b68f671ec638d42198f69075e1eccaf28f1880eb3ce40038f651e1a3a341ca96a31dee34cc35b8c2f05363c647b68f310426469a02ccf39002e3d9478680071ed23fec77b804900b2088478c4059800e3c347fd8ef70d5a0e4c19e87232ad60a6c3b08f30802f005c34d824b000e3c342d0833d0e4601647aa8f69286646ac4358e8d0f4a08849198f1880b3005c12580d71e7208ac003833d29ba088c6f5806d0b7e084c12e869908663dfc2df8f0d000e0cf42ef89310ae6168c7b68c2f090213c402c8f66802f040c79c824b01ae09a47868007067a3da4a6e82231bd6084c03a810d1dee005c1548f7f0de23db200bc007067a53747b48f391d1a3c3439188b3002e3db44c884f100ee049c24f8f6708b236d200bc0071fa23d8c2348016821b3a340038f0d0b420a9c2208d9b1a1a1e8424384830fee3db47b386ef0219035e0038f0d0b4208840b98f391ed23c6477b82a7088216c46d087991ec61e9424f820d057a035a081c24b000e0cf4134810304763ce4072c0e10186039209cc007067a08ec7b48f551e1a16843918e8d029e46ac900805d05ee1da467282990ff20f7c2fb8d691ed6197c7048f6c8207001c19e94b88077001c7b6859d008a0aa44918d030f321e7c7aa887d074200ec277849f1e320cac06bc45b1e6101de15484810a4900ee7b68007067a3d8c27894a6800f000477b80071eca00ec7b68f0d11c23d3c23f879f10fa3ce4355866480773c340008ef7000e3d940138f310232)) (q (ReplayFast.packedGroup 6 0x94600c88e6849b00644cc4249803224c2010c029004108e60148334846f00644b042358032256a119c0292b5d08c600c8956845f00644a5422b805252c2114c0191279032601480c8844b00a452d421f805229ca10ec02914d108660148a6a842b00a45364211805229da107c029151908360148a8e841700a4545420980522a22103c0190b1508060148a4483fb00a452c41f7805229720f9c02914c5078e0148ab683bf00a454a41db80522b2a0e9c0291545073e0148a90839b00a453f41c380522a9a0e0c029153d06f60148aa8837700a456041af80521d320d6c029159106a60148a9a834b00a4559419b805229c20cac02914f1064e0148a82831b00a4556418580522af20bac02914c905be0148a6e82d700a45234169805229320b3c0291495057e0148a4882bb00a452b414f805229520a5c029149d04fe0148acc827b00a4542413b80522a6209cc029153904ae0148ac6824f00a453a401980520062091c323123e181a089c5b3204504360f991dc82073f14103838707263f1a07cc02902dd03de008800e81af02f40608a5481ab03540dc8d9481a3009466640cf8a3e02b2007c00f2652327406880d700062cac0a080031656147c0148aab04d224745c381ab01b61e0c05480ce81bf1cfc4db40d181ee312a007c00319422cac0688c4b001e327426392aa801f2cac0688c4b001e4bac64040d19656000c0688029155607841848bd104d22e1c06d830529ca309c64080a90f062072068cc9d01a2035e1848bd081a3000c6508b2b058621543c287cf019f0c1461340b78e66266418a94cf2bce1c344ef409b92ca009c40c40818c2215ac27a407f872601ba03bc047143d01b67f7849d208d01ae60f8ee280bf079c07c40598132032201ec01902d200f202ac0252c9501260b6817505fe0bd41f781dc808b07bc119404385ea111a01ec049099d00e62818f27071a0642019d6af08de121c7e74011802200946f28011004a09b466680391fe900b61ff806e802309b4008802500663dfa008c02d008602cc019802504ee033c76083df00221edc15b919a8023009401e8011047a01bc022862500aa11f423890a521463e746fb88b9054e052a02ac2c71bed00b60218033004a515442f803d04ee2424008823d21420f9c2e9833d00023e64383804f00aa169c08986251d82592c2fc83d52d4221dc31b802d2145015600c947d0a15010e02180250e49010e0218033002200f413b862500aa275406783df081201bc7e487f110da08f406885cc80ab010c0198011004a09dc3db83171d3e258c03740438066010c19e800104ee00440128e9f0f6e0c5c6fb8db310bd010e1c28011004a01bc43383970086040c02a404380de0e4c0218277184a033c9e383df02761c1202acf2f05523afa021c011007a08f475b4033804a333401980398a6a5302019c011007a090401d4011807a00940898625007200ec13680111d4a00cc021806f00b20e146118399208615941ef805f207e026c2e9805500d621dc2fc406b8aca0f7c8ef83bd083657941b38b0b1fde410417a805b191a402202ac03900a9017e01c826d004a048a02cc04300023e34037803900223a9402c8039007600447528033007a0094089862515863fbc02f85c9047e21bc7fc887b116a40fc2e985f880bf010c01c80111d4a189401d8033004a044c000901915863fbc03785af206a0b0409c404380720044752803b007a00940898625067a59941cb8887101e08fc3f787f11fde3fe48ef886d1aa6172445a9019206a159c2d5903f027201b404d8076807300e40218f8d04ee309201cc06b00863e3480c86251d4a000419e805f00722504111903513aa0ebc09c404380fe09dc0218e9f00dd010e05b806b0c4a010c06b83df0101035e13b80ce816f035c05b806e81af20a403f40b784ee053c312806b026a1d3c1a3803c81030884040407f80fe01bc021803d07da01ac01e8625068d01fe822807f004a169c05b864b07aa592a05bd045007a09dc484903f07ce174c03580250226189482085f910ee21e4411886d12e2227a03fc06b007a009408982770c4a412c05b806f121240fc2e983e700fe17e4820849710ed02de82581350086353c06f407f8ba60f9c1a185f900de21e44368d532942173481a8fef0d4e22fc821406b807a0094089870704ee18941c2806b00fe3a94a018397073224240009043207e3e342b28d6d1aa2174c1ef9045209617e443b882311aa410424f94b30ae6280a03fc385021a01ae1c280b3004a1c1c45c8c23206a0e348218d21285235b4a88405f867a00f40128277043a35841f6403d804a4124012803d00be00047eb405f804a01fc771806b00be00f40378595025602dc83d407f80d6009487d805f007a01bca148221000227646a78de320f501ae01290fb00be00f403785950c4a00047eb804100d63b8ca148221230a147483d406b807a01bc03f8025007a00047eb805f0b2a049c06b907a80bf00948bb803d0b2a18940358ee321f6017c3ad406b804a45dc01e85950c4a088487d907b0d5a16c42e3805f90ea1e8c000805e807b0094666833d007a04f409f93c522ee0e4cb518fd704ea01ac2b183ae827f00f413b813f0e42088a09fc025027e0e5c1108ee2827f04f40ae8045004a189409f918513b225220aec025229e0cf4824803d0166) (q (ReplayFast.packedGroup 6 0x1bac02f854309e6081a02fc025007e0e1403280050bfa1c646c48222807f03e436f86eb001e031c03285fd007e0bd44c5831304bd00fe063806507be1bd4378801700be51444ea806f1eee3f0c6868dd1174e00fa02fc0c700ca00ec19b92eb264a01942fe80f90dd61bc41268111001e1bac012805f060a09a4173405f802e003c03285fd01f21bd437584b700be02f44b54111804a00ec085800f00ca17f407c86f50dd61bc400b832702e2017c35c967b09f60f6c99240c7801e1bc46a78001002e049407c86f50dbe1bac01281090bfa0bfc38c8d8902e2010c4ea803b018e406482590451fde167424092e70fe221b4448904682130094033950d112e15740b081c51c6231da07cc6f50dd6180c93a8066818f4c9415489fc80a300942f7805080cb348408f405f804a098c10d897b04ba188a007c429001d00ce037803300ca08ea028ca7b00be01442e282f280bf2bd45e1819517b61cac72a405180a205ac10c90170335014631488890eea017c5738bb903c216d2007c6f1001e0144036400f80a2579413c81090476005c25b80250bde003c10a8bcf10ba2f2205ec8fb174255d40c54087804a019c1ef8017096e17bc1518a7b1cee400453388fb017a3152028c3f9002e138c03383df010e031c1c2827914f60d0c68681d900020142063c0c7004a1b5c2d1801705aa1b8c08881c8810f1bc404340c78b46005c01282d51ae5021e1c28017010e09e406383df00ce137453d8d2106362642063c06f04f239ec686900920963fbc4c69046810f1ee400b4063a4ce211a00bc6f10366021c00b8063052619441478025060a0c344d44087802e018c1498025010e07c445e82ec810f160c036c0050445018e092812900c605f4b2d800480c7049484c4017802e018c04b921880c739a4033802518ee0c2c14686cf0c0617f412986eb0eee081a00bc0170e6e018c37a855a80c707c400bc005004a088c90c8ffc800b00b403380250c061bd42fe86f11f2e005c184830701e20ae4453944d0009005e033802d0de23e5c37a808714f6353c0cf802500ce00b4378806303663e5c06386f5010e01b499980172b7e06d44e08e330475018e06386df0dd6019c2fe860327ba188403182be80db031c01286eb00ce1b7c37885fd0c060074110826901e201b44e28621057d031e03386030bfa0094110826318ee0c14184802d0de2031c9da81b2818f019c37a86f1004a31dc184802d010e353c7d1406d80ce0f7c1c481d91a9e3ddc686834300d902f63548560805b1bc404580f900ce17f430182bb02e61bd466f83df082222040ea802503b200b46a7803b0262561c327833702160d0c1a685c50b0e121c8c14067817a031c033803b018e02f408e86f102e6337c0ec80251a923f8c175823b28ba00ca08ec097018f1bc408e80bd09c6031a08fc31b0075031e06381179a4200ea063c223004a047405e8295018e26a438482ed022e31dc184831b018e058208bc2230e221c24109811e818f047401295190e32176c11180c71e760c34182889d06120c9c12e8d2105da02f41d48f8b085a37b416c88410396045a08ecd2100760a540ec811d1fc60cfc175411d804a0bb401d80bd052a076437886f51fc642d4a018f2f1a7e0aa408e8586828f271c77c8a0c817b00946a48d210de202f42b8818100763e5c086c32d005e02e40d240bd8de21afc690810d004a18142ef86f1007602f437a8d49057a359c1d78f97074a018c0478285049e25aa05ec0250c0a177ca868d4905da3e5c05e823b0bb23cf4acb84330442326463b830506120a440d940bd990602f40c6410d867a00042d2810c815702ac490407987424f72020c19709f23bca016c005061e0d0c1a48346800b13ec6a78005008241148259041208e164467783330c76046c4468893111e01e43bf87f710da139c27488a9207e00ec6b5904904423fbc0fd85b10b8e21842f885d1037e00b49134041800a1b042ca8005008213ec6a788450f421dfc1ab91710342051c8bc435780823cdc422400589f6353c7ec8fd31faa3f3c7c685910a72223444a88230f46211470180051ede01bc2258fa109d23f2a1a6c3471fa90d0e1a1904686933e5c6a7830f0b2a068435490f3092a43da0d0d17122fe0da40d0873b00750d1e6be8fac868720bc80c433ba212443c7d690ff092a407a080d2311a3622aa06bc1e7029d02de31784cd020100a601480d68033006405b40598052016201ec0290079042e014810a830300640c041638032058a0eac01903a90ce6014868a810f0064043433780523bba19ac0291fe50cbe00c867082f700a40bd40f3805203ca077c02901dd0cb6014855e865700a43f9432380521be2190c0290cd50c6e0148430863300a4a5243178052124a186c0291fc90bfe00c8f8e85fb00a480242f38052401a178c01907690bae0148e6c85cf00a44f242e58052278216ec0190d290b5e00c8fde85ab006472442d380522a5a168c0292a610b360148bbe8583006469742bf8032301a15ec0190d910aee00c8d98856b00a45f442b18032144a150c0191b190a6e0148fa4850b00642854283803223ca140c0291ef109ee00c8a1284ef006478b42718052265a136c029156109ae014899484cf00a4742426580523402131c0191da109860148f5e84bf00644ff425b8032279a129c0191435) (ReplayFast.packedGroup 6 0x2dea047c0110046017c01084b7011e000c28f81410a96215442c87850ee647e2047c005002e0c5401180878a1e4be2014c0170e660914073402380be008414c84b7000a005c39984230616143c0438b291636136c2a28b4516962c04342815505be0c7c3f287e9106a205424d802308722d4499d8245076200bc19f802907e9021e3998005002e008414c84230a1e017c25b92870a96215c41a808704ce00bc1228b15163212dc26d8545162e008c57c4087896e017c3998005002e008414c84230a1e4a1c0b4854b10b21dcc42b8835245a4fd40828ad5162618844e585930cfa035458b4021896e0064010808715ce55d457940878e66001400b84230a1e021c0089000810f01b45b492f9043101b61088bc100c71cbc0664021803212dc002801704ea0c1418a850f04d200845b28af304222ebc9aa8bee8043005c399804903ca00842a5821d03fa214c58282270faa0c6c9918245024d01260b58af51f722b3a010c0b925f22c145d84019aada138c00b94cf0e6612b43448005062a00dc61c82492bce27cc00880630092006401085ec80c70524755401989c6018c00b8005062a00dc61c89f300221a6c02480191ea20e3c281819108de340c7214049860e0c2400b80ff044603c402482b880c712dc00b8005062a004428783090006006c169957525f22c5202ac315002f018c00b805480c7021c031871101a5018e00b86750446482c33686730e66009c9588fe7078209a46f5842500c501561db86b502f9005e0368055002d01b6339866d07aa005e00b86b501a5005e89f8016808f055c09940178cea005c33996a7046a49bc03680472666020c518406d8ce601b404b835a80db19d4379801724de22ac20c802f012e01b411d803b01720702036c7330b6e4d34b55806c8113004463b40878cda19cc1ea805480f3056c41d406d8ce6058a033c4d90a0d0186929800480a7001466f8e6880a30e14091404b870a181a015c2ad0c2100962658526802b188430f85d8800f001c9a8806e801f2ca405c81bc800b1b7c375802500ce00542fe86030056096c0078005061a088a007c015001e019c0128c770c0617f4015827700960a2437a829907be0e1415d8051033e01bc73d8fc31a1a3c4406240518056136484c404b8dc61b5c3bb832e802b0c24007c02b00ce003c012801518ee188415840158de2019c015800f0bfa012c301805106ee08a41bc8739057e005c24f86f5084e40cc2168207094a09dc1828659064e04b40ee8197002a0284adc40518056019c012800f27ba31dc37883052ac61ce470c85fd0c0609dc36f89a9064e08bc64b828f0b12065c502802b00da012e00780250de20ce2016c3e32dad00ae03380250096014c0158309060e31dc1198433056a0142015c06100961bc404780c700ce0e1436f86eb0c0617f437a8025005631dc15d80f500f2188421982dd04be150c2028deb0446021c0b09325096e02f2015c2690096019c04786f100c2031c37a805313aa10441e3830502e200ac016842b0242065c4c9402d80ce17f430186df0dd6097c04786f100960184063802d1f15014e02586f100c2023c06380670c0600ac01688c905ba035c0448327060a5a240bb873d1f06055c0ac82a104f61eac20280528113019c025808f0c06018401688c905ba035cb2086f50de24a0c27180c7070a12dc36f86eb0bfa0f7c0128c77061618844d5825f0a86219418080c504aa02247a140d78dd600941848c770c42150cac340c7804a0e74077408f80ce1bc403086030bfa0aec272408981123f647d6829f1f3e3e541a28e948113022486a829d0b7241b41a28ec481130a9415585b91d720d1483340618dbe1bac0258067004a005c184830718ee03d43108061086a1c4c1744061804a31dc31080f50f5608cc1fe8f7280a30f1c160404b80ce003c015802506120c1c178805f00c2012c6378c75035231c46358c21163a145426081f4809700ac012804b064a1fa442d808900a200945ac89371699022619287e910b600ac012805116a9017e11c805e80c3019c007830905e200ac0308089011e077c5898c5b0163145497c408f805617bc3058d1d211d02262f78c731636317409d87270c1603749d5406180ce003c178802b0bde1cbc98087e90fc21f9c3c587d5110a0184ae9800f060e2cfc61681e3197e061c05c9217034609f409a958680c355d40d784af026d0146028812b2d1a06b2028c0b912ee037466089331985012e395873119c500ae0308067004a1bc436686eb018e0c2463b930b0056012c95a85b707060224111404b874a0eb40e3804b011208dc48a402b80c2019c01286f1018e0c2463b930b060e060c366805101ae023c19e81c7074600ac9418914811f3ea41d480b1011e022414382510505035e0308067004a1bc4063830918ee4c2c1d094ba818f01440338025002e003c1e180f3219240cc1d0839d106e1402030c06100ce1bc42fe860306120aec272801680c3019c30185fd0de20aec366802518ee00140288223061a085c4d5954d0a11017e0f580d7064100b604b802c80a314bc033403fa4824eba007c017001e1bc437586df0dea03e401f838500a2353c084820325d600140b884fd0b6e38cca97826e80a300fc1c286f50de2009402f889700c201441be823a80bf00fc1c28005001e01942fe80f90dbe)))) (q (q (ReplayFast.packedGroup 6 0x2f3c26c8beb17c619fc450847300c6126c24c8153026d00c6019801b004205f200dc0f10422006c5798a7b0e4e014400f803116ca036c4bb4031842203c4028801f0fbe1f9441a801b14f600c403b8bd927ba571404a835f0e8a3fc203bc21101e21c9c72a8af280a32bcc025c26901e208445b29355102500c6019801b14f600c402590f513aa015c79c404b896e48e40eb403184222bcc0f0813501e2007c39787df0fd21e2c02b92c912ed006e018801a80672f8c0198071015e0cf4025801b1f59012e0388135004202f2019c097179e03c453d85c521f1006e41680f104222f3c00d801f0fbe1f9441a8033096e136c0b9920b292202441af8ff08067199c5e7401b979e037c5f5802121ea12ec00d402f863a0222015d299263a009c9474007a5d658fc39b927525be17ec025802b00660144017833d04e2001a017c73725be10a4015804b0bf649d4043852d1a421bcc0174051867e01442b2806e80973484175803a805f22ac9188555005e040439e85811d1100be4e683f100dd00ae0f887370aba14b4019802b265217ec96f8087005e0d442b2883f2926012a017c0e70de601dc0178bc716ba320a03bc12f00dd012e073802f18fa31ec21d8fce806700ac39b932903e217ec93a963f25be021c9cc8d0f02da08ec03b8033005e320c1328fe31dfa03ec1a340338e6e4b7c9cc92750a5a021c9948429005648c4b3386f306a602ea015d37f0dc20264975873725be021c184963f0bf607c49bf8081060e00cc01585b7011a0ba2019cd210d9600ec1758fe3006659ac41f804a81331bcc9bf40818e6e592202ec141034d016609c92f901e5013e06380b901ad00ae9ee8088801710a40024003800650a4005833d00021d3a005c02b033e000c6a88385009e03aca148d2107fe514400591611f963b548788ecb2289002e0cf8003004e3484027822b103200ac0fc80eb28520ffca28833100163b8c7708ecf1d76166c2e982470b5e1e8c3cb86370c8a3b6c48a8cb108b9002e00180270056067c6a88385009e03ac690840928a22064005800d0ed60162005d45100ba453c8a5914d1f8243ac2cd82471b3636448a987990a32002c2a6405da8a2017417b8059a30234d47ea402b833e000c6a88385009e03aca148d2107fe3e3481f8ea5206a0cc402e802703fe402408c80990d41000e0019451009e041a001c33d00023484204804f28a2000c041885e8007013ca28800301061eda001cd2107fe0f7c0279451090a04fc60082ad11c21e643cf91df10fa02040019161027a4602001c4850006238402c879923be08f401585f30c6e020c6588d6f2141020624282ad11c201643cf887d0f32477c24a813b22de39342e983bf010219941de84eb0c160e2c879413f9a420ffc1ef86a3207e174c09f904111aa13a4413880d077e026604c82d0827f411c69086a307fe013c1158485000640fc2e983310b2e4bac48a87d90ada07fc5f88021115e223443085c319a504f60018e630cca19a41b087270d3a15ac31c90d3074e1f64305834e82773f2c24a9158826f00d40a1877b2401015e7df8210803b221c3fc8769033a0664844805700f9004e009801d010a08c2024c4c703a500be01780e702822f1a008c011009104ce00882e4812b004404a410b8022042a001c0110005006e008801a826300440bd412d80221e72095c011061904a600882fc824b00447fe412380220b32090c0110bcd047e0088af4823b0044107411180222ec2084c011187904160088b6681ff00445aa40f9802206b207ac011032903ce0088c7481e300445f740ef80222e7206bc011027d0356008813c81a700445b940d180222b82066c0111605032e0088ce2818f00445ac40a1845217b41034031802200c200cc2990032028205ec7c7015d02ee5a1838f1b86185a057c06f00a73afc0578053203209040bc9333007502be75f805321f5021eb1f80cb2b26021c5d9803b18323f8a043c1732c7d018e05c878b036211cc23591f8804719e408b80b9005d007e00f821900222f0c5738bbb00462f0428f80dd0172018a011d387176a2eec573801f00222f0c10c802314f6171405787631781018e39693c8803f2ee400f93290112004404393dc803f2ee40318bb501762ed400893dd003e02be05e80ae817729ec0088bc304322d6c06d860d2b4e22243ba8ae703c248740828bc1017602be9758bb680c7018c5dc40958c4203d410993df086608cc057828b012a37aa031c089270e00445e1806327b902f61ef8ae7176a2edc10c80bb17760cfc00340879786007c5da806386be2b9c14d8bc1000a086405c808f17720db45de806314f6005c39980870845023e1aa8d1880c7130433f925f037200b200fcae706be2f045e1872d04320a6c00f8a7b099617142a886af10ae201c1cd80630a3e2eea031cbc10e5a086414d855110b21dcc42a878523f2121c5dd4023802e1afc00f829909c2006200fc0170e66007c06886ba803f005c05084e1000a0c5401b850f0e661aec3438cd7070a023c010802309b612dc05e814100c60b7c7d6801f02e638b4a48406389c20e1401184b7011e02f49558063182902f6aba801a8143005c35f408f8042008c0478c630282136c634805f053212dc00280170e66108c2a2850f01722fec0d587870f1220d43b99337267248b41af8c5d27ba) (ReplayFast.packedGroup 6 0x12aa000c0010016015401b8017299e1ccc2c980050006088c139823a8053002c86b82411e650086005807f1bc9007679988ed1e35006605380aa8003003400c8089000a002c001808b0002081439d83171c3a1c643858ddf276200544149275005100060058f7f003202140448257000205cc01e4001800200640028003003a008417a92990055008600c80208057022412b825905ae0bd4116892103aa011c1b2830703da00446ce89b3054e040a00ec019003a0bd40104001867a00640058f7f0002008417a94390039008601d810d001649cc003841504c2143c5b48059163d00661348007003200840ed815d0e5a0c241828011041a061c02e81ba8043001c010801900562d5c9aa8305187500ae0028007004200647dc84c503d20c1461a8319268d008600c8b9b003f2b8c06792f88033032c07780d701b6013c06396d70eda02a41828108800b001c0028017001a001400586bf0e76007c8c3801d00320084a3c809b1685007e00680050d7e1cec39f826910661afc807800b00320084182802b0fd6007a015c011060a04c42238278803f12445a1400d8006088a002cc95000a327c0c681e901ee1cb49669365171209a40c681e901ee1cb49669365189a030c4564005993e147c5964003800e000c12a80750111000e0028f7f0016348400f8003001a1bcc20740038056000c019402b803e0adc181401f8056067c01589d50016013411586bf1a42007c0448255042e08840918125025600342d48007014216043b088470062272c4c78f7304ee03840b24031853218dc00586bf07be00c401a80c51d7e044c743809d18a500d6005803500d211dc8189143047a426a01ac47508f641646098d0c8063002c35f90f5018a00d4018949d133e304c1a08a07047a20c201ad1371c4a40a2018cd0d1d5241548288e4520ad00ae6588d21003e022412a8217024a04ac110800d02fa000c005801d00560c2c14b8795289a0a6400380190dda18dc43280c51f5a3afc19d81130ea6314a015c01d05f200ac32889cb081d00ae2f685a9040d007e11080091192002400e832706520c14134801f03ba0b3c47a8f2a803f00241109282803b0ae42b68010801b002c110802b003e0ffc037802b003e100c45a800d003a120c42f401d806222d43db400d806222d43db802b003e0ffc81783df006202dc01a8403016622d41639403058e0d2c3fc878100d6217c6bd8ce5001a00740a24035916a37da019c22102f900c645a800b1efe02940bf402b801622d46908f7e803f22d47bf40099962466c026822b0192027c0f788c70baa00242b7822304d2043a004c9d5009a020c06480a5056e027c11585d5003e07bc5ee88c7005601348e380091d9900ae134809f03de2f74463806124a6088ca3683ab00530744713401f80c2233c33b8a2f11a217b411a401b8c7e4eba008c007003600ac3968011003e0ca400283050066012c014821d030e01440b783c3006a43240c182450a5e00c4819818f1012010405996b3043d014600f830500520874015801100360a0418840318036001401a8a7b098e087a014c04b0066007c182802b0022006c00292f90a42147c0148a7b00ae014425b84cb006212f4099405180ae006c008802b25f2147c7dc80ac80634324018404b803e0c1400d802b0e5a004402d821d024e061c363968d10a61f545e2804a8067007c182802b0022006c02882690065016e97c851f0db100ce02d80330335016e396805b01724be406e93f50a2a1db45d680a916c5016e10e812703fa5a3407180a910a5014600f830500220ca40028051016602e406083230336087401a82450a5e015c0fe81212b420ec49ab4051803e0c14015801b00220794194800500a2066c10e860b030e200c0b7803514f6015c0fe80e329e202a411387b510a61e0c3d6887f04861f5c16181a300e6349c1774051803600ac00892f90a3e014442c877327ea2f52028c01b002200ac97c8521000a147c0148a7b0d9a007c194850f0dee0c14ae584b7099609a4099803307a2023c1d8835f2066025c40483aa80672ea49aa8b5e8057004400d801f04d2041407a80db02160794916876d060a02a40884011823e05ac00f830515ca00440198af08023007c1828ae500a2004418d93470055015e134801e80a3006c0f4816a809709a40fe4011803e0ca40028011006b005c1224011803e006c01a8269002100d653d801b098e2bba019c8eb005709a4567401f8036007c39893d50fd2216c3ba830b16d200ac01985112d1a049c5498bd68067006c00f8b690a1e4f543f4881f260a0ec4019851f043e02e4094403382d6047c9768aec8057006c00f8b690a1e4f543f4885b061600ac98380648063006c53d84c701cd00ae00d801f0e621444b46851f17c1006e028801f0422079c078872f064a1fa43c5801b000a2bcc02b806d263225dc2878071036e068c09a817d004223ec092802a803703c4108803116ca183406d801b003e1cbc0f393cd111608fc13f401b8066006c0be802100663afc00d81ef02ee054401880f116ca18341089689174623249418bdd17d61a14165805b01b605f425b8fad006a29ec031807d0eca012c3be8df302860b2408d81150f9603f40d84063a6e624aa018c269042203c400f87df0fd21dd43f288350066006c0be84b71f5a3afc0188a7b0d66)) (q (ReplayFast.packedGroup 5 0x62008c0030446025c05c802300320c2401380110076002440c40238172006401d8309002200246a7401f800e0224011802d0052007a016c02f16f60c14016401f803e2e6a016c3090046011401680158022000c94c815b00f20b6c0138cb1002900b6003802d004600c40f98b9b15be02e40f0830900222db415780ac806300a400f402d80462dd4003802d16e1008e34d80030b06000200fc0ef003e008a016c089005300a4015c309002100a60118029060a0344569800300562b7427b8857113602b432f8653001a2b5a015c0d100ce326456b82c515a100a60118305015a131ca5b94bf036e034c05c802c804705d401180ad002200a40fb8201098e544a014c011060a0894a5f820080470c240444021ad12486400ec003279d00660028088802f13240c2401580160e3c30b82ab1685003e0b38fb915a500360018582800b001413480010d36003c125800b0006003400a8f2717be171487a86a90032008400b92990259005e000800b1e4e2f7c87a80030d520064010801705320adc77d86610232007482a88e920fd00760058efb0cc243d4821800304820072010c2b328f1006600589e9230a09040a340178052402a00ac00d001e002c001822300e20054057839315ed005600680030446003c01080010d5a1aaca1c8016801b00140078003001a006499980150fd90066002800f1e7a003600c800d001e000426184cb10520014134869b000601c4999805301da028c3f68fcd0e321c2c9d8931d0aae02fc1718c1080330014005832b1c4d0016002873b0019005e0058e70800b00140058f7e801f09a400c8023002e0004003800f2aea131c19a40178046001c07b80010d36005c08b802b0a1e14bc02f94710fd21e2c456805f19364bcc594402b8046001c000869b002e03dc393800b006200ec015840f0066024c3ef9353190e249c45682d1098e060c4cd403380021a6c00b80328057001c018802300021a6c00b802b006706f402488108057001c00080f70e4e024c3ef93530fd2321c3ba802a8063008c00380010d36005c219930b006206f40e18933029500c607b800700be51c43f4877500021c9c0158c9b165206247058519133500ae2fb89272dae301401d80d91f4216640374023800e03dc2fb81cf00463124015930b188e02c4587402b800e3124000869b1a8a001c07b81cf1882312406e826b00590066000869b002e002c87d401784960392002c00d04ae09a400282fb124100161348257000a1d6410284b7001615c42f580070dda0d6c20b88a5004655d4136803a800b09a4102801927860964000869b001605246f2803b029a0384354823b2852) (q (ReplayFast.packedGroup 4 0xc00f84cb000a43d417081ef002603541948c990ab24a640488009005200e2002c0190002003c34d80050022007c00e81ef002e0c14013811d004a005446480d5004600b200bc01903de007c00780110002002c00182e101aa008494c931d0e761c240148f7e801f006400792530032000434d80050022006c1828027002e03a4104401780220004007801b21ea132c00b400f800e006400f801d00021a6c0028011003607bc1828027002a003c01288c9004600ac016820900f6082a016c0b5003d00ae0c9807b03990096005873b1685003e25b8001000a007c0a5814f001e0b140af401b8032000434d80050022007c1708305004e00540c981cd00f6057a008c00d0032004400d92528023006400d80010d36001400f8011004a03dc18280ff004e132c00a90f505c20332012c0190022000434d8005003e00941828027002a00b45948b0715f607a40159346805b004400080052b4e132c43f803f1619009600c801b0022000434d8005003e43d47dc82e1060a2c0401380148037001c00c80010d36001406d801f00220c140138015003603dc07f80cd004a00ae170905a8037004425b8001000a3ee45948b0d0036569a00fc02b00310016002801e801f092c007401585320052014c2990085009e125804480470a647c14019801a) (ReplayFast.packedGroup 0 0x1a00440078001000e03e2000c019001e03dc00080110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32927 : (runProg 6 (evenMask 217) (s32927,get4 s32927 0) p32927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h78 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7200 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4610,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1958,(R Z5610 u106 106),Z1958,Z1958⟩,⟨(R u126 Z2793 126),(R (R Z6482 u92 92) u116 116),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3827,(R Z7411 u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨Z1247,(R Z4831 u106 106),Z1247,Z1247⟩,⟨Z2153,Z5758,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4142 u78 78),(R Z7677 u92 92),(R Z375 u40 40)⟩,⟨Z1499,(R Z5123 u78 78),Z1499,Z1499⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z6900,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4429,(R (R (R Z7830 u40 40) u104 104) u116 116),(R (R u76 Z617 76) u92 92)⟩,⟨Z1815,(R Z5466 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2534 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7035 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3688,(R (R Z7236 u82 82) u92 92),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4659 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1999 u40 40),Z5660,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2852 127),Z6564,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R (R Z7461 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1296,Z4860,Z1296,Z1296⟩,⟨Z2218,Z5786,Z2218,Z2218⟩,⟨Z3080,(R (R Z6752 u82 82) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),(R Z4178 u78 78),(R (R Z7748 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5148 u78 78),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2363,(R Z6034 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z6936,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4478,Z689,Z689⟩,⟨Z1853,(R Z5514 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2551 49),Z6264,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u22 Z1095 22),Z4722,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2089,Z5709,Z2089,Z2089⟩,⟨(R u49 Z2929 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3992,(R Z7577 u92 92),(R u22 Z267 22)⟩,⟨Z1349,(R Z4887 u106 106),Z1349,Z1349⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6824 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z478,Z4338,(R Z7767 u116 116),Z478⟩,⟨Z1727,(R (R Z5172 u78 78) u106 106),Z1727,Z1727⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6981 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4516,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,Z5538,Z1897,Z1897⟩,⟨(R Z2645 u116 116),(R (R Z6324 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3555,(R (R Z7138 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7294,(R u65 Z117 65)⟩,⟨Z1168,(R Z4806 u106 106),Z1168,Z1168⟩,⟨Z2137,(R Z5733 u106 106),Z2137,Z2137⟩,⟨(R Z2986 u62 62),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R Z7647 u92 92),(R u15 Z317 15)⟩,⟨Z1398,(R Z5099 u78 78),Z1398,Z1398⟩,⟨(R u76 Z2287 76),Z5864,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 (R u94 Z3213 94) 126),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4372,(R (R Z7801 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1770,(R Z5424 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),Z4560,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,(R Z5567 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z6438 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,Z7163,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),Z4628,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1968,(R Z5633 u106 106),Z1968,Z1968⟩,⟨(R u63 Z2808 63),(R Z6492 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z177 84),Z3831,(R Z7424 u92 92),(R u84 Z177 84)⟩,⟨Z1265,Z4839,Z1265,Z1265⟩,⟨Z2157,Z5765,Z2157,Z2157⟩,⟨(R u127 Z3049 127),Z6722,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4152 u78 78),(R (R Z7682 u92 92) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5129 u78 78),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2344,(R (R Z6003 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4436,Z7836,(R u15 Z622 15)⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R u113 Z2538 113),(R Z6216 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R Z7043 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R Z7252 u82 82),(R u65 Z30 65)⟩,⟨(R u22 Z1027 22),(R Z4668 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2016,Z5670,Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6574 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1303,Z4864,Z1303,Z1303⟩,⟨Z2230,(R Z5798 u106 106),Z2230,Z2230⟩,⟨Z3086,(R Z6760 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R (R Z7752 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5153 u78 78),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2373 u62 62),Z6043,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3270 63),(R Z6943 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4488 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5524,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6276,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3505,Z7105,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z63 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4755 u78 78),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2107,Z5713,Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6624,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4000,Z7604,(R (R Z294 u78 78) u86 86)⟩,⟨Z1364,Z4898,Z1364,Z1364⟩,⟨Z2256,(R Z5839 u106 106),Z2256,Z2256⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z484,(R Z4344 u106 106),(R (R Z7777 u40 40) u104 104),Z484⟩,⟨Z1736,(R (R Z5176 u78 78) u106 106),Z1736,Z1736⟩,⟨(R Z2475 u40 40),(R Z6102 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3318,Z6995,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1905,Z5543,Z1905,Z1905⟩,⟨(R Z2670 u20 20),(R Z6402 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3575,Z7144,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7325 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4814,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2141,Z5739,Z2141,Z2141⟩,⟨(R Z2990 u62 62),(R (R Z6648 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z334 79),Z4034,(R Z7651 u92 92),(R u79 Z334 79)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5105 u78 78),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u126 Z3217 126),(R Z6875 u116 116),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4388,(R (R Z7818 u40 40) u104 104),(R u76 Z593 76)⟩,⟨Z1789,Z5429,Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R Z6184 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4576,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,Z5572,Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6448,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7169,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7225 u82 82),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4638,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1972 u104 104),Z5639,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6542 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3847,(R Z7433 u92 92),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1283,Z4849,Z1283,Z1283⟩,⟨Z2197,(R Z5770 u106 106),Z2197,Z2197⟩,⟨(R u127 Z3057 127),Z6729,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4160 u78 78),(R Z7687 u92 92),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5139 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2349,Z6010,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6912 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R Z7847 u116 116),(R u79 Z658 79)⟩,⟨Z1828,(R Z5488 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2543 49),(R Z6226 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R (R Z7050 u82 82) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z7256 u82 82),Z35⟩,⟨(R Z1070 u86 86),Z4688,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5689 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2889 88),Z6580,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,Z3885,Z7481,Z244⟩,⟨(R u94 Z1320 94),Z4872,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨Z3094,(R Z6781 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),Z4322,Z7758,(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5158 u78 78) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u126 Z2388 126),(R Z6056 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 Z3274 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4498,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6298,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R Z7117 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7283 u82 82),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z4759 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,Z5719,Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4008,(R (R (R Z7615 u40 40) u104 104) u116 116),(R (R Z298 u78 78) u86 86)⟩,⟨Z1382,(R Z5089 u78 78),Z1382,Z1382⟩,⟨Z2273,(R Z5844 u106 106),Z2273,Z2273⟩,⟨(R u127 Z3162 127),Z6851,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4352,(R (R Z7781 u40 40) u104 104),Z512⟩,⟨Z1754,(R Z5183 u78 78),Z1754,Z1754⟩,⟨(R Z2479 u40 40),Z6132,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,Z5548,Z1912,Z1912⟩,⟨Z2700,Z6414,Z2700,Z2700⟩,⟨Z3585,(R (R Z7153 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,Z3797,(R (R Z7363 u40 40) u104 104),Z141⟩,⟨(R u88 Z1218 88),Z4818,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,Z5747,Z2145,Z2145⟩,⟨(R u126 Z2998 126),Z6666,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4042,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u79 Z343 79)⟩,⟨(R Z1470 u30 30),(R Z5110 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,⟨(R u126 (R u94 Z3221 94) 126),(R Z6884 u82 82),(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R u76 Z604 76),Z4402,(R (R Z7822 u40 40) u104 104),(R u76 Z604 76)⟩,⟨Z1798,Z5450,Z1798,Z1798⟩,⟨(R u113 Z2526 113),(R Z6196 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z7025,Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4584,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1943,Z5582,Z1943,Z1943⟩,⟨Z2756,(R Z6460 u92 92),Z2756,Z2756⟩,⟨Z3633,(R Z7189 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),(R Z4654 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1976 u104 104),Z5650,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),Z6548,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z3858,Z7451,Z194⟩,⟨Z1288,Z4855,Z1288,Z1288⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨Z3068,Z6738,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4170 u78 78),Z7737,(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5143 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2355,Z6024,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,Z4470,Z678,Z678⟩,⟨Z1838,(R Z5492 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2547 49),Z6235,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R (R Z7075 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R (R Z7262 u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z1075,Z4704,Z1075,Z1075⟩,⟨Z2083,Z5702,Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R Z6590 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3930,(R Z7568 u92 92),(R u22 Z261 22)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4883 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2243,(R Z5819 u106 106),Z2243,Z2243⟩,⟨(R Z3118 u116 116),(R Z6806 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z466,Z4330,Z7762,Z466⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6070,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4506,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,Z5534,Z1892,Z1892⟩,⟨(R u113 Z2633 113),Z6311,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7132,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R Z7289 u82 82),(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),Z4799,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),(R Z5725 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R (R Z6640 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R Z7631 u116 116),(R u15 Z305 15)⟩,⟨(R Z1390 u92 92),(R Z5093 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2277 76),(R Z5850 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3209 126),Z6859,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4360,(R (R Z7797 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1761,(R Z5190 u78 78),Z1761,Z1761⟩,⟨(R Z2502 u104 104),(R (R Z6143 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3327,(R Z7006 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z754 79),Z4544,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,Z5562,Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R (R Z7157 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3811,(R (R (R Z7380 u40 40) u104 104) u116 116),(R Z163 u12 12)⟩,⟨(R u88 Z1228 88),Z4823,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2149,(R Z5754 u106 106),Z2149,Z2149⟩,⟨(R u126 Z3009 126),Z6696,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z353,(R Z4134 u78 78),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z353⟩,⟨(R u94 Z1480 94),(R Z5116 u78 78),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2328,(R Z5984 u92 92),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6895,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4410,(R (R Z7826 u40 40) u104 104),(R u76 Z613 76)⟩,⟨Z1809,(R Z5457 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2530 113),(R Z6204 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7030,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),(R Z5601 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2774 u62 62),(R Z6472 u92 92),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3641,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7201 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4612,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1959,Z5613,Z1959,Z1959⟩,⟨(R u126 Z2796 126),(R Z6486 u92 92),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u76 Z172 76),Z3828,(R (R Z7416 u40 40) u104 104),(R u76 Z172 76)⟩,⟨Z1259,Z4834,Z1259,Z1259⟩,⟨Z2154,Z5759,Z2154,Z2154⟩,⟨(R u63 Z3035 63),(R Z6714 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4144 u78 78),(R (R Z7679 u92 92) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1527 94),(R Z5124 u78 78),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2340,Z5998,Z2340,Z2340⟩,⟨(R u63 Z3244 63),(R Z6902 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z4430,(R (R (R Z7831 u40 40) u104 104) u116 116),Z618⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨(R u113 Z2535 113),(R Z6210 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7036,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R (R Z7237 u82 82) u92 92),(R u65 Z27 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z4660 u106 106),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨(R Z2001 u40 40),Z5663,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,Z6566,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R Z7468 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1297,(R Z4861 u106 106),Z1297,Z1297⟩,⟨Z2223,(R Z5789 u106 106),Z2223,Z2223⟩,⟨Z3082,(R Z6754 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R Z4180 u78 78),(R (R Z7749 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R Z1629 u30 30),(R Z5149 u78 78),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2366,(R Z6036 u82 82),Z2366,Z2366⟩,⟨(R u127 Z3263 127),Z6937,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4480,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1859,Z5517,Z1859,Z1859⟩,⟨(R u113 Z2572 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R (R Z7100 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4724,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2102,(R Z5710 u106 106),Z2102,Z2102⟩,⟨(R u49 Z2930 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z269,Z3994,(R (R Z7590 u40 40) u104 104),Z269⟩,⟨Z1355,Z4890,Z1355,Z1355⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6827 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z480 u12 12),Z4340,Z7768,(R Z480 u12 12)⟩,⟨Z1733,(R (R Z5173 u78 78) u106 106),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z6992,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4518,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,Z5539,Z1899,Z1899⟩,⟨Z2652,(R Z6338 u116 116),Z2652,Z2652⟩,⟨Z3560,Z7139,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R Z7295 u92 92),(R u65 Z118 65)⟩,⟨Z1171,Z4809,Z1171,Z1171⟩,⟨Z2138,(R Z5734 u106 106),Z2138,Z2138⟩,⟨(R Z2987 u62 62),(R (R Z6645 u40 40) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R Z7648 u92 92),(R u15 Z320 15)⟩,⟨Z1401,(R Z5100 u78 78),Z1401,Z1401⟩,⟨(R u76 Z2288 76),Z5869,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3214 126),(R (R Z6867 u40 40) u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4374,(R (R Z7802 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1786,Z5426,Z1786,Z1786⟩,⟨(R u49 Z2510 49),(R Z6172 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,(R (R Z7016 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z761 15),(R Z4564 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,(R Z5568 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z6442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7164 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R Z7222 u82 82),(R u1 Z8 1)⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨Z1969,(R Z5634 u106 106),Z1969,Z1969⟩,⟨(R u63 Z2814 63),Z6534,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3832,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1273,Z4845,Z1273,Z1273⟩,⟨Z2159,Z5766,Z2159,Z2159⟩,⟨(R u127 Z3050 127),Z6723,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4154 u78 78),(R Z7684 u92 92),(R u88 Z382 88)⟩,⟨(R u94 (R (R Z1547 u78 78) u86 86) 94),(R (R Z5131 u78 78) u106 106),(R u94 (R (R Z1547 u78 78) u86 86) 94),(R u94 (R (R Z1547 u78 78) u86 86) 94)⟩,⟨Z2345,(R (R Z6004 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z6908 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4440,Z7839,(R u15 Z634 15)⟩,⟨Z1822,(R Z5474 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2540 113),(R Z6218 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7044 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R Z7253 u82 82),(R u65 Z31 65)⟩,⟨(R u22 Z1032 22),Z4676,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2019,(R Z5673 u106 106),Z2019,Z2019⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6575 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R (R Z7472 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1304,Z4865,Z1304,Z1304⟩,⟨Z2235,(R Z5799 u106 106),Z2235,Z2235⟩,⟨Z3087,(R Z6762 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R (R Z7753 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1659,(R Z5154 u78 78),Z1659,Z1659⟩,⟨Z2376,Z6044,Z2376,Z2376⟩,⟨(R u63 Z3271 63),Z6944,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4490,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1868 u116 116),(R Z5525 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2594,Z6280,Z2594,Z2594⟩,⟨Z3506,(R Z7108 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z1129,(R Z4756 u78 78),Z1129,Z1129⟩,⟨Z2108,Z5714,Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4002,(R (R Z7612 u40 40) u104 104),(R Z295 u78 78)⟩,⟨Z1366,Z4899,Z1366,Z1366⟩,⟨Z2259,(R Z5840 u106 106),Z2259,Z2259⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6843,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4346,(R (R Z7778 u40 40) u104 104),(R u76 Z488 76)⟩,⟨Z1737,(R Z5179 u78 78),Z1737,Z1737⟩,⟨(R Z2476 u40 40),(R Z6104 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3319,Z6996,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R Z4528 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1906,(R Z5544 u106 106),Z1906,Z1906⟩,⟨(R Z2671 u20 20),(R Z6404 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3578,(R (R Z7145 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4815,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2142,Z5740,Z2142,Z2142⟩,⟨(R Z2991 u62 62),(R (R Z6651 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5106 u78 78),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2303,(R Z5962 u82 82),Z2303,Z2303⟩,⟨(R u126 (R u94 Z3218 94) 126),Z6877,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4392,(R (R Z7819 u40 40) u104 104),(R u76 Z595 76)⟩,⟨Z1791,(R Z5436 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2518 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R Z7020 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z768 15),Z4580,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,Z5573,Z1934,Z1934⟩,⟨(R u113 Z2745 113),(R Z6454 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7171 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7226 u82 82),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),Z4640,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1973 u104 104),Z5641,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6543 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3848,(R (R Z7446 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1285,Z4850,Z1285,Z1285⟩,⟨Z2198,(R Z5771 u106 106),Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R Z6731 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4162 u78 78) u106 106),(R (R Z7734 u40 40) u104 104),Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5140 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2350,(R Z6018 u116 116),Z2350,Z2350⟩,⟨(R u127 Z3254 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,Z7848,(R u79 Z659 79)⟩,⟨Z1832,(R Z5489 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2544 49),(R Z6228 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7051 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7257 u82 82),(R u1 Z36 1)⟩,⟨(R Z1071 u86 86),Z4694,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5690 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2900 88),Z6584,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z247,Z3895,Z7485,Z247⟩,⟨(R u94 Z1321 94),Z4874,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2240,Z5812,Z2240,Z2240⟩,⟨Z3096,(R (R Z6786 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z455,Z4324,Z7759,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6064,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6966,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R u49 Z2609 49),Z6299,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,Z7128,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R (R Z7284 u82 82) u116 116),(R Z87 u82 82)⟩,⟨Z1155,(R (R Z4761 u78 78) u106 106),Z1155,Z1155⟩,⟨Z2125,Z5721,Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4012,(R (R Z7616 u40 40) u104 104),(R (R Z299 u78 78) u86 86)⟩,⟨Z1387,(R Z5090 u78 78),Z1387,Z1387⟩,⟨Z2274,(R Z5845 u106 106),Z2274,Z2274⟩,⟨(R u127 Z3164 127),(R Z6853 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4354,Z7783,(R u15 Z525 15)⟩,⟨Z1757,(R Z5185 u78 78),Z1757,Z1757⟩,⟨Z2492,Z6134,Z2492,Z2492⟩,⟨Z3324,Z7000,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4538,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,Z5557,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3587,(R (R Z7154 u40 40) u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z148,Z3799,(R (R Z7377 u40 40) u104 104),Z148⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4819 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2146,Z5748,Z2146,Z2146⟩,⟨(R u126 Z3002 126),Z6672,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z344 79),Z4044,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u79 Z344 79)⟩,⟨(R Z1471 u30 30),(R Z5111 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z5978,Z2319,Z2319⟩,⟨(R u126 (R u94 Z3222 94) 126),Z6886,(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R u76 Z606 76),Z4404,(R (R Z7823 u40 40) u104 104),(R u76 Z606 76)⟩,⟨Z1799,Z5451,Z1799,Z1799⟩,⟨(R u113 Z2527 113),(R Z6198 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7026,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z793 79),Z4590,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1944,Z5584,Z1944,Z1944⟩,⟨(R u22 Z2757 22),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3635,(R (R Z7190 u82 82) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R (R Z7233 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z4656 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5653,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6552,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7452,(R u1 Z201 1)⟩,⟨Z1290,Z4856,Z1290,Z1290⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,⟨Z3071,Z6740,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4172 u78 78),(R (R Z7741 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5144 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2357,Z6026,Z2357,Z2357⟩,⟨(R u127 Z3258 127),Z6927,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z680,Z4472,Z680,Z680⟩,⟨(R Z1839 u40 40),Z5504,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2548 49),Z6244,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,Z7080,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R Z7263 u82 82),(R u1 Z40 1)⟩,⟨(R u22 Z1082 22),Z4710,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2084,Z5703,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6596,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z3978 u78 78),(R (R (R Z7571 u40 40) u92 92) u104 104),Z262⟩,⟨Z1341,(R Z4884 u106 106),Z1341,Z1341⟩,⟨Z2244,(R Z5820 u106 106),Z2244,Z2244⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6811 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z469,Z4332,Z7764,Z469⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6074 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6977 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4508,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1893,(R Z5535 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2634 113),Z6318,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,Z7133,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7290 u82 82) u116 116),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z4801,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),Z5727,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4020,(R Z7643 u92 92),(R u15 Z308 15)⟩,⟨(R Z1392 u92 92),(R (R Z5095 u78 78) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2278 76),Z5853,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u94 Z3210 94) 126),(R (R Z6863 u40 40) u104 104),(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4362,(R (R Z7798 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1762 u106 106),Z5420,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2503,(R (R Z6144 u40 40) u104 104),Z2503,Z2503⟩,⟨Z3328,Z7007,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z755 79),Z4548,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1922,Z5563,Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z6428,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,Z7158,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R (R Z7381 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4824,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2150,Z5755,Z2150,Z2150⟩,⟨(R Z3015 u106 106),(R Z6702 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z354,(R Z4136 u78 78),(R (R (R Z7671 u40 40) u92 92) u104 104),Z354⟩,⟨(R u94 Z1481 94),(R Z5117 u78 78),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z6896,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4422,(R (R (R Z7827 u40 40) u104 104) u116 116),(R (R u76 Z614 76) u92 92)⟩,⟨Z1812,Z5460,Z1812,Z1812⟩,⟨(R u113 Z2531 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,Z7032,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4600,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1955,Z5604,Z1955,Z1955⟩,⟨(R u126 Z2781 126),(R Z6474 u92 92),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3642,(R Z7196 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R Z7215 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4616,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1960,Z5615,Z1960,Z1960⟩,⟨(R Z2802 u86 86),(R Z6488 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3829,Z7421,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1262,Z4835,Z1262,Z1262⟩,⟨Z2155,(R Z5761 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6716,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4146 u78 78),(R Z7680 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5127 u78 78),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6904 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4431,(R (R Z7832 u40 40) u104 104),(R u15 Z620 15)⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u113 Z2536 113),(R Z6212 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7038 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7248 u82 82),(R u65 Z28 65)⟩,⟨Z1023,(R Z4662 u106 106),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5668,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,Z6568,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R Z7469 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1298,Z4862,Z1298,Z1298⟩,⟨Z2224,(R Z5796 u106 106),Z2224,Z2224⟩,⟨Z3084,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u78 78),(R (R Z7750 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5150 u78 78) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2369 u62 62),Z6040,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3264,(R (R Z6939 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z693,Z4482,Z693,Z693⟩,⟨(R (R Z1865 u104 104) u116 116),Z5518,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2573 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z7102,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4753 u78 78),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2104,Z5711,Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6618 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z277,Z3996,Z7592,Z277⟩,⟨Z1356,Z4892,Z1356,Z1356⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨Z3124,(R Z6828 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z481 u12 12),(R Z4341 u106 106),(R (R Z7769 u40 40) u104 104),(R Z481 u12 12)⟩,⟨Z1734,(R (R Z5174 u78 78) u106 106),Z1734,Z1734⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6096,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z6993,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4520,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,Z5540,Z1900,Z1900⟩,⟨Z2664,Z6342,Z2664,Z2664⟩,⟨Z3566,Z7140,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,Z7305,(R u65 Z126 65)⟩,⟨Z1174,Z4811,Z1174,Z1174⟩,⟨Z2139,(R Z5735 u106 106),Z2139,Z2139⟩,⟨(R Z2988 u62 62),(R (R Z6646 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R (R Z7649 u92 92) u116 116),(R u79 Z328 79)⟩,⟨Z1407,(R Z5103 u78 78),Z1407,Z1407⟩,⟨(R Z2289 u106 106),Z5954,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3215 126),(R (R Z6868 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4378,Z7813,(R u79 Z556 79)⟩,⟨Z1787,Z5427,Z1787,Z1787⟩,⟨(R u49 Z2511 49),(R Z6174 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,(R (R Z7017 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z762 15),Z4568,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,(R Z5569 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6444,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,Z7165,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z7223 u82 82),(R u1 Z9 1)⟩,⟨(R Z939 u20 20),Z4634,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1970,(R Z5635 u106 106),Z1970,Z1970⟩,⟨(R u63 Z2815 63),Z6536,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z182 76),Z3842,(R (R Z7431 u92 92) u116 116),(R u76 Z182 76)⟩,⟨Z1274,Z4846,Z1274,Z1274⟩,⟨Z2189,(R Z5768 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4156 u78 78),(R (R Z7685 u92 92) u116 116),(R u88 Z391 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5134 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4444 u106 106),Z7845,(R u79 Z656 79)⟩,⟨Z1826,Z5479,Z1826,Z1826⟩,⟨Z2541,(R Z6220 u82 82),Z2541,Z2541⟩,⟨Z3458,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R (R Z7254 u82 82) u116 116),(R u65 Z32 65)⟩,⟨Z1063,Z4680,Z1063,Z1063⟩,⟨Z2022,Z5683,Z2022,Z2022⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6576 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R (R Z7473 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1308,Z4866,Z1308,Z1308⟩,⟨Z2236,(R Z5800 u106 106),Z2236,Z2236⟩,⟨Z3091,(R Z6763 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),Z4318,Z7754,(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 Z2377 126),Z6050,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3272 63),Z6945,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4494,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5527,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2595 49),Z6288,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R Z7278 u82 82),(R u65 Z66 65)⟩,⟨(R Z1150 u24 24),(R Z4757 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,Z5715,Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R (R Z6629 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4004,(R (R Z7613 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1367,Z4901,Z1367,Z1367⟩,⟨Z2263,(R Z5841 u106 106),Z2263,Z2263⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6847,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4348,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u76 Z499 76)⟩,⟨Z1750,(R Z5180 u78 78),Z1750,Z1750⟩,⟨Z2477,Z6108,Z2477,Z2477⟩,⟨Z3320,Z6997,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),Z4532,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1907,Z5545,Z1907,Z1907⟩,⟨(R Z2672 u20 20),Z6410,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3581,Z7147,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7342 u92 92),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4816,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2143,Z5741,Z2143,Z2143⟩,⟨(R u126 Z2992 126),(R (R Z6652 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4038,(R Z7655 u92 92),(R u79 Z340 79)⟩,⟨Z1447,(R Z5107 u78 78),Z1447,Z1447⟩,⟨Z2304,(R Z5964 u82 82),Z2304,Z2304⟩,⟨(R u126 (R u94 Z3219 94) 126),(R Z6881 u116 116),(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨(R u76 Z600 76),Z4400,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u76 Z600 76)⟩,⟨Z1796,Z5439,Z1796,Z1796⟩,⟨(R u49 Z2524 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R (R Z7021 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4581,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1941,Z5579,Z1941,Z1941⟩,⟨Z2750,(R Z6456 u92 92),Z2750,Z2750⟩,⟨Z3620,(R Z7173 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R Z7228 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z949 84),Z4644,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1974 u104 104),Z5647,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6544 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3849,Z7448,(R u84 Z186 84)⟩,⟨Z1286,Z4851,Z1286,Z1286⟩,⟨Z2203,(R Z5772 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4164 u78 78) u106 106),Z7735,(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5141 u78 78) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2352,(R Z6019 u116 116),Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R Z6916 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R Z7852 u116 116),(R u79 Z660 79)⟩,⟨Z1833,(R Z5490 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2545 49),(R Z6230 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7055,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),Z4696,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),(R Z5691 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6586,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z251,(R Z3902 u78 78),(R Z7486 u116 116),Z251⟩,⟨Z1324,Z4878,Z1324,Z1324⟩,⟨Z2241,(R Z5817 u106 106),Z2241,Z2241⟩,⟨Z3100,Z6788,Z3100,Z3100⟩⟩,⟨⟨Z459,Z4326,(R Z7760 u116 116),Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z6066,Z2401,Z2401⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6969,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4502,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,Z5532,Z1874,Z1874⟩,⟨(R u49 Z2610 49),(R Z6303 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R (R Z7130 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7285 u82 82),Z88⟩,⟨(R u88 Z1156 88),(R Z4764 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2128,Z5722,Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4014,(R (R Z7617 u40 40) u104 104),Z300⟩,⟨(R Z1388 u92 92),(R Z5091 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2275 76),(R Z5847 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3166 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4356,(R Z7788 u116 116),(R u15 Z531 15)⟩,⟨(R Z1759 u106 106),(R Z5187 u78 78),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2493,Z6136,Z2493,Z2493⟩,⟨Z3325,(R (R Z7002 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),Z4540,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1918,(R Z5559 u106 106),Z1918,Z1918⟩,⟨(R u49 Z2707 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z154,Z3800,(R (R Z7378 u40 40) u104 104),Z154⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4821,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2147,Z5750,Z2147,Z2147⟩,⟨(R u126 Z3004 126),(R Z6678 u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4130 u78 78),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u79 Z346 79)⟩,⟨(R u94 Z1478 94),(R Z5112 u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2326,Z5980,Z2326,Z2326⟩,⟨(R u126 (R u94 Z3223 94) 126),Z6891,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R u76 Z609 76),Z4406,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u76 Z609 76)⟩,⟨Z1800,Z5452,Z1800,Z1800⟩,⟨(R u113 Z2528 113),(R Z6200 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7028 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z794 79),Z4592,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1946 u40 40),Z5588,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u22 Z2763 22),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3637,(R Z7192 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7234 u82 82) u92 92),(R u65 Z24 65)⟩,⟨(R u84 Z953 84),(R Z4657 u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1989,Z5657,Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6558 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R (R Z7454 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1291,Z4857,Z1291,Z1291⟩,⟨Z2214,Z5783,Z2214,Z2214⟩,⟨Z3073,(R (R Z6741 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z424 1),(R Z4174 u78 78),Z7744,(R u1 Z424 1)⟩,⟨Z1606,(R Z5145 u78 78),Z1606,Z1606⟩,⟨Z2359,Z6028,Z2359,Z2359⟩,⟨(R u127 Z3259 127),Z6933,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z684,Z4474,Z684,Z684⟩,⟨Z1846,Z5506,Z1846,Z1846⟩,⟨(R u49 Z2549 49),(R Z6248 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7095 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7264 u82 82),(R u1 Z41 1)⟩,⟨(R u22 Z1083 22),Z4712,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2086,Z5705,Z2086,Z2086⟩,⟨(R u49 Z2921 49),Z6598,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),(R Z3980 u78 78),(R Z7574 u92 92),(R u22 Z263 22)⟩,⟨Z1343,(R Z4885 u106 106),Z1343,Z1343⟩,⟨Z2245,(R Z5821 u106 106),Z2245,Z2245⟩,⟨(R Z3120 u92 92),Z6813,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z476,Z4334,Z7765,Z476⟩,⟨Z1712,(R (R Z5165 u78 78) u106 106),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6075 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4513,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1894,Z5536,Z1894,Z1894⟩,⟨(R u113 Z2635 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,(R Z7134 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7291 u82 82) u116 116),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z4802,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),Z5728,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z309 15),(R Z4022 u106 106),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u15 Z309 15)⟩,⟨Z1393,(R Z5096 u78 78),Z1393,Z1393⟩,⟨Z2285,Z5855,Z2285,Z2285⟩,⟨(R u126 Z3211 126),(R (R Z6864 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4364,(R (R Z7799 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1763 u106 106),Z5421,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2504 u104 104),(R Z6158 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3341,(R (R Z7009 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z757 79),Z4554,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z5564,Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6432,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3596,Z7159,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3823,(R (R Z7382 u40 40) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1235,Z4827,Z1235,Z1235⟩,⟨Z2151,Z5756,Z2151,Z2151⟩,⟨Z3018,(R Z6706 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z364,(R Z4138 u78 78),(R (R (R Z7672 u40 40) u92 92) u104 104),Z364⟩,⟨(R u94 Z1482 94),(R Z5118 u78 78),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2330,Z5992,Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R Z6898 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4426,(R (R Z7828 u40 40) u104 104),(R (R u76 Z615 76) u92 92)⟩,⟨Z1813,Z5464,Z1813,Z1813⟩,⟨(R u113 Z2532 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7033,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4604,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1956,Z5605,Z1956,Z1956⟩,⟨(R u126 Z2787 126),(R Z6476 u92 92),(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3644,(R Z7197 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R Z7218 u82 82),(R u1 Z6 1)⟩,⟨(R u22 Z882 22),(R Z4624 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1967,(R Z5618 u106 106),Z1967,Z1967⟩,⟨Z2806,(R Z6490 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z176 76),Z3830,Z7422,(R u76 Z176 76)⟩,⟨Z1264,Z4836,Z1264,Z1264⟩,⟨Z2156,Z5764,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z6721,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4148 u78 78),(R Z7681 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5128 u78 78),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2343,(R (R Z6002 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4432,Z7833,(R u15 Z621 15)⟩,⟨Z1820,Z5470,Z1820,Z1820⟩,⟨(R u113 Z2537 113),(R Z6214 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,(R Z7040 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u22 Z1025 22),(R Z4664 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2015,Z5669,Z2015,Z2015⟩,⟨Z2860,Z6572,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7470 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1302,Z4863,Z1302,Z1302⟩,⟨Z2229,(R Z5797 u106 106),Z2229,Z2229⟩,⟨Z3085,(R Z6759 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u78 78),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z441 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5151 u78 78),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2370,Z6042,Z2370,Z2370⟩,⟨(R u63 Z3269 63),Z6941,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4484,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1866 u104 104),Z5522,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7104 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z62 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4754 u78 78),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2105,Z5712,Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6622,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z286,Z3998,(R (R Z7598 u40 40) u104 104),Z286⟩,⟨Z1361,Z4895,Z1361,Z1361⟩,⟨Z2254,(R Z5838 u106 106),Z2254,Z2254⟩,⟨(R u63 Z3140 63),Z6839,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4342 u106 106),(R (R Z7776 u40 40) u104 104),(R Z483 u12 12)⟩,⟨Z1735,(R (R Z5175 u78 78) u106 106),Z1735,Z1735⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3317,(R (R Z6994 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),Z4522,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1901,Z5542,Z1901,Z1901⟩,⟨(R Z2669 u20 20),Z6346,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3572,(R Z7142 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7320 u92 92),(R u65 Z127 65)⟩,⟨Z1181,Z4813,Z1181,Z1181⟩,⟨Z2140,(R Z5736 u106 106),Z2140,Z2140⟩,⟨Z2989,(R (R Z6647 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R Z7650 u92 92),(R u79 Z331 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5104 u78 78),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨(R u126 (R u94 Z3216 94) 126),Z6869,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4384,(R Z7815 u116 116),(R u79 Z557 79)⟩,⟨Z1788,Z5428,Z1788,Z1788⟩,⟨(R u49 Z2514 49),(R Z6182 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R (R Z7018 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),Z4572,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,(R Z5570 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z6446,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7166,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R (R Z7224 u82 82) u116 116),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),Z4636,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u104 104),(R Z5636 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),Z6539,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3843,(R Z7432 u92 92),(R u84 Z183 84)⟩,⟨Z1282,Z4847,Z1282,Z1282⟩,⟨Z2191,(R Z5769 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6728 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4158 u78 78),(R (R Z7686 u92 92) u116 116),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5138 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z6911 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4446,(R Z7846 u116 116),(R u79 Z657 79)⟩,⟨Z1827,(R Z5481 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2542 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z7048 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R Z7255 u82 82),(R u65 Z34 65)⟩,⟨Z1065,Z4684,Z1065,Z1065⟩,⟨(R Z2024 u104 104),(R Z5688 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6578,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R Z7480 u116 116),(R u65 Z239 65)⟩,⟨(R Z1311 u30 30),(R Z4869 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2237,Z5807,Z2237,Z2237⟩,⟨Z3092,(R (R Z6772 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z450 65),Z4320,Z7755,(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5157 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 Z2382 126),Z6052,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3273 63),(R Z6959 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4496,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5528,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2597 49),Z6292,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R Z7112 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R Z7281 u82 82),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z4758 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R Z5718 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4006,(R (R Z7614 u40 40) u104 104),(R (R Z297 u78 78) u86 86)⟩,⟨Z1381,(R Z5088 u78 78),Z1381,Z1381⟩,⟨(R Z2264 u12 12),(R Z5843 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6849 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4350,(R (R Z7780 u40 40) u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨Z1751,(R Z5181 u78 78),Z1751,Z1751⟩,⟨(R Z2478 u40 40),(R Z6124 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3322,(R Z6998 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),Z4534,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z5547,Z1911,Z1911⟩,⟨(R Z2673 u20 20),Z6411,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3582,(R (R Z7152 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z139,Z3795,(R (R Z7355 u40 40) u104 104),Z139⟩,⟨(R u88 Z1216 88),Z4817,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2144,Z5744,Z2144,Z2144⟩,⟨Z2995,Z6656,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),Z4040,(R (R Z7657 u92 92) u116 116),(R u79 Z341 79)⟩,⟨(R Z1468 u30 30),(R (R Z5108 u78 78) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2312,Z5968,Z2312,Z2312⟩,⟨(R u126 Z3220 126),(R Z6882 u116 116),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u76 Z602 76),Z4401,(R (R Z7821 u40 40) u104 104),(R u76 Z602 76)⟩,⟨Z1797,(R Z5447 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2525 113),(R Z6194 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z7023,Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4583,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1942,Z5581,Z1942,Z1942⟩,⟨Z2753,(R Z6458 u92 92),Z2753,Z2753⟩,⟨Z3632,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7230 u82 82) u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z4652 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨(R u127 Z2841 127),Z6547,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3854,Z7449,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1287,(R Z4852 u106 106),Z1287,Z1287⟩,⟨Z2204,Z5775,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6736 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4168 u78 78),Z7736,(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5142 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2353,Z6022,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z6917,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4460,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1834,(R Z5491 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,Z7069,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7260 u82 82),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),Z4700,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,Z5694,Z2029,Z2029⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨Z260,Z3915,Z7488,Z260⟩,⟨(R u94 Z1333 94),Z4879,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2242,(R Z5818 u106 106),Z2242,Z2242⟩,⟨Z3109,Z6791,Z3109,Z3109⟩⟩,⟨⟨Z465,Z4328,Z7761,Z465⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6970,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1887,Z5533,Z1887,Z1887⟩,⟨(R u113 Z2632 113),(R Z6304 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,Z7131,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7286 u82 82),(R u1 Z89 1)⟩,⟨(R u88 Z1158 88),(R Z4766 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),Z5723,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4016,Z7625,(R u15 Z302 15)⟩,⟨(R Z1389 u92 92),(R Z5092 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2276,(R Z5848 u106 106),Z2276,Z2276⟩,⟨(R u126 Z3208 126),Z6857,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4358,(R Z7794 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1760 u106 106),(R Z5188 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2501 u104 104),(R (R Z6142 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3326,Z7004,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),Z4542,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨(R u49 Z2717 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3591,(R (R Z7156 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3810,(R (R Z7379 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4822,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2148,Z5753,Z2148,Z2148⟩,⟨Z3006,Z6688,Z3006,Z3006⟩⟩,⟨⟨Z349,(R Z4132 u78 78),(R (R (R Z7669 u40 40) u92 92) u104 104),Z349⟩,⟨(R u94 Z1479 94),(R Z5113 u78 78),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2327,(R Z5982 u92 92),Z2327,Z2327⟩,⟨(R u126 Z3224 126),(R (R Z6894 u40 40) u104 104),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4408,(R (R Z7825 u40 40) u104 104),(R (R u76 Z612 76) u92 92)⟩,⟨Z1808,Z5454,Z1808,Z1808⟩,⟨(R u113 Z2529 113),(R Z6202 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z7029,Z3399,Z3399⟩⟩,⟨⟨Z811,(R Z4594 u106 106),Z811,Z811⟩,⟨(R Z1947 u40 40),Z5598,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u22 Z2769 22),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3639,(R Z7193 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u65 Z25 65)⟩,⟨Z969,(R Z4658 u106 106),Z969,Z969⟩,⟨Z1990,Z5659,Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6559 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,Z7459,(R u65 Z221 65)⟩,⟨Z1292,Z4859,Z1292,Z1292⟩,⟨Z2217,Z5784,Z2217,Z2217⟩,⟨Z3075,(R Z6749 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u78 78),Z7746,(R u1 Z426 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5146 u78 78),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R Z6934 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z686,Z4476,Z686,Z686⟩,⟨Z1848,Z5511,Z1848,Z1848⟩,⟨(R u49 Z2550 49),Z6256,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,Z7097,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u22 Z1086 22),Z4716,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2087,Z5708,Z2087,Z2087⟩,⟨(R u49 Z2927 49),Z6600,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3990,(R Z7576 u92 92),(R u22 Z264 22)⟩,⟨Z1344,(R Z4886 u106 106),Z1344,Z1344⟩,⟨Z2247,Z5828,Z2247,Z2247⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z477,Z4336,(R Z7766 u116 116),Z477⟩,⟨Z1723,(R Z5168 u78 78),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6076 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6980 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4515,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,Z5537,Z1896,Z1896⟩,⟨(R u113 Z2636 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7136,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7292 u82 82),(R u1 Z104 1)⟩,⟨Z1167,Z4803,Z1167,Z1167⟩,⟨Z2135,(R Z5732 u106 106),Z2135,Z2135⟩,⟨Z2981,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z314 15),(R Z4024 u106 106),(R Z7646 u92 92),(R u15 Z314 15)⟩,⟨Z1395,(R Z5098 u78 78),Z1395,Z1395⟩,⟨(R u76 Z2286 76),Z5858,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R u94 Z3212 94) 126),(R (R Z6865 u40 40) u104 104),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4370,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z550 79)⟩,⟨Z1765,Z5423,Z1765,Z1765⟩,⟨(R Z2505 u104 104),Z6162,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3351,Z7012,Z3351,Z3351⟩⟩,⟨⟨Z758,Z4556,Z758,Z758⟩,⟨Z1924,(R Z5566 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2732 113),Z6436,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,Z7162,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3826,Z7390,(R (R Z166 u12 12) u20 20)⟩,⟨Z1236,Z4828,Z1236,Z1236⟩,⟨Z2152,Z5757,Z2152,Z2152⟩,⟨(R u63 Z3024 63),Z6710,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4140 u78 78),(R (R Z7675 u92 92) u116 116),(R Z374 u24 24)⟩,⟨Z1490,(R (R Z5120 u78 78) u106 106),Z1490,Z1490⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6899,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4428,(R (R Z7829 u40 40) u104 104),(R (R u76 Z616 76) u92 92)⟩,⟨Z1814,Z5465,Z1814,Z1814⟩,⟨(R u113 Z2533 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7034 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4608,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨(R u126 Z2790 126),(R Z6480 u92 92),(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3645,(R (R Z7199 u82 82) u116 116),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32927 ok32927)
