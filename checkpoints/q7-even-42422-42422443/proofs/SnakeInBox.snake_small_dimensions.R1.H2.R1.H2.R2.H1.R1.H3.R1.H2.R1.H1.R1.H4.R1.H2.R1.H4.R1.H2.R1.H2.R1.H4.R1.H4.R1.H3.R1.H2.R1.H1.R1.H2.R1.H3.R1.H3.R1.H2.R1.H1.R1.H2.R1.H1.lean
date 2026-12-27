import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30827 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 120953527566372) (lf 155653)) (node (lf 88859811120682653817520134) (lf 7896134284241535614992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663621) (lf 1080966172667117626) (lf 663621) (lf 663621)) (node (lf 128108541542568) (lf 115455969452114) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321394720907) (lf 3178869) (lf 8560172056890246201400) (lf 86321394720907)) (node (lf 131403384971431) (lf 102262634922008) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448465) (lf 8855401042256591503444) (lf 14027448465) (lf 14027448465)) (node (lf 8255332403) (lf 108863060230186) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190542357) (lf 1080956280485314600) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 864776898415689756) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211594469526) (lf 945860934504169484) (lf 118211594469526) (lf 118211594469526)) (node (lf 9298289549712696230074) (lf 127556905664586) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 702640708586242064) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 9298113868637915480104) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 115455096930352) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 990873288056373268) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3260743) (lf 107759387836464) (lf 1597579)) (node (lf 31338833174565) (lf 9298239956233342550032) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 8043708263219759530048) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 111060070252556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301723143) (lf 3539325) (lf 8117459208518689669180) (lf 5301723143)) (node (lf 11215908654132681310224) (lf 138546787221528) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8043744303020015894674) (lf 1135039055815180400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389332) (lf 15570108464) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 981880387217866798) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 8043744272225569259548) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357961290) (lf 882786897200971796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245789) (lf 134155988795496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778255) (lf 7084252365015470014480) (lf 778255) (lf 778255)) (node (lf 70922862534705) (lf 7600923345159537033262) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925315) (lf 105015306715186) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 882786898073387028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3227987) (lf 828760195219259442) (lf 2617434119)) (node (lf 127555698237606) (lf 837761893560287256) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458639373) (lf 1135012667536113728) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 114359142055956) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 1080971122617221136) (lf 9002947964452679057476) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 131949449314328) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852499029) (lf 12819251250) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 114361557975096) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 107215269232704) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 7084369471799921393704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 12818186276) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 945832893065068556) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 9297915697060171284496) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 105015977803836) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 936842186350477348) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 8117504239017405317170) (lf 9597722763)) (node (lf 12617859212) (lf 963865983540641816) (lf 12617859212) (lf 12617859212)) (node (lf 936862535504150670) (lf 119854821228620) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991730552880) (lf 14093533220) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570256915) (lf 117658683621400) (lf 990906274479308880) (lf 5570256915)) (node (lf 134153036513428) (lf 8855220867485170778140) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510330671253) (lf 15570108479) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943288) (lf 111063828348996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537051025429) (lf 131952334995532) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 864783495485456424) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353237) (lf 860288695306485802) (lf 16980353237) (lf 16980353237)) (node (lf 1153058960071049406) (lf 7674755338759085572108) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1400995) (lf 8855274904083629555728) (lf 1400995) (lf 1400995)) (node (lf 5839052807) (lf 963870381587398710) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 108858899685446) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 101162317971492) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 1098971775351783466) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 8043735258429244735504) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 9298113878533520130106) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449976939) (lf 1098999268176199772) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940485) (lf 3252619) (lf 8117504242315940200504) (lf 9731940485)) (node (lf 1071961176664227982) (lf 954868679756480536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 1080980466855444564) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 127554758180906) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 837765199141748782) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 105013292859412) (lf 712789) (lf 712789)) (node (lf 70926889558125) (lf 120960238452816) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 837748699420622864) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 1080956277599633448) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 134153237332016) (lf 942187) (lf 942187)) (node (lf 3457287) (lf 7305712375291212873748) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1089541) (lf 3260747) (lf 111057922768944) (lf 1089541)) (node (lf 57728185999399) (lf 819740897712504856) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 8855392024062220468288) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 9396125708) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3473791) (lf 8560226102284798001212) (lf 11745239183)) (node (lf 1466419) (lf 113257751363608) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 107764958093380) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 108863597101106) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 107214061633582) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 981870488727535644) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 8559955859918876213260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 702640714760290320) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 864786794020339758) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8929278100447367282850) (lf 945860937456959544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8117477200926966628372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 9002893911361545863218) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 954855485616750616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114897932) (lf 113257751363660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 9932996628) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817677) (lf 95668450738200) (lf 9003002007648207601732) (lf 114909770817677)) (node (lf 12416606357) (lf 6715371533333206204444) (lf 12416606357) (lf 12416606357)) (node (lf 7852433429) (lf 12617244732) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 12348915768) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 981891934036115520) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 7084387486198430908456) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 111063492804644) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 7305712370893166362636) (lf 974943) (lf 974943))) (node (node (lf 10805813393) (lf 783705505100316688) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 9298239972726016966702) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 945863686705791044) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 111055640854564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 8560235103986494619698) (lf 11476787339)) (node (lf 12617859212) (lf 1135002771930857496) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 138546787582028) (lf 1712209) (lf 1712209)) (node (lf 140753663541480) (lf 16375513124) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 10939727896) (lf 1098993765584830546) (lf 12013707411)) (node (lf 31339772796951) (lf 819740899189112860) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 884831) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 127556503011396) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 963886881576763476) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 963862685006004264) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 909832139498405930) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 8117504218126684389388) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348921001831055364) (lf 7822284257551779889168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 1135007169977614390) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 990902981514461258) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 990899676335603748) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1098979471933243440) (lf 1335429)) (node (lf 127005875364007) (lf 8043744265628499492880) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1135009369001230394) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3539321) (lf 945857084065988664) (lf 1171471)) (node (lf 62125695688745) (lf 105561169854488) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 981902374564741206) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 12348489776) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408787) (lf 95662612267043) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1134992876326453276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991317) (lf 105013292957716) (lf 991317) (lf 991317)) (node (lf 68727329235005) (lf 120960372670546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 954842291477086224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 7822239238048180518958) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 882803389875388466) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 8560090972305744085012) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 120953527566384) (lf 2483200005)) (node (lf 57728186064937) (lf 954848888546885656) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 8855401031261475225664) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 93468420816916) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 107212047581200) (lf 891820485607211076) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 116556286296088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704933397) (lf 9932627988) (lf 5704933397) (lf 5704933397)) (node (lf 16443662549) (lf 120958225186866) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429905047) (lf 107214598504502) (lf 14429905047) (lf 14429905047)) (node (lf 12953526441) (lf 6862972514117985091624) (lf 12953526441) (lf 12953526441)) (node (lf 121510733373595) (lf 990896931314827284) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 882782497342259212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564827) (lf 7084306408210998558736) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 1080959575597350958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 105015709368376) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 936830093601931284) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891803995751956615) (lf 3539291) (lf 8560181060790966075442) (lf 891803995751956615)) (node (lf 12550791339) (lf 92367030124568) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 1080980466318344268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 393252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114359947894926) (lf 105564055535640) (lf 7748542346939895201862) (lf 114359947894926)) (node (lf 16443138197) (lf 7600815248872875294748) (lf 16443138197) (lf 16443138197)) (node (lf 64327135043605) (lf 13288333382) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 111063291478076) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 107215269593152) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 837761897721184296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 120959097602084) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 8117396131735627300876) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 8043564121643404345360) (lf 1319057) (lf 1319057)) (node (lf 125908377182341) (lf 7822257256844736544822) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 1044942878508122180) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 134148203610148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624500363) (lf 3342701) (lf 7231970454783723536440) (lf 13624500363)) (node (lf 61026184060971) (lf 954863182198259736) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965263) (lf 8043744299713359953998) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492304) (lf 114360350015526) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 837755297698627612) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653250196) (lf 860268902083624972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 114362497499206) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 1135023667417153620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 1134999473396219944) (lf 16980091067) (lf 16980091067)) (node (lf 17248788689) (lf 105015306240048) (lf 17248788689) (lf 17248788689)) (node (lf 2105597) (lf 81367081975828) (lf 2105597) (lf 2105597))) (node (node (lf 30239724216359) (lf 864770301345923088) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1080963974181027894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 1098989372571549770) (lf 7584161833) (lf 7584161833)) (node (lf 3309875) (lf 936859778536783908) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 909834881834975280) (lf 1335431)) (node (lf 8486322021408760414342) (lf 8855419019271705673744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 981890277923455040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3391869) (lf 7453367414664683094076) (lf 5301739535)) (node (lf 35737416572945) (lf 117653516156952) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410819158163) (lf 1135024762164019286) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 13556596784) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 954858789453594670) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 7896161312436369653788) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 828743701672427540) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 127558113624156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 79172890460176) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 7822257252446690033710) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 936853737799548978) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 7305793440084505690132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 134148204101680) (lf 13221601413)) (node (lf 12349415590) (lf 85769960259608) (lf 12349415590) (lf 12349415590)) (node (lf 59929625501773) (lf 981890279936835648) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 103364025614356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 878307490117713936) (lf 909834884116725828) (lf 1187857)) (node (lf 16308953267) (lf 117655797940248) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 778276) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 103366441533496) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410069) (lf 107214866939962) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 7895990182247599030312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241050) (lf 81371108990996) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056887) (lf 1098955282677268492) (lf 1056887) (lf 1056887))) (node (node (lf 855771900466610318) (lf 7895963147455695224848) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 565315) (lf 927837188803641390) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 891816086688284732) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1044916484659019796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3342685) (lf 8117477217419641045042) (lf 5033271307)) (node (lf 15772115115) (lf 864786790262095896) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300559) (lf 1080981565829988428) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184976) (lf 13153894436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812111379) (lf 5100822552) (lf 8117504252211544850506) (lf 1812111379)) (node (lf 16443220117) (lf 9297915703657241051164) (lf 16443220117) (lf 16443220117)) (node (lf 134704470319301) (lf 14094426194) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131113) (lf 127555966140476) (lf 8121131113) (lf 8121131113))) (node (node (lf 14698373275) (lf 116561319460940) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 7822284270745919422504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 134153237332004) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 8117450174931155845132) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 8855301946572114755638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 1098986074036666436) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 936846584397053988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 15944059559941) (lf 3457393) (lf 7305793459875714990136) (lf 15944059559941)) (node (lf 61026049810471) (lf 864793387331960856) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 981897976518230094) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 134151559610406) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 864776895462899740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 860288693293219852) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 13288439878) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581245) (lf 9298086847040151207976) (lf 1581245) (lf 1581245)) (node (lf 17181671584) (lf 111063492804656) (lf 17181671584) (lf 17181671584)) (node (lf 2105537) (lf 1044916484390027284) (lf 2105537) (lf 2105537))) (node (node (lf 56628540137479) (lf 981863889644388368) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047012421) (lf 8855301948771138011194) (lf 7047012421) (lf 7047012421)) (node (lf 132506789388457) (lf 990907379560972370) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506487) (lf 990906273405468708) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 127550597431332) (lf 90119)) (node (lf 100617059377319) (lf 8043708236831480463376) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094341) (lf 102262635069498) (lf 7047094341) (lf 7047094341)) (node (lf 131957033582760) (lf 1098993770618060882) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940491) (lf 3277173) (lf 882806689282687032) (lf 9731940491)) (node (lf 855780147877691534) (lf 1135009369000722456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 963886876543598676) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 111062083518506) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182728842672787832836) (lf 1080971124227833896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360342678) (lf 1044940126306500620) (lf 135254360342678) (lf 135254360342678)) (node (lf 2072701) (lf 13556875338) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 756683904919994384) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 963862687287787560) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 120959097602096) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 81371108605972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1098986069003108400) (lf 1335443)) (node (lf 57727112241189) (lf 1134986279257047056) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 8855365002464456196160) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788193594314408036) (lf 114358605185036) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3359103) (lf 9002902924058358759484) (lf 5301985295)) (node (lf 11216124835161333678120) (lf 963883575726948376) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929188018558074372242) (lf 105012756471820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 884784) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691175943) (lf 1080959579020197934) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023593) (lf 8855401011470265925660) (lf 66524816023593) (lf 66524816023593)) (node (lf 104575551798932480008470554) (lf 891817739512496148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245757) (lf 16375513196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 702640711807500304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96716463925156082222497824) (lf 7822284274044454305838) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 1098983324385181746) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002893894868871446548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7305793456577180106802) (lf 4765048839)) (node (lf 15570763945) (lf 864783491727163416) (lf 15570763945) (lf 15570763945)) (node (lf 59928551661581) (lf 954876376337989708) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 115458653700116) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090458612408334) (lf 89619862323216) (lf 8117513256112264724548) (lf 10035389090458612408334)) (node (lf 133603213598867) (lf 1135039055815114776) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820693) (lf 12819300408) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 115461069619256) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 927848738507571264) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 7822239234749645635624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 105015306240036) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 990868890009862156) (lf 1007727) (lf 1007727))) (node (node (lf 2214797329) (lf 6715398548333900709904) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 963865985822670894) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 891820484734795844) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 97859890708516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10403029131) (lf 3260771) (lf 8560226096787239862322) (lf 10403029131)) (node (lf 1540266) (lf 981880382318559256) (lf 1540266) (lf 1540266)) (node (lf 1071971074416656526) (lf 1135026961187029068) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225898279994892218925104) (lf 14764703780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570453523) (lf 117660831105048) (lf 9003056057440805912656) (lf 5570453523)) (node (lf 134153036562580) (lf 783712105122873372) (lf 134153036562580) (lf 134153036562580)) (node (lf 134705007206549) (lf 15570821224) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 114362363281476) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 13087211596) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 9298023796645367906344) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832803997) (lf 882810541734133802) (lf 14832803997) (lf 14832803997)) (node (lf 8658067577) (lf 8117477196528920117260) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 837748703581650960) (lf 1466531) (lf 1466531)) (node (lf 56630687883271) (lf 981884780365316150) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 936859779543466058) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 936852081955274788) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 882803388063301680) (lf 1106053)) (node (lf 127005875314855) (lf 8855391997673941401616) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829040082955) (lf 963872582892437562) (lf 58829040082955) (lf 58829040082955)) (node (lf 7315742795) (lf 127556167499880) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3342711) (lf 8560226100085774745656) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 963875879145439256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 9298239993616737894484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 11409391658) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187332) (lf 864786796906020910) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 981870486714155036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991319) (lf 81370236092436) (lf 991319) (lf 991319)) (node (lf 70926889492541) (lf 127557308317776) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6936696433977169445004) (lf 864770297587499024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457291) (lf 7453286327881157722132) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1098989367538040880) (lf 1409392645)) (node (lf 31339370061861) (lf 837755296490422296) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 954868682172563520) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 134149814779916) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3506559) (lf 9002947960054632546364) (lf 13892722831)) (node (lf 32439284424723) (lf 963886874261880856) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820755) (lf 127556167467103) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250566740) (lf 111062620389426) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 1080949680529866780) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139091) (lf 936853735786283028) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 666609717912698892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 6420223621556246741008) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 9298023799943902789678) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 990896933730746424) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 909808495837659156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 7453376416366379712562) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 963862685005709336) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 1135020364117164108) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 134150351650836) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 107214061027352) (lf 1044942872938086468) (lf 87970662170764)) (node (lf 16443187379) (lf 6862945485923151052828) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045637) (lf 13154902084) (lf 64327672045637) (lf 64327672045637)) (node (lf 113038991888536552793096246) (lf 134152767569976) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 837761894768394280) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 111057050353700) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 7231952416195958210572) (lf 909407) (lf 909407))) (node (node (lf 12953329821) (lf 7600842263873569800208) (lf 12953329821) (lf 12953329821)) (node (lf 5704884293) (lf 1135002771931463726) (lf 5704884293) (lf 5704884293)) (node (lf 7047274567) (lf 945863680263340100) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 114354578391076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 1540236) (lf 837769590141796376) (lf 1540236) (lf 1540236)) (node (lf 5436465229) (lf 7896161339924160348238) (lf 5436465229) (lf 5436465229)) (node (lf 132507124957392) (lf 11140464678) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161191059) (lf 13087211544) (lf 1044956067077619804) (lf 14161191059)) (node (lf 65424767508531) (lf 7822239228152575868956) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653364884) (lf 16375513151) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 13154222148) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 981901280086278228) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559227) (lf 981877083783921704) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 945860936517435434) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 936825695555420172) (lf 8658034753) (lf 8658034753))) (node (node (lf 10773348921001831055364) (lf 7896071233846752313360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 8855364996966898057270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161895) (lf 990902975072010314) (lf 7584161895) (lf 7584161895)) (node (lf 3162419) (lf 1044942872669356068) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 990895278289027120) (lf 1597573)) (node (lf 6715398561535624495238) (lf 8855401004873196158992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 927847081589702720) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 9395535884) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3187075) (lf 990893080339775544) (lf 1140973579)) (node (lf 35737416622097) (lf 1135012667535654936) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 9298140915524447191126) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 12616958000) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 95668450983982) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 7896134290838605381660) (lf 1515577) (lf 1515577)) (node (lf 696345) (lf 81370236190740) (lf 696345) (lf 696345)) (node (lf 68726792364093) (lf 127557442535506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 963849490866044944) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 8855256906177794457646) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 891817741525762098) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 8560117993903508357140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 1098999263142838320) (lf 4630683653)) (node (lf 10920940896786848227366) (lf 963856087935844376) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 51132727140421) (lf 963875881427320896) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 9932505108) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 783715955024183312) (lf 7674755369545411149892) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 1135023662652096536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 12819005460) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 127555295051826) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 878307492936286266) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 7084333443002902364200) (lf 105565532897448) (lf 105565532897448)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054572732) (lf 909804095509135372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237135) (lf 756683907336044560) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 95665565302830) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 1098983324787834936) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8117513229723985657876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3178845) (lf 9002902918560800620594) (lf 1138699)) (node (lf 11745452171) (lf 1134999473395925016) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 116556286296140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 11945787428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114359947894924) (lf 107215269134360) (lf 909835983628353606) (lf 114359947894924)) (node (lf 12685090965) (lf 7822176177757792567324) (lf 12685090965) (lf 12685090965)) (node (lf 121510330785989) (lf 13557555274) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 114361826410556) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1135014321366990912) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9297996775047603634216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043788) (lf 120952655151140) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105583) (lf 828739304498331660) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 8855220860888101011472) (lf 1581217) (lf 1581217)) (node (lf 125358554259650) (lf 837769594302578742) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 1044942872669577284) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3285391) (lf 7453331383668640809016) (lf 1155085)) (node (lf 26941189316623) (lf 1080963973643681816) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 963883578008715342) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 115459861659686) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 7822257242551085383708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 115462009143366) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 7822347321140702724136) (lf 12685107357) (lf 12685107357)) (node (lf 14832771233) (lf 105015708942384) (lf 14832771233) (lf 14832771233)) (node (lf 17249050817) (lf 801722100888141844) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724199943) (lf 9298023783451228373008) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1135007169977974838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 945870277333106768) (lf 8121032745) (lf 8121032745)) (node (lf 3326259) (lf 990902974870536228) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 936856480001851440) (lf 1597575)) (node (lf 8486322024707295297670) (lf 981863891657768976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1080969471202000960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126030764498567338) (lf 103363488743436) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239499) (lf 3416479) (lf 8117450201319434911804) (lf 3154239499)) (node (lf 62126769446953) (lf 119852807847960) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 1080983765390327898) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 13959299120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 954870335063883822) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 8855392004271011168284) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 860290892853379092) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 14764834908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1134986279256260624) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 945860937054306354) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 6936804531906789441586) (lf 13221666949)) (node (lf 127555698237606) (lf 1134992876326060056) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132727140365) (lf 9298140903429819285568) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 107762072190996) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175854093) (lf 954852740864573456) (lf 9002920942854914785348) (lf 26939175854093)) (node (lf 12550824083) (lf 1135024762163740696) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 12819152934) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 107764488110136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598996) (lf 1135014320964337722) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 8855220874082240544808) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126020867820175514) (lf 1098983322371915796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056879) (lf 882782497342357516) (lf 1056879) (lf 1056879))) (node (node (lf 1318945) (lf 8043537100045640073232) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 8855392014166615818286) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 909830485197799484) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885902347) (lf 3318163) (lf 8560199075189475590194) (lf 2885902347)) (node (lf 15771984011) (lf 95662612267032) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967751) (lf 117655797940300) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184944) (lf 13288128548) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3422724115) (lf 13086851096) (lf 936859780415881290) (lf 3422724115)) (node (lf 103366442500244) (lf 7084333436405832597532) (lf 103366442500244) (lf 103366442500244)) (node (lf 117112149942421) (lf 14093639762) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 12617351228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 117653516156963) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7896071247040891846696) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 882796792805621798) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 882782500026875916) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 8855256889685120040976) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 864791192066850870) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 1044932977064558628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 7453367412465659838520) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 102259682131992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 9298140911126400680014) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896979) (lf 11408900138) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944596496403) (lf 878297596123529256) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 7822284264148849655836) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 882810539720867852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 134153707094086) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 119859854639194) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 8043735271623384268840) (lf 12953559197) (lf 12953559197)) (node (lf 140752254009504) (lf 111057050353712) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 1080943082922934288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663623) (lf 864793391090106426) (lf 663623) (lf 663623)) (node (lf 131957033582820) (lf 990907373118521426) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277113) (lf 114356457701412) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155659) (lf 3277117) (lf 134148204101668) (lf 155659)) (node (lf 96218610196615) (lf 927820696129224720) (lf 96218610196615) (lf 96218610196615)) (node (lf 860229) (lf 1135009369000869946) (lf 860229) (lf 860229)) (node (lf 131957033566376) (lf 120959097733212) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10537246859) (lf 3309941) (lf 8560181064089500958776) (lf 10537246859)) (node (lf 1071961176664260774) (lf 105558217064472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773392) (lf 9298122900026426048596) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 114360618450986) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187346) (lf 92369916461096) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 927827290380402716) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360244374) (lf 105012756578316) (lf 135254360244374) (lf 135254360244374)) (node (lf 68727732084845) (lf 134153975529546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572181645) (lf 783705503086870544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548445) (lf 981877085797302312) (lf 1548445) (lf 1548445)) (node (lf 876647) (lf 127556167467056) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 1098959680723877908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3162443) (lf 936859778536783920) (lf 1597587)) (node (lf 31339370061863) (lf 756690501989793816) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921869) (lf 927847084408291392) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429734148749317144652) (lf 120955675049996) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3383707) (lf 8117477222917199183932) (lf 9731956875)) (node (lf 11216124826914795094032) (lf 981897974504865816) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8929206032956583854226) (lf 105013293342740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681428) (lf 16375513136) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838659591) (lf 1080971124630487086) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023577) (lf 963856090218020892) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 891794096455729172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 7231790286609372577804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 7895909104260166680592) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241712) (lf 7896071250339426730030) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 882810542673657912) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 8560181044298291658772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9666409167489918418951) (lf 3293523) (lf 7453367409167124955186) (lf 9666409167489918418951)) (node (lf 1400875) (lf 92364077334552) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 963883575726948428) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 120956211920916) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612408332) (lf 107212048367632) (lf 945863681135755332) (lf 10035389090458612408332)) (node (lf 8929061901273685835922) (lf 138546787581976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433477) (lf 12348809272) (lf 7852433477) (lf 7852433477)) (node (lf 7986798679) (lf 120958627840056) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 954870336271843392) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 819747499211669544) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 105015708942372) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 76973062094860) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 6862972500923845558288) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 981880384332185646) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 101158828245028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476770955) (lf 3309923) (lf 9002947954557074407474) (lf 11476770955)) (node (lf 1392780) (lf 1080959575597105176) (lf 1392780) (lf 1392780)) (node (lf 1071971074416623758) (lf 131949449314380) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 15570108452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 119859854393368) (lf 1098992666073202768) (lf 10134659219)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 15570108511) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 115461874925636) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537319477269) (lf 954876383787122766) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423172670715281436) (lf 927833887450169384) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16980353181) (lf 882798991828877354) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 909804097791148044) (lf 8658067569) (lf 8658067569))) (node (node (lf 1315073083908046852) (lf 864770298393133072) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821735768159698950) (lf 1080963973643862070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 945866985240674378) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 909834881834975268) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 882806686598234160) (lf 1138821)) (node (lf 127004935774343) (lf 954842293893496848) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291233317385855918146) (lf 9298122885732774887482) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 1099005865245966440) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 3424633) (lf 936849884811231288) (lf 10537246853)) (node (lf 35737416622121) (lf 981890277923356696) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 1135023662652391508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 134151828045866) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 864786790463569966) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1080949679992700956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712729) (lf 747678908379611156) (lf 712729) (lf 712729)) (node (lf 68727329366109) (lf 13959528528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 79169937670160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 1134999473396580392) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7674647256766074994708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 114356457701424) (lf 2483134469)) (node (lf 57727649128485) (lf 864776894657298456) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625469003) (lf 9298113881832055013440) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 9932406804) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 95668450910254) (lf 990895279363031100) (lf 11745222795)) (node (lf 63225878470707) (lf 981901273039798296) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933445) (lf 12818939916) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576213) (lf 114361155321906) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 9298239962830412316700) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 945860935041040404) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 76969035464716) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269911) (lf 6715371526736136437776) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 963865983540887598) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 1044940129259290680) (lf 7315726437) (lf 7315726437)) (node (lf 3277083) (lf 8117504222524730900500) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 7748524321546269409330) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 981877083783626776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523139655) (lf 963886874261880908) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 11140382756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114358941237388) (lf 107214597963800) (lf 9003056050843736145988) (lf 114358941237388)) (node (lf 12685041813) (lf 7084306414808068325404) (lf 12685041813) (lf 12685041813)) (node (lf 51132995510293) (lf 13154115652) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 107764756545596) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 7822257249148155150376) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 114355585286180) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 7453313345080875483148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319069) (lf 7822203192758487072784) (lf 1319069) (lf 1319069)) (node (lf 5167947781) (lf 7084387493895012302902) (lf 5167947781) (lf 5167947781)) (node (lf 7047274535) (lf 990899682979577924) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 115454224236580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 8560280139982768406578) (lf 11476885643)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 8043735292514105196622) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541456) (lf 101166210285606) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 138551552344088) (lf 1099005860212736104) (lf 12013723795)) (node (lf 30239992635415) (lf 8855256896282189807644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 16376127604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255135803) (lf 134153572876356) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 1080980471888609364) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548475) (lf 1080956277062467624) (lf 1548475) (lf 1548475)) (node (lf 778327) (lf 105014769844266) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 990868891083964428) (lf 8657969217) (lf 8657969217))) (node (node (lf 1315106069256880132) (lf 8043645186436697161744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 963883583311200390) (lf 954863184614424630) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 111063493083210) (lf 8121098345) (lf 8121098345)) (node (lf 3195187) (lf 107759387836452) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 103361341259824) (lf 1138823)) (node (lf 8486322024707362447522) (lf 963849493148254224) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 954868679756578880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 9395634188) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3219847) (lf 1044936275868319800) (lf 1140973575)) (node (lf 62126769446959) (lf 113254932774936) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 1080981566367072342) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 13153894448) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 95662612439086) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 8043708243428550230044) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120868889) (lf 860285395295158292) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419804) (lf 14093746258) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615890572) (lf 981863889643962384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 819750797746552878) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 891810589130145842) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 828743702544842772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 127550597431344) (lf 4630814725)) (node (lf 10920940896786848227364) (lf 981870486713761816) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59928820162629) (lf 9298122889031309770816) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584210991) (lf 97866467393556) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 7748542345840383574084) (lf 13892968591)) (node (lf 12550856883) (lf 981902372551442456) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045651) (lf 9932890132) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 11946262578) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 954870335869190202) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 783718699239850024) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 1044940126843371540) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153060609204125884) (lf 936825693676011532) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564823) (lf 7600815242275805528080) (lf 1564823) (lf 1564823)) (node (lf 1153027620231119008) (lf 1135002771931103278) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 882810542942093372) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 990873289130475540) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006739467) (lf 3244381) (lf 7674755359649806499890) (lf 1006739467)) (node (lf 15772016811) (lf 819750793317302296) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300615) (lf 1135023662652096588) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722499121) (lf 12348489764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 5100560408) (lf 8117504250012521594950) (lf 1204243)) (node (lf 16443220153) (lf 8855193845887406506012) (lf 16443220153) (lf 16443220153)) (node (lf 134705007206611) (lf 13556768842) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 115461338054716) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 116553870311459) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 864783492532666408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 127556167467044) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105535) (lf 7453367388276404027404) (lf 2105535) (lf 2105535))) (node (node (lf 1335331) (lf 783705508053106704) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 864791189114060854) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 107764958199876) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559)))) (node (node (node (lf 15944059559947) (lf 3375473) (lf 7748479288848530505784) (lf 15944059559947)) (node (lf 61026184060967) (lf 100063611633688) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255348851) (lf 120957419880486) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 8855274910680699322396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151175) (lf 105012756086796) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 120959567364166) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 1080981571400237142) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 17181671632) (lf 107764957872176) (lf 17181671632) (lf 17181671632)) (node (lf 2105585) (lf 882786895388770324) (lf 2105585) (lf 2105585))) (node (node (lf 56628540203047) (lf 954842291477512208) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399685) (lf 864793388137316410) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 990906273606893648) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 111057922768932) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 945863679390810160) (lf 1204363)) (node (lf 1384489) (lf 9298140877041540218896) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 105561169952832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 107761535320076) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723147) (lf 3473789) (lf 882808888305942588) (lf 5301723147)) (node (lf 62125695639569) (lf 131948912148504) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410953375891) (lf 9298239996915272777818) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 14093533232) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 963865988708352046) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136297) (lf 954848890963263516) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072694859) (lf 846758100181942292) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852565098911132447113276) (lf 134155183489116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778267) (lf 6198808649475800924176) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 837765196256067630) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 990896933328093234) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 107762072780933) (lf 3539279) (lf 7231952437086679138354) (lf 107762072780933)) (node (lf 15570641062) (lf 783718697226534936) (lf 15570641062) (lf 15570641062)) (node (lf 59928820162573) (lf 1080969471739166784) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728588) (lf 954870333050617872) (lf 8117504248913009967172) (lf 10035389081661512728588)) (node (lf 16308986035) (lf 1080983764853276696) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 1564720) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 105564055633984) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 783718702192640040) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126020317460381850) (lf 93464864047140) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056863) (lf 909804095509233676) (lf 1056863) (lf 1056863))) (node (node (lf 2214830105) (lf 8855193839290336739344) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 954858786567913518) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 945860937725395004) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 936839987327189028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033517067) (lf 3514795) (lf 9002920932959310135346) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 927837185984806936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 1135024762163740748) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225344864161882050265136) (lf 13556596772) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5570207763) (lf 113262784528408) (lf 990902975944425546) (lf 5570207763)) (node (lf 134153036562610) (lf 783712102170083356) (lf 134153036562610) (lf 134153036562610)) (node (lf 134704470319253) (lf 14765514844) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131065) (lf 134153036005436) (lf 8121131065) (lf 8121131065))) (node (node (lf 1286173) (lf 117660831105100) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 8043645199630836695080) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 105014769352746) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 9002893890470824935436) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 819734305072136208) (lf 417827) (lf 417827)) (node (lf 5839118407) (lf 9298023804341949300790) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 945864779774967878) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 97863783039012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9887797105876965343236) (lf 3506545) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 91277957943850287122137102) (lf 954865381221548056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 1080977168320561230) (lf 7583965201) (lf 7583965201)) (node (lf 7986896947) (lf 101166478721066) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190509587) (lf 864783498371137576) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 8043645193033766928412) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 909832137485139980) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 114362765934666) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 131954482544752) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 8855392010868080934952) (lf 16980123837) (lf 16980123837)) (node (lf 17181573280) (lf 114355585286192) (lf 17181573280) (lf 17181573280)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952419553314) (lf 79172890886160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047094343) (lf 954865381221695546) (lf 7047094343) (lf 7047094343)) (node (lf 1080992019110461608) (lf 1044950569250971730) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 1098992666072973348) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 909820588183650346) (lf 286739)) (node (lf 127005338443943) (lf 7896161305839299887120) (lf 127005338443943) (lf 127005338443943)) (node (lf 860241) (lf 954865383637680186) (lf 860241) (lf 860241)) (node (lf 1925227) (lf 120953527591004) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3342709) (lf 909828287046959160) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 927847081589604376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 115460130095146) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981044251920580612) (lf 819750800632234030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 954848888547278876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 1098983321835044876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732019261) (lf 115462680232016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730837) (lf 819734300642705424) (lf 121508719730837) (lf 121508719730837)) (node (lf 2072765) (lf 9298140890235679752232) (lf 2072765) (lf 2072765)) (node (lf 942183) (lf 12818677808) (lf 942183) (lf 942183)) (node (lf 3408135) (lf 7231925398996240449556) (lf 3408135) (lf 3408135)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 990902974870536240) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 783712100156669976) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 7896161332227578953792) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 127552744914956) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956871) (lf 3408255) (lf 909830486070214716) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 1080977167783411736) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8929206034056095482002) (lf 105014769737770) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 107764085456946) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 95668451344430) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 9298122869240100470812) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 909832138022010900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 7453151215494289850380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319063) (lf 8855139796094808195088) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 8855301942174068244526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 882806688410271800) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 7674755343157132083220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 7748515314347014651954) (lf 11208351879)) (node (lf 32438747488267) (lf 927833887449874456) (lf 32438747488267) (lf 32438747488267)) (node (lf 100344237589254090412032012) (lf 981897974504865868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911055) (lf 127553281785876) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 107212852920344) (lf 990899677409542212) (lf 114908697059469)) (node (lf 12685090995) (lf 6420223628153316507676) (lf 12685090995) (lf 12685090995)) (node (lf 5704818709) (lf 12819333180) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 127555697705016) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957988797898440714) (lf 963877535526600768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 9297978760649094119464) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 107758515421220) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 7231925394598193938444) (lf 974959) (lf 974959))) (node (node (lf 4362346513) (lf 7084333429808762830864) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 1080959576134516782) (lf 1728707) (lf 1728707)) (node (lf 134155989721284) (lf 936856481008582724) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178789) (lf 107756703318052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 8117513246216660074546) (lf 13624254603)) (node (lf 12617859212) (lf 95665565057048) (lf 12617859212) (lf 12617859212)) (node (lf 1071970524325265550) (lf 1135039055815114828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419314385) (lf 884772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 131954482479128) (lf 990907373990936658) (lf 10403094675)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 1564780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615723) (lf 120959433146436) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 113262784872526) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423205656265465914) (lf 954855485617045544) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053717661) (lf 891806191083634730) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 9002920912068589207564) (lf 8658067521) (lf 8658067521))) (node (node (lf 1315106069458231330) (lf 7600923328666862616592) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 127008023109831) (lf 100063611813942) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 936856480001851428) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1044936275599491120) (lf 1204357)) (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 9298239979323086733370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 134153237332076) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3449251) (lf 9002947957855609290808) (lf 702640716170477700)) (node (lf 26941189333009) (lf 1080969471201902616) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 8855419057754612645974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 11945787440) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 878307492130979886) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 85769960652828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 860280997248581652) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366077) (lf 134154378182736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 927820693310210064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 7084369475098456277038) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7748434233061047418900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 115455969345584) (lf 4630618117)) (node (lf 57728185999397) (lf 85767007469592) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 8043744292016778559552) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 89619861536784) (lf 7453376426261984362564) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1080980466318344216) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7852433491) (lf 9396019212) (lf 7852433491) (lf 7852433491)) (node (lf 16980549875) (lf 115460666966066) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 954870335600754742) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719529) (lf 1134992876326813724) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003542139083) (lf 945837291984273428) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 828739301008506892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269903) (lf 6862945479326081286160) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 981880382318805038) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1044936275599810616) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 8560226080294565445652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 8117459203021131530290) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 1080956277062172696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 981901273039798348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 11408850980) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233932) (lf 107214866432024) (lf 1098986069003436100) (lf 936836693155233932)) (node (lf 16443220147) (lf 756690504405811228) (lf 16443220147) (lf 16443220147)) (node (lf 64327672045589) (lf 13289119814) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 108864268189756) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 105564055994432) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 8855274917277769089064) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 115455096930340) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7674674273965792755724) (lf 2105595) (lf 2105595))) (node (node (lf 12953329809) (lf 7895990169053459496976) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 837769591349788726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 990899676537126980) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 120952453464100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624369291) (lf 3260781) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 26941189349415) (lf 100060658843672) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523155985) (lf 9298113889528636407886) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731804368) (lf 107763280150566) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 819740902141902876) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 16375513183) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 111063962566726) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 116561319755860) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 92367030419496) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1098983323848310826) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 1098955282677858316) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 9298113876334496874550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 111057922941002) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 1098986069003108388) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1098981670956531760) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9298122862643030704144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 963875879145537600) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 97865930522636) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3375485) (lf 1098979471933669432) (lf 3154255887)) (node (lf 62125695688721) (lf 116553870311448) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 9298239994716249522262) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 13288128560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 927837191689322542) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 8855364982673246896156) (lf 35737953558553) (lf 35737953558553)) (node (lf 991257) (lf 860288693830090772) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419772) (lf 134154512400466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 1080943082922508304) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 7084387489496965791790) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 909832140035276850) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 8560136008302017871892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 1099005860212703280) (lf 10000375941)) (node (lf 128105521160359) (lf 1080949679992307736) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 8855419045659984740416) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 101165002326036) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 8117477227315245695044) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 1080981565829988376) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 1564708) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 134152364916786) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338296188949) (lf 963877535123947578) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064487979) (lf 7822203205952626606120) (lf 33539064487979) (lf 33539064487979)) (node (lf 990912328639266970) (lf 105013293449236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056891) (lf 76973061996556) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 7822176171160722800656) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 8855364992568851546158) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 882808887433527356) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 9003001981259928535060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 7748542335944778924082) (lf 2885787659)) (node (lf 12550758539) (lf 837765192095219736) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 981902372551442508) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 12616957988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 10939367448) (lf 990900776921169990) (lf 1543675923)) (node (lf 16443187349) (lf 756690507358601244) (lf 16443187349) (lf 16443187349)) (node (lf 121510330785941) (lf 13959422032) (lf 121510330785941) (lf 121510330785941)) (node (lf 1112522164304265398) (lf 120958896275516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14698111115) (lf 116559171977292) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 7600923341861002149928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 12818677796) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 7674728317161321299980) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 9297942718657935556624) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 7822284278442500816950) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 107759388057668) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 909824986230177828) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143932939) (lf 3408241) (lf 8117414170323392626744) (lf 42333143932939)) (node (lf 25841409253391) (lf 1135007169977434136) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 8855419053356566134862) (lf 7583965261) (lf 7583965261)) (node (lf 7852679251) (lf 127554489745446) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 107212853674012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 837755300651417628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 860285394758287372) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315739) (lf 127556637229126) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 117660831383638) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 927833890268758056) (lf 139100906021021) (lf 139100906021021)) (node (lf 14765654176) (lf 107758515421232) (lf 14765654176) (lf 14765654176)) (node (lf 17248952513) (lf 936830091722522644) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628003266567) (lf 963849490866470928) (lf 56628003266567) (lf 56628003266567)) (node (lf 581701) (lf 7822284280641524072506) (lf 581701) (lf 581701)) (node (lf 132506789404841) (lf 114356457824336) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 945870276460675108) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 990899676335603760) (lf 1335435)) (node (lf 26940786663461) (lf 1080943083460100112) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 1135012667535753280) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930661) (lf 108861046964236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239495) (lf 3506557) (lf 7453376421863937851452) (lf 3154239495)) (node (lf 62126769446929) (lf 8053686296) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056162730178) (lf 1135026961187274842) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 14764703792) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 963877534318641198) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 9298113862040845713436) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 882810540257738772) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 15570141288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 6420169578360718196752) (lf 188431) (lf 188431)) (node (lf 35738222010417) (lf 864786791067549742) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 1044940128856637490) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8117450179329202356244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3162451) (lf 7305739413381651562546) (lf 1105927)) (node (lf 127555698237606) (lf 819747494782369816) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625468997) (lf 9298239982621621616704) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389090457605750796) (lf 981874338628845584) (lf 936856481880997956) (lf 10035389090457605750796)) (node (lf 16308920467) (lf 119854821228568) (lf 16308920467) (lf 16308920467)) (node (lf 6241820741) (lf 778288) (lf 6241820741) (lf 6241820741)) (node (lf 8121147495) (lf 111063023042616) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378259) (lf 105558217089088) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 9297942731852075089960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 4228251684) (lf 1810525) (lf 1810525)) (node (lf 1056831) (lf 936825693676109836) (lf 1056831) (lf 1056831))) (node (node (lf 2214830097) (lf 756683910288834576) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 990895278490615868) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 909820588183601188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 80396297311661228071944203) (lf 3162467) (lf 7748569357542543196210) (lf 80396297311661228071944203)) (node (lf 12684976269) (lf 954858784151683096) (lf 12684976269) (lf 12684976269)) (node (lf 1071971074416656582) (lf 1080983764853276748) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225898279995991998988336) (lf 13959299108) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422773267) (lf 116561319460888) (lf 1098989367538319434) (lf 3422773267)) (node (lf 134152768077972) (lf 7822203199355556839452) (lf 134152768077972) (lf 134152768077972)) (node (lf 134705007206597) (lf 14764728412) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121032761) (lf 108864805060676) (lf 8121032761) (lf 8121032761))) (node (node (lf 15944730714125) (lf 119857706909772) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 860285396771553322) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 7453376395475658784780) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 7084387473004291375120) (lf 1368227) (lf 1368227)) (node (lf 6912925767) (lf 954863182198439990) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 990900776048754758) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 846777889042399268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9887797112474035109892) (lf 3539313) (lf 8117450199120411656248) (lf 9887797112474035109892)) (node (lf 96218744414351) (lf 981886979388424216) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 1135020364117508174) (lf 16174948559) (lf 16174948559)) (node (lf 8255332435) (lf 107763548586026) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496389) (lf 878307491728326696) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360342726) (lf 909804096918732812) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846119099) (lf 115462277578826) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 138551552344184) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559197) (lf 954855488033030184) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 115461539381296) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 882786895388868628) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 7822347307946563190800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860231) (lf 963872580610654266) (lf 860231) (lf 860231)) (node (lf 1080992019110461608) (lf 115461539594322) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 115455969345572) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p30827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c21eac3c107a90f661e083d887a70f041e9441b878a106a20cc3c508310c2e1cc830a861f0e64187431187320c4224fc3c7093d0d661cb835886a70e5c1a94351872e0d4210cc1df043108560ef82148437077c10d44a7878e129a250c3c70941084e0ef821287e30f0c1f8430987320c22186c399061944160569104858b078c162425d83c209721f9c3c307e50fbe1e183ee87d70f0c1f543ed87860fb220ec3c50839107e1e2841e894b0f1c25243af872a0eba1d6c395075943fe1e290fe8707072c1c1513f873244fa8fdc0392225189e0ef86269f7f00ec7df488f81a2011c10b47a9911e1ea2143c2130432178414347bd8f7a068a3ebc88f0fad1fde44787f6a3f3011c0dc5121a2420ac28fbd1f30d4d47d63208668a3e7207444251f18f4a22128f7c1e30dea1bbc16251ed816202b401351eb8ac215e28f4c39b015219c28f3c1c106ba47960a08170a3c705c43dcc8150f7147860a286ed091214928efc6f506a547762ee8600a3b718f431d85a8911b223c4464a3fa3b647745218319147d4776192831f1681476e193831d064629b28e5c42908863d9a5a2cb45239547661e383c109d924e649c88f6a3af052c042818aa3ab1dbc3964c0b98660d7460551d3953e01ec4cc51d195220d74540493992a20d7449c51cf878a18642d44355872e0d528e6c60d00ae162c12688670fc3201c3f04b45a39a0c8418b8b44a39b2d8418d8bdaa39729d452883151521472607584a48bcb17942f08760a38f09441a942b183ba0ac28e2c2971751128e1e380eb0945470e37a8354a3833074587835d180546fe1e384a2a237077c2ee82148fc7446c3f151bd812e09f21abc39706ad46ee1cb86f506ad46e60a6819085130e6c14451b7872a072c1d651b5850a46ce32486450b5146c60ed8057049d0ed63bc83b4a35f46bc8d88f5908523db28d8d1af2362109c7ad51b1885a46be7b28f63087e3d528d6c7650e3144661de860f2232469a8d5c42f0856431a8d4c02f2349469e0ed805d049d46962db83ce903b216c40e51a381ba00c425e9135108744bc08347a590b61e920f5c5bd03ae210c41f887311261f3444081eb064e1a9a8d0c81f0f4f201c3d3519f887e1104714519d8b2e166438050b38bce42ca8cdc4810156118a1d8c3950ef2074c1d851998ef2074c1d951978c6a0e4c14b809704f546563b286e90c42151438d865f10ef226444d887687070e0c8c9c773076546463b383a6a31f073c1d947358116021439a8047004d46362dc860d03b6015c8a5824d23171f643e3518983a244228c2c77923091fae02e824c81a7224c3f540cd81a606a4066518785220a6c4e3518583a615f2860d0c10b7a16e486750c19fda16d47f750bfa18242fc2dd90e4a18316d42db90c0a30703d425342f787220bda8c0c2fb216545fe033841aa2fb443c0138149037145ee45287e28f63226c3d851798de21bbc2d451098152034210bc1df042d436e033841ca167077c8844f6ba05a10a48124f579ed642fc7ab90b29ed7436c21584291ed5436e86d84431ec145de30a841d0832007c37b85a8a2eb3b8c78684291df945ce1ca83b4a2e317042fe516f833603028b6c1430a4d3d5e21884291ead45ae31a82910cc1447e05a911ea2d3019c20f51679dc63c342218e22a2cb18542d450bda17a42fc2208f6aa17b10fc2228f569ed33da48708443217907c61c881f10c6a09f40cf82f8a2c71bb40a28340a2c30e5c37e863b0ec1457e2b1857887af00ec1eb419583a60ed20c9c193034a06528aec6410cd9456e0ae8568a2b31dbc39551578b02455643687caa2a71c342228628a2a308b40f4514f8b2616341f7514d8e1a133c354514b83ae00b40f651498c1618928a3c1d703d945163068624a2872064436c88910d9450638786a8a27f1b54098830c904b20944498816a27b193c242513b904a224c3e351398b7600cc26883cea26f12f406e8108a26b16f40f651338daa04c42815131821244be3e687a390e61e8a896c03907ad44ae31f866ca24f06a40d382890eb60c3a338c641051118ae1e291268c4f177411b8301009608622c0c62b0b02189a335c66b0ea619c2894c60b085a18a2893c61900e21072892c5a90c9a1a1c3b0512381ce03940dc51218fd6224c440511f8c96118a88ec39b050d43d632584668e6b05dc0be80850372039487a47338e661d3c39a50f583be023c013817702fa43d288dc8a510e9445644988249f7f0f0488a48698c1a182c7df47d991261f623f6c42d203d1dfe3bf88428efb1df443447d58faa22543f6511988221e0c3ef5117912a1f5288ac5c509ca0f62889c3c10b860f5a141c39b050520ae1e083d68f071e0c41551118faa22543ed47d391261f4a3f7c7ef0fbb22243ee479b90f61e6a887c12b025e009a886c12d0252009a1d9c3950765442e04b8293018544260278218a20f1ff4452889687530e341d451058eaa1d4c1298286a20710fc7845101834e06b40c850ff8296053c20f507ba1fe421c221907aa1ff10c42159082a1fb077c00d859b043507a60eb81e8a1f31d543a7814d06a92306460894d11720a5c48748c1a1f2249414988c0a1f70a5414f89c4a1f30a5414f88b4a1ef011c87ac04b037143ce14a829f13a943c601c83d89f6712b425f8fb2a1df43bc716802d1c2143be01580311c25) (ReplayFast.packedGroup 6 0xcbc8b987510ea64b6a972c7b902e54b8e3db8802a46b0504375923502e54b863dc8718a5bf094c88e52dd900e200a96bc203050a0a0c3ad92d6a5b7080c96cc28925af06cc187527986d649e296ac25123c302d48f052d38f2a207a939c1cd24e54a661cb9298a5a306bc06852cf8bc60fc2966c7b102e54b2e0a7855b03214b260ac83549ed73dac80d52c783a21dc42be416f820205ba962c3a9258705cc960c7b710214afe3109152a45f1dc491752bd8eea15f295dc76f22b949e693e8251076606940d49278a5731d6491d52b78dda21ea95ac777231d48463b89210a567091493ac14124e9052e0a4814b004d49d61b09274a327073c8c952b18f361eb2957c84b106d4ab62f891a4a5570524087818ea5531d443ab8730a54f097413452a58ee21bd439852a39e863cec2138f3ca54310ac810529f8d9a1d8294ec409253718e422852998df20d54347c68f0ec14a5e0e592958eee0eca949c63904f54a4687f8466a4f7053493d528fa51e11042179018a51f407c2159026a51b185c12e528b8dfa0d5a944c6f30ab21cc2943c7c7228d454e04b863522a546ee128923b035e46ea942c14106ba05ca941c3630ece0ea2940c0970526030293fc5f90cd149f6128874f0ea60d5c0d7923aa4f7094493cd23b0eb20d5a93bc14124eb1bac1a152738eea15ea938c5c507b149be3b3926d875249ae38d926990ca202a933c203061e06cc33852658122066c331526380720f5291cc76d247149860cd9242a4bf1f4440f525da2f61e5a92dc5590af1496637684090a4d495e12a861aa4ab02240665253a21a0c3a928c0a308a5493e2348574a49b1bfc29e524b8112020c013524981a61f0415886c70c621f12923c293012e490a922c037011d490e1d492150181490605380d0a47f18d414a9238a47b02a491dc251223948e690c920b0cbd48de31087650aa2050c37484090e36487c29352358e361ee63dc88a0a46705143768342a2df45bc0b952318bba085a917c1cd0aca15ea916c1cd0af948ae0a7853aa453125429a52278c661142912c5e707e1488e0a1854924431ba4293521f900e227a90ed1550c51486e0ac86ff0a751cee08081708cc70d0c122911c8cbb198c39d865ca433070490bc76d075148563ce8810a42702a488e52118aca4812907c8670cc1483621a8f3aa417204c43f520983a215e2903c1d10af948160e68578a40720d43cb52018c8244728f0c64b2239473631c827ca38f176c30051bd848a46d60398264a3573a542628ea4a353170c1e951a581861e7c33051a38f361ed28c8c77f1035461e3748524876b0e541da51778f021eea8b6c1a310bd454e060865f0f3f1e7c43f51518dd221ea8a6c099018544d63208284a24f1c642da871a8e6b00dc39a511983b64732143c1df050d442e1cd91b483e30a440f850bd8b6a45327b4c5bd22812d162da9152915742f47b448a98ad64782453c4312355229622191a89147017488c489b872646f244cc39b238d225651f8b4491270a748c3488b871a4642444c1d72345220e1dc91a48fd7183c3f5487b8ad645b243cc1ab224d06563ba819490e700c489a485d8b7a451a42dc3c522ed213e2d99150855f077415741e583ae07921d5c38d075509ee1c9827a8497076c125424f83b6093a126c1db049910561de8414902b071c88542f987220be2100c1d9040107f60ec81fc83ff07640ff41fb83b207ea13ec39304f910461de841085eb0e4417a42f387220bca19fc38f067d079e0eb81e68493076c12442b383ba0aca1d3c38d074d0e961c683a487470e341d143cf87720f3a247c3bf091d0f961dd83e489170efc2454493877e124a246c3bf0919148e2b585228a4f15ac29344518ade1142290c56b0a411e2e40a878a90272054409479f902a1e7a0d1c85d03451ede42e87b690672174419483b90ba20ea403c85d109d1e7642e879c8f5721743d54009900e00223e8c8070fa11e5640387948fe7201c3f9478190b61e023c9c85b0f25211642d884480bf21ec02f478590f61e12433c87b10f120e643d883890cb226c44c484b9136212a418c89b10611ffe44d87fe8f8b22943e24787914a1e1a424c8a5109120d645288348ffb22943fe47f5914a1fd20a3c873028d218e439888290af21cc42b480590e620123fdc8730ff521564448854904f222441347e991121fa23c7c8890f1d1f9e44a87e68f83224c3e0477b91261dea41fc893107d1d36454874c90c3229c3a6485f91561d323e2c8a30e991b2e44586ca8b17218c2c547c390c2162a3e0c85f0b151efe433858a8f7721942c541a38f86068a3d6c7c103451e2e3e281a28f131efc0d147878f76068a0a3c7ad028d017e3c5805e808b1e1c02247858f120112004c78500111e063c080088ef71dec00441ed83ae16d40f651ff807613841ec433d871e0cf21a0c38f06810d0e1c783428a4b15ac292444f8ade113a229c56f08a5103e1de840e88270ef4209440d877a1032248c3bf09213ece2638fb2a3bf0e5c8ef43b583a60ed2878c3c121e1473e0f091cea3870e5c8e151c9878e47228c0c5e72301469e30791a6a2ff0f148bf51838d2a460a8b4c3c522d144e61dc9138a29716e48a5515f839a457a8b1c38f22c5436e1e290da87af0f041eb512d878244b2338c39b0ce10a161cd828485170e6c14551fd878a)) (q (ReplayFast.packedGroup 6 0xa869bf8d2d1976088405c8035059e07a468d87cf0f9620743f484ad079e34441508d0f27b6349c2148d36826f32ec6b98221199600d426581e90f9e1f343d28863026e131c33a8cbb006a4e4e110939303d119d606a93b6826f4dfc1cb8399072a134466c80dd0cee44dc08386a70d5204dc18f83250cea0d845e646758d324dfc154839707320e5418f8325179a2f5c0a084ef0a7e05cc3d787fd06824ce433a86a89ae7332c2658d73006a4dfc6598cc31b1235fc66c4d89859633b26bfd3f103d135ce65d821f1a2232ec10f8d7f1b120b2c6b94d7f9976087c01a937f228e4fc46bf5405843e35d29f8c677097a03749d1c7c70f9e1f3441f87a510c6123c083850f0d4d450625e867722814de69c18888899717d49f8859f059a132c9bc8cfa854309bc1cf82a0a6f328fc13144cb859232ec01a84cb110e1f440f48d01843e08846b944cb85924fc433982d126fe132c6808d0719f212e49bc4e0986320c9452a4a3f872e0e6c9f244cb806e0b249f885910ce6166407482d126fe28fca0284a91c1212e426593a31bf13826a0284a9006e380c25993a31c11501635394051c1928fe16493f10b221664a028cbb03de0e641ca8dad047e28faa02ccbb03de1df29ffccbb27d707bc11c477d847218022fac4051976088c0f387cd0f92218c3be8dd527d6375465d85cd044617a40f7875f0eaa0e542fa93ff1bb20b3c1658db51b4a19a46ba823b073e2d7aa01cd63280309bc6ba53ffa6fe372436d86771b4a0b1c1648db51a3e12f47b44b458c1a2d129fec51b08254fee0f393f9a2aa1892679ccf327b633f29e1c297053e2962667c689237d32ee65d93c3199e332a9fbc59f04b94ede06e839707324dfc162868b1c05333e9db83f7199d01de03b877aa7eb383c2658e04a7e71df42fa53f1872e0e649f7c0e905894fb614f829717454fae3298d74a7d3097413153e7a7b6098a9f2c06504b94f8e0c48262a7c3015c03e53df885245229eec59704354f6e1cb839b27af1864038825ca78732ec9e185c327ad4f663e381e6a7af4edc66783ff19c54f5614f8297173d4f4e54f93cda79a2f9a9e8c9e513920a544fd53cf8b2e10729e6c317063e30729e1ccbb07a64f0c41553c18b5e4f029e5c5bd03d14f261cc839506654f1e2b780a303454f164c3831913154f0e1cc839b0016003c014803b0072084c10d821d0b32177465693c3196544f622580b922794f0e1cb8399058a12a465b8ce3198216cc06d81e50f9e1f343d28863021205a466e84df19da4f0633c938ea77f1f1c3e7877b0f4a01dc08453bd908a1f3a9ddc7810f9d4ee616282dea76f0e641cd93b58bce013c10d53b38b72451c8aa9128a763170c1eb53af802a023a9d6c0350b7e4eae1e7881f27531f448a353a78f8e1f3c3e591150f2621b4208807d08ea18929d2d2c102e14e8e0c28118a74301649cfc7cf0f2601fa9cec4550c554e6e01d84e107a94e6601d83d4a72f14a48b4460f80ba183c20953958b8a0f4a9c9c7cf0f4a4e4609c8106a71f1b6426486a6a71b0c7c58053858b8a4e12351c7cd10c61a8a9c5cb8f063e29629c4c4df07a54e1e34486baa70b137c87853838d4e4e06287848ea6ff0e5c1cc937d81ea1a54162537b8b8643c20bac7af02e94de636e86a6a6ef0c7c549537590da188a9b9c78f00f94dc661e831f17b14dbe02b807ea6db18348d8478f8f1e1f2a2c2c7c90efa1f2c43685b30ca618942c285f4a25f00c4083912f03d14dae2ed83f0a6d31a0c071848ea6cf451c9b2c6a726c7218c3e653618cf21a9a9afc68923914be631a92f8a57b11fc95e535d871e1bac3e2535b8fea2022921c76d038e0a7c9215359a4be07a2349c1e103be0a12347c6930d1d4d5e375871aa5bf009c8f692dea6ab00c40f2535380f606fc0b953518b8a44b29a7c77503a2120c2bd534da23a0a2412a82070b514d2e2bc93498ea214129a3c63508fa0a5c3305343a6862fea9a2c1d109064af29a1c51714f14a6e051929aa6831d443ad8668a67f056437f8538a67b02940538026a67748541d5533982821bac1a053378da60c4298ac4850af90dfe1bf83b2839f073c0549337262a447299bd31904be466299ac55124694cce3ff8860a6632b1491a8a80875b073c1d6523586c248d2997ce911d8e08b472a532da21a009c15b830ca62b1d4c98a532b85760d52994d10f0a094c9e43387b4a64b163c2fd5323863e047c990c6c305f10eb61bc83aca12f425c84a86dd21d9425e36c86df212d4c7e2f68b8ca63b0e3c37586330f894c6e0988506a6330de413550b7a35e229c85b844321b903be07980ef037149de5a78b8b24ee2b5298bc49509fd4c561bc83b2a627047c0908be0a6230df48c9530f846e1802986c14d06de062a985c1cd0ac615da984c7670dd2151493653078e9e19b2982c7ff10154c0e3fe8342a57f15940e691b88c0b06fc3b2807b257d180e301858d0c0945be0df879d0f6e45ba980c0b1041e0a22958d2b101811ece24a85028f5305041c781bf0f6605b405d87a90f111ece3d987a98f5204ea974c64b25d14bfe0d98310a5fb1de42bc52fb8dd21c6a97cc2970cbd4bde9718170a5eb1d5c36786d5094614e2979c1310a094bc604c809717714bbe8f68288a5db0f1c1e28536a5d718b493252e9816a0a22973c14d031d20f63c5883ca5b7) (ReplayFast.packedGroup 6 0x32a465d81d907160e6c1ca867905661aa485e833906761c241b281731aea09cc48687af043e492415145cf8b7a09e616a8dd8828f347c0188147228e16e46ea41479b6a363c68f80db006212a43e387cf107e1e94084810702d6373417080db095213546e486831a01016e65d940501b600c42bf8dd900b636d40f280db09521f1c3e780d30f4a0ac4084868302d6372426a8dcc80b700c406d8cbb04f207f2020ccb700b601040a3457f8b7a19e40f4840b85620da606987c683fb0da43e381e90b0615fc15887d503f90da63e980d30be909e612f9402828f33ec12f8d63026e363c68f80db06b632ec0ec839b072a0da413c814708162e8c16a8dd9070a0e1c4398dd515be2efc3e381c10e1a034c1b2440b84be358ca008cba84f3097c6b18d1f19760e641cd84c904f10da612f8d631a3e32ec1cc839b0cf209e66ec82d51b4a35d4173813904de29520a3cd1f19760e646d282e704f1010602d8cb7026e051c0208cf084f304e45384041898e04dc67b804119e616fc01a8cbb04f21df40f442798f9e20741e7827788523412020c0db194616fc01a83b9098e010467c824785aa09e46834041997607641cb838b07320e6c1ca82e704422f445c88bd703d20ce41378277048e0e141c387cf0f022bac5f7804103824a0c0bac7871011051e0a38df9028e05d426381fb098a34ea0fdc5bf006a32ec16a91471a2e34dc68887c705ce0884306826f0fb21f4c0fd824c84930704962417584be131c687414784be051c687825f1abe036c2df8035228e1f3c3e687a510c6041c0ba8d6f02720b546b041758cf209220a3ccc1028e05d413c814719d90d9615882b305ce0ce40b992c1111509e62df803519760764439824b8cf2036c3e787cd0f4a218c08382498a2e1a9a0bac5bf006a0ee41ad8cbb03b20e5c1c5839b194a34ec33c91471a6e34443e787cd0fa21834137881d10c61efc5cc8385079e1aa42e985cf06720cec56f843f0e121f140ba4147828e09242df80351bfd051e66981470493368465d83990736361c1378b9105aa07d61738db0828f16fc01a81471a2a07cc3e387cf107e20741e7843f1a62062439485690a3214a4696810381c6040a0f9c5bf006a451a0a3c5bf006a06d43aa81ab0eba0b548a387c70f9e20fc3d2881d079e10fc0a381890e5215a420283f70a3214a42be850303e6367c6c985db1b7907ce06d81070206059609c8da8828f32ec1cc839b1b3a36ac1738b9104de360a081c6830921016e02d8cc680bf4f1c42f405b996e04dc02f8cfb19ee33c401a85bf228e1f1c3e787cd0f961e9440e886d05b6341406987d91946016c6798429098e0f3a04dc4290c1618a202fccb7026e017c04d40df85ce0ca204dcd1f0062363c65482db05c2051c6ea85b9228e1f1c3e787cd0f961f6406987a510da016c6b18675147d016e402831301b632ec1c583370c1a040c15982af0496093c38587070cfa0bb4137827904ee016c42f809b034606f406f41479a3e1c0c35a8dd5006232a42dc91470f8e1f343e587d901a6201443681031ac628fc30385971aea188c329864f0bf63742081c0db19760e2c19b860d0496093c159836706d20abc311827904ee016c33e86810eda0594176916c80bf0b8402f8d15020609141314103806a16fc8a387cf103a357c26393db079e365c2148da080bf00d42df91470f9621b43e380d30fb2017c26381031a1e4f6c51f8d271a6e181c2c7859f085218a438186ba82070cdc081824b0492162400282b28207450c65d40df866e20141b281c50ece0eac408880903461f1406f805b0dd2051a04dc397072a040c1b18a7880bf16fc01a8e032702451c06d83b9197607641c5839907360e543e387cf0f4a20740848107079e05940b0937f06ba2f5c5d182ed055a07d40f987c10ef6181c205809b147e017c65387aca6ff0e5c9bf538181b616fc01a8397066e451c3e787a5020e4dfe28b8c069c0732ec1cb839b1c06343c19b8b99228709bc6884e038b7e00d49ed8d271a6e37fe8a384290f9e20741e74df9898e3452448c813112109ce65d838b04e609d48b64de58ed60eaa6dec45507d535fe21f88829ad734242688d588ceb163c2cf86ba8beb07f42c382b0826f04dc65b44cba702041a09bd37f197604dc2df85bd1b92376416582d11b4a347c11080310cea4d543e787a5054312c49c841378bea132c6658137054232b23bec21f19e90a86150877d19c53406286848e99b300d468081e88efb00d49bf8cbb0efa12a425d84cd09a2380c6fc85c10d160b2c35d8da90e061ca411081e91bfe1f2c4368cd90c52181c3068a3f1ad533666ff842927ce37923beccd91afe1a643be8d89870a0b8a3beccbb03de0e5c1cc877c9aff340401a8cbb03de0e5c1cc867503d21f3c3d2810902ba1df66b982c50b3216443be4d73801e00740474d019a0232ea68dc3cf2286189266ccd8926fe346c33b8cd89a370e641ca8333006a4dfc10e81e91afe1f344318dff1ed20b1c6de42a1806a4dfc69682a11a2e0b2c69d84b90cee0b1c68d93c9043a07a43e688631ed234da150c313197607bc1cc8395047222520fdc00303f504de665803509964dfc65d80b91ae6088409b8d2d19e20a8469d84b90cee07a43e787cd0f96344440e88630fd20f3c35493b704be343c69b826f0c420a929dbc31305c5))) (q (q (ReplayFast.packedGroup 6 0x16d43d687c710e6394c72b82c7013e3952022c05703b61f648d88045049903863038677095200ec014800b077e186433d82a901c238b47338e4f01ba16d40ed80570f5a17fc72b91b1049a0b1c72a809f008a1f0204fc03b1c5a12a401487a1272101161df883f0ef612442478125013e07dc1f191630ffe0112070c67b055200a401d84a90c32181c33b83bf03ae16f433f914701ba03843e387cd196a32c47248e310fb21f044318f69231a46c435486a70c6e1bac3b186bf10c21ffc1a0467b807619ec33f80e301ba38d233fc4a90b7a002c01486770c32451c3e688630d4e1aa43b181d70c0e0efc3e387c1107e165c248848f0ad613cc37483f10cfe1b1427a8e808d8b1b140eb8057231a1dec1c98637024a027c0fb83e30f0a1d3233fce8b1df2015c1f1877a8cf7002c014803b095218642cb86070cee0efc7168e671c9e394c06e85b503b6015c2ff824d04da147424788470efe1fcc004858b056207dc172821b1c99147627984f50a3917fe2cb8607077e1f7c3ee88450f021f0c24784f307c614761f88e5a82c739a479181630f8e452a0b1c83f0fb200a401d8e4b01ba39a45c884a91e4616e451f8edd0a3a3c140eb8ceb19de00341df8bef0bea058c0af8169026a04e4765867b083e1864746805726da46343bd809f03461e2c40188510bfe4adc248467b8952146408182c71d6d147628e8f228c4b162424845ff8cfe1a0c1a0451d8076392c06e8e69172212a41c580290b7228fc28e914b08621f1c3e58c0b222a21b436d8f0e8b9339e40218efa8a3b10c430585b900b2075c6758cef077e1e343ca8793222a21c43e78411082618943148a5503d2146c28e864f0eca18cc8d68f21043a17fc44b85c90f8a19ec3dd4c0b80b2182c9d347a38bb60fba3c8c7a30f212f465e8810897df44c48a54bd1892220fc3d04bbf87da396a5ccc3f11c791fc642287f097230e2c1e94aeb82ce44da56fc6f30a692556444895510e529562d99146947f059c898914692ab1f1c3e6883f10c64e0a3eac619083d0f863e8914a871700e401d85c507a2170c1c584b107c11df61c4826a8db7182c21884110b9644f4312467584ca09ac1b6825c8b970164218807c87c312bc725438b805200341c583e10b95104602c860b0821172e2c785ab1c9238b47258e110cee452c3e387cf0f9a20fc3c988630d521a9c7b487030e1a1b6c71c8e451c6e0b1c71a81030a32107c2b48e3f02ba0164218807e87c3163c2d5858d0052003400580dd0cea19dc3ea8e671c260f8441f88810ef90f861df848f092213cc28c83f1083e396c72e85cb00b2182c218895507c245da3eac67701ba0efc0eb87d51c520ddc247849109e614641f8841f1c3e38842e5860b0a36162c71288630f461aa489b870322b50dde0eb83768fab075c1bb87d4921b1f4443947d58faa19dc06e848f09e60fc427a8ef88fab19dc8a587cd10c64e3a3d6d14102ce22143d291368efb19dc9c7470b85f6086233ac6751c551c1e24083ee8ceb3c8c06e858f0b561634014800d001639a48a587c70f9e1f2c41f87a510da04240ae81691e3a19d475b81030a32107c2b48f050e06182c21886288ceb0374734914b0f9e1e9408481691e3a059c76e815d0f8e20fc0eb83bf058e3b2c1178675070e15a428c848d09e60f841f88efa882310c42084675a77e2d9c13585cf858e090a1c5c5ab0b1a002c1c58fb91f763de479485cf09e60fc427a8fa48b9f19dc8a587c70f9a20fc431848f0d4e3da407186dd1f2e3e441638f928717173c1f884f301ba0e2a2fac8432295174e3d381068b9f3bdc06e84f507173c84732867703ae123c1bbd3bd10e50d963ab875106771ad439643398daa4c6a177c58f0b1a11541f782ed802a107213cc377257d09ce0168e1c8497038c1598369228d091e8c883ce83f7087c0f44165a22e1f220a3c5292391016e1738cf8808332dc09b804100b6051c1708cc7006a16fc8a387cf0f4a059465984a901b60424083816b19ba06d43ae84d50a060e5c1ca85170a1a302a0b2c5bf006a06d43ae83951a2a36348a387cf0f4a1adc0b281fb02d60d841ae8d9d18821354281850b186907ee68a84a90eaa06ac0fd41659b1a34542548755035605940fdc10901ba092c6cd4165895206d41cb875d072a05ac6ce84d52686366c281836301ba30342868106828f016c0208cb7026e051c16f85bf006a091c12f81651a2a07ec6874165806a09cc3e787a50f8e1f640b28d8b04be357c2548cbb1b4235c4306826f049a00149c842738b7e33620b2c0db006a12a465d87c70f9e034c3d2810719860b9c15886830eaa06ac0b2824b89aa15e2123c4a9197633dc6788cf901b64e4a0a3ccb700b601042548137028e33dc1238cf0828f32dc02d8041026e097c2df8035077212a465d81d9036a1d7416a81471a2a343c69b8d3b0c1a19e48a387c70f9e1f0440e85c90baa0f3c6918435085234ac693806708aa106c3d983ea828f0b54254814719da16fc01a824b228d051e2df8035095232ec0ec8da11b4621cc9f887cf1b3620741e7843f086a10a46ce8d991b2e14a48bf845507ee364a02dc041095232dc09b8cbb1b1e33ec68f805b05ce0bb41778da5028e173c6ea8279006204dc6c780db19f6097c6b191470f9e1e940848107037a1f2c3f487cd10c61f1c069860d06b6) (ReplayFast.packedGroup 6 0xffc78f518b82620c3a8c1c331076945b601a81e8a2b74dd43e551538fb24f628a1c1a70af945063f387c903d144f60e0913b86c6222a89bc1d1019544c6425880aa24303bc252478f805a4f843c781e8a22f050c97292faa2233be41fb8eeaa1e344ec209433b8eb21d4c19d50df8a7e329a85ed2750dd64cca68fc7f71a3d429626893aca1330fbc0588282a0033e94027864b19f53fd61a282de9fe70c9c5474fe980960862112c2251c993cde2858511155537666ec8fed086e3cda7ddce5f08023962717ce2f1fea3fb421390009f4b013c10b4f979c9a089c732430180960c02782c76b038a3c12740c7590ea63a027c9cefb1e420fe47764f918d86047c8b641ffa22207fa180c30104313de672c83f71cb53cc621884509e53116c02783ee9e0b4c8c9ad83a69d0315843954e4f81de129a717ce2f1fd210b47f24e2f885210fc7f94e03829a0d526ffc0a9050537e6140864c9bb310d421e8f309bab06940d780ca9ba3433c86f842b1edd37360e4818a9b93115c86d4dbd8cf2036c159407f8212001403f4db581b6302a385c5910b1a0bec385801705891cd60ef8734996711f46594785897a1e126d8c5b927f5092e341824a97df00b45f74dab8d264b7a6d4d1b3269936963ac93069b3b0a5c8a946a18b6a1a824aac03312a928fe0168a3e87bf10a41ef4585845a1612302c47b0c09366e3b6923e9b33071c9234d97805a07a26c9c03103d11eb601787ac813716dc04d4d8f87264f1a6c6c0a32539362e1b9927a9b07051492c4d75838e4a02678c12d19e109ce01a82729ae30d8499c4d6383824a0a6b0c1cd259522963b891ea8fd70ee445241db83b61faa0cac395032921ce0eb887283e30c7436181f09abf13749af4d3b88de02640e3888b242a02f2651c5bf099a328a606c4bd181908c6997822b04623992698c0571a5b18341264d2b8a52107a691c6d525e50dfe2eb85d90ec1037e11080de8397072c1bf4d1f8d860bda28ec2510a39346e03280612239345e00e800f019206040474d15829e14e2687c1cd0aed341e2cd85930bf5341602683ec9a0306b40d3818c99f7177c1f74cf98ebe1d6c097850519e701240dc4cf184120c3a1feccf319e23b8c1fe8ee899e733c476f462581b618922e6c5cd03fd33c66788f0b07f23bc2678c40307ea3bda675ccbb043e32f2471c0ab0371238647088e30b5133760e081c7038a260266cccd9087e10a48524cd9a13610b484c4cb381322044658c79d018532a632185a8994f074c97e4ca580de14c420f4ca3806a4eaa331c13d035e198a61ac1c1250930360188784981719e41584bbf8d12129a312c031226207a21a0c51b0c4a0d025ccc5c509be0f62575c0db0cf244849e04a5583ae21cc8c587ea92b7171487842a181ba0a82353c4bd0d4d255625d87ac921b00c4083488783b609bc3f54885895e320a350c70d0d4121c633b84b90d51213e016884e90bb038c1594845879e4b4c03f483d907a11423eec51b02051f0e3d081088f0b19dc3c291368f5b10ac1e745d38ba6207a3d3d2690e2d1e56549829514d11e3601a9359079d1e168f886a88d8b0c3418782b9041616a235fc0a3252517d62fa84ee8d0344b4065467f8c6e0eaa33dc76d074918de907880e8bff03ac25345f5878e460a2c5c55108f601ec0df876506c60a7c93092c48a3b1bfc0ac835689970d8c1b08a7887c71d9c374926c87bf182c2db8d1a83ef4a3c95141638d021bac1594125809e4892022c3712385001e02281631722001c01d8e2d01ba19dc254800d0016399c09288450f061244247851909e6107c72e841109ea112c5df41259cce16d401d8e2d01ba19dc2548029110a1a9c04f8e6503ee123c09284f50bb6396a0fbc8470f4e145c083409f8b5e4e3a022c029008a058c2de8b910952027c0eb8677274621ca070c7a5108a132a04fc04502c616f433b8b91095200ec014800b228e1f1c3e6883f10c6123c35384f309ea1b6471e936b1c8d01160b18b91007603742de8677095200a48a387cd10c61aa4022870f1c91011625486770b7a00a401d80dd228e1f3443186a7008a1b7471b4045807603740718e35058e38e2003c1630cee2e44254838b007600a400583bf0c0e165c0708045000e03747168e3f0b7a21743e387cd222a1f0443186a70db21b747238e370c0208dc71785d51c7a0fbc22584111c9101165c8816301c219dc254803b0052002c0228e2d1c7e075c2de8059250e165c30383bf107e1f043bd848f09e60f8c5cc40459722058c07085970cee12a41c58029077e01140ee809f1cba016409288470efe20fc3d387f30012220408382b102724f0472a8e6503ee16d473341f78b2e181c2c581f9261e393204fc1630b7a2e4402281dd0cee12a44aa4045808a027c0fb890d03ee16f433b84a9108e221c9bc41f78b2e19dc25480291ca6049442387a715d607da1a0c059085e4ff2092c4a900161474247409f83ae399a022c0e10b3e165c014800f0016121c2da87ad008a027c0eb8e5d1c9e394c72b8431068a0b14899851d12b5027e2da86070cee0efc04f81250f8107de72b82c7020e04e472a4125805203842cb86770952002c1df883f091e13cc1f881250ef60f8c72d850d0be9049602c83df1ddd011601485b50f5a181c33b84a9077e076c09280450f8104960ed809f8052)) (q (ReplayFast.packedGroup 6 0x8e29d3d3af274d522631f863b0bf206ec2eb80731e521d643ad89f1133223144ea8a0511860e340e291db11a215bc05194331352288c1b19469290e1ef43d881730aa227f2a43c11b023e4ce44ee546982860504a345485870e0ceaa41c38505b90f9602183e493b7175c2fc863b0c7e4fea0e5c9d90396276a9e2d483278a0c9418f89d8a90727c44cc831713b951f614b8b8e94ff1ba43758a7e92a325441498928a24b06942bd494f929e0a4c4934b938ebe1d643a9875b070e098c39681e10d5e32a4309912493870a4c5c941cb852a270a0ddc7530376072c332922c91a30e144688262a8f32ec41498c1a83971d4c0dd81cb28ed380e4eb8295144123460f093e51c0616a20ddc5d70eb651e42fc86650c7e46140dd947d238a520414988d311a2476c288850b15124d6454554818c7e1d6c46588c923b614442858a5f26b22982a3ec1bb28f219942fc85d70a2e51f2a3fc26f14a951f68c2863f0eb61434a3e8293129e2544619851323b64d64615547d8c7e1d6c49389291786476c2899359177906eea3c863f0bf2175c794875b03762664a3dc8b1115e476c288850b13224d644c941bb8a2e1d4ca3c86650aea14fc2be81bb230a18fc2fc80731e521d644f888c3135227544628a0523b60c4c196943313ba288c08f8363111620443db8d8f186a050ca34c9e328d2286aa3cc33128ef3ca4a3ad0f30a2e4f0a618cb9f0c422eaa5e0cbc128ea273a5e0cbc1052e0a4c6184bc1974a0a7c5e0547593d60a54509537193324716548829314cd43ce9b890f3187a0a4c5e350f3a1e647129b8d371143d4f0ea3a93c313160a544c25475951e265c1498a64a6e343cc4f843b384c60ecc03281a526e151ce032808e803f004400f808ea75f002c9d7485d8cf22172356c7590ea61ab2a38c36d287a099400a9448a8df022ca2f52df8eb21d6c96f546d8bf219aa514ca2d063228a2535ca79063229aaa35d40106322332a34c36d2591519e1c3826aa8cb0d6c135546392a20c5c49854618d5e0ae416e523f8ebe03b6076923ea8bf0e1413540cf83a202ac24080cea8bb1db41d3545b8b3a168c32654598ed60e9a9d1c3c327452bc61af8af0a8af03ac08c42f3823e0bcaa2ac5df07e5514e14a8bb2a8a310ac7d04657a8a2195c3298f0ca8a33c2c32a8f1ea7470f149d1944f81561182451c337114551360538050a6e31d6412f8355289129ce5398319151d2fc65f89370a897012ca0b4f298ea63ca490354278eb2098c99594489e534d143af87530eb6512c04580890106031c064848124125094a13943d047a165c2d18613002e012c794932904c606e41b6815b0aae1422678ccf12659512e9a284812856509a79bced9080a3b32284c5090a1a145c2898c828a133cdc558850915715126309825ca8771d643a983872876098c19d872d03c24dfc357943d003632a2a23c5c126fd51162e1937ea887072404580caa883177c1f554238b1a508aa1fc019002a002c104910d00a150f611e8243065a505aa1dc387284e184c131543998560a545de5437987e2bfc1b08bf8a86b2a7414a8a5aa8670e1c35791d4a6534b6c9945431928611ac4a042c183c616a4160924aa77f069c9df542f8cca18ec132826b047a090c196836d282e005412e542d83c20992a13c64d284a509aa15c61304c950a62eb94278bc208f2a12c75f0eb21d4c1bf937f2847163c32653a38b364e8aa0bc75f0eb21d4ca0b54218c221072a0fc5ed1e31507603180610371506e005800d016d506602483eea82f179410d5415950e11ac54251638552458a968c1a525a1504e15a8045282306b4186540f8c22436aa06c01d02314ede0d393b6a817441c9ab540986620eba60cc5491831501e1be9198a80b15bc9ae540386de380e15e8e02a803234c18f892c916f22dc18f88b0a7fb078c18853fb8eb633c489f813119f621e428353f180320fba9f3c1df04714f8624d8696a7b316642cf864ca78f0dec8cc53818ade360c376938082eb047c0a08174a5930af49644d1f861a0c2c09682168f13347c3c453bf836603429dbc1b3019d125e24b8502a75700848ed53a7843608e29d1c5a10c991ab6356872aa72705341b79391856a0d52740c6b71d014e3e0ef81e306154e0e9ae86eb06c2225c38c5381909621822fec5d70bf94dfe2eb85fa9953191c6545379857a0d529bac7590eb6125c3588696a6bf4b0c1d3535b806e04629acc497269b140c27f812f07dd4b6e1e383c309fd21e60f183c70d2a16a2197c32f25b6080c43c534386620df41d7533985720c32999c1e103be37fa98dc35f0dd64c3e34f8718a60f02dc0dc526d8a0a49b427f52fd9b064bce9578d8ca5bf14f40d685068f731ba40a187190f7205c2969c6c100bd4b2e0f7823a867f1bac19f52c5845a087c73b44498a960f2c22446b38d663a0295fc01d256f005c05b52a3856a44fa94eca3d0a2e2cf2949c13106214a3e1bd9296a50f080c11d5285856a0b82941c1a50a714a0628b851319112fc6192831717e149ee19682e2a4db04ac2525269865a08ea930cf0b045a397a92cc5590a75492601a83cea48f1ae42e3523f81e206e2912c3ff216141ee83d8f531e9610a47a6520f8fce1f240f351f19e3e3c042188e26a3d70fdc77843e58baa0f928d8c4c5235b10a4441518d82b205442524ef99df2) (q (ReplayFast.packedGroup 6 0x8bc1108e768447088c76353a3a2ea108421a8f02a6eb16dc2d89002a19716cc2dc85bf21954ce62f08216a4db3fec2148ff08447088c73650fda1fa38ec72184b91c9543f687e84d109763c5a87eceed097a3b92740c6790d5133e681184c91efd304601b84d728ad249675089251ca12e4e750822f1ca124961118e6a9207218c33b86a89197304446585d7290a1802471ce9b08023a52465c8cb090619aa465c75b11c6032446587590ea60e1c39686b70e621564357926d0a11238e8c488e31206516c9d18083290a0e1c9df92d10ebe1d643a98b93284e1794a26924a9207192c32393a321f9238e3af85df03a2238a465c7590ea60f0c2ef845b19f63a0400c838711961cc49ec8cf891ff0a4452c48fb91f623fc4a68291121d23fe14d828d124923ee48188fb052a23fa471d3bf25a203444719418a5e31ad4978433b8eb21d4c396833b25e31abc8ed50bd86ba42f2321c64322d2513a969c47116c933e61f58cfb1c064b4c2968cf8a1d317cc2f88c64a19f182c80350c5a1d2433c25790c4a1d312b426290e8a5a733ec7018017094903d634a80f4a59300c471d521f8b6e4302608d3450eb21d4c1c3872d0d6e50ec9998c111195471675084051d2946be2118435203143f6a428b928c6f1db431b9218a17b05041244a299ea61094843495192a20c9451450b78bda1982701c75b0bbe4d34a2048a79c06229a7b0c76d07553ca618c832514dd380ea358325280130463ad92db0a11197e3b6865e97b703a408c416f837a05ba5e9c76d0cb52ee69059216965f1d041a146c5865a4e3c3624af7859a00f2577c25301060992536c251029a0dcc1ab41bb8a8a06ea4f1c25106ea098a4eec469240d254657783171471253e0e281c114712346128836d04c5232e1c387590ea6230e39694850d5e46ca457ca81062e2f4a453d46311d51ea63d4835f06c62bda3d4cb2f06ba304239fd3b905c51ce6562831717e51b2e1498c2a8d93184422b84188ba3523c14f88ca89ef46bc85b88a7088a110485c42f18ab648120ddc76706be360c90f9356823b04740dd945e823b06eca3385d1023a1d4ca0482f1145a0a4c51342f18376512c08e82f1292617443a99409285e4714364875b065a4e3c0dd944b05e2099427b93ab28911b26a1487630c7e18b4132866b048a52045438a5914da29e42b783930d8642f22e8c75328123ca408e89811336262c1b18cdd1332512c0dd85d10c7e263c2b78763130a0e4c45788b10c7a18ec316875b05e20cb446885a926724fec4c4811b1326050437592d28ba33ca44c5944b0c7e263c2b789990ec626141c988af116206ec3168987278a1b0ca2c88090f8a4d743748989132a18f431d875905e20db4964411d8ea6502408e85d10a2e52222e8c11d1e52145c4d4411d8a2e047227bc1bb289650bc31d826504ba005411c93a7282d114e2048f6085e350bca36417583c2098208ecf2928fa04740ba831328963ca431f92f1129e25440dd87530eb609ac1b6942f28da476c1788bfb21fa05045d483931e5218fc5dc856f037a06ec5ed811f0f7a09943ff92b285e30c4c3a9875b05260c5c87e8b9482eb512c794863f17720474178817528f90bc6237948c82eb512c31f92f1129e3ca45dc856f12a206f40dd946504d60db4a17946d23b60bc40ba87390e7e1d9c5d48bfb17b6050408f81a30ff2200c70182f885e30cb41788f4e82eb06f4316817507260a4c5fd8bdb02821bac08f81a30f52200c42f81011ae21b2461582a926ea30ca0bac1bd17522e745ca838d02ea0e9a178c07b29190476794944b12a206ec461811d06264f1413594710bf219949d391da823b3ca4a25863f17722754051947d13e20d8c3b3838d118615bc4a881bd074e204408e846928da476c0de87590eb651a40d1811f290e0cb44ee411d9e5251f44f88363037a1d9c1d388111076512c31f8bb913aa028c1c6856f0c5a114c40487fd10223ca40de81bb0c5a09ac1b689e302824d746b881a30cfa174427b82f1023a1b2c3f982b0977328145dc8293184951f6a3e8a228403010c10052c9a59216a2a4ad3d704c9524e1b6826aa8ef04540c9473b8a9e1ceaa05c62126ad380e13792749833502c93a49c3834e15e2397c5610e5d072e4e181ca837706ec60c8e02a85329a41498a929833073460c51f98ab648aa60cc08523f11ace60c8c1e8d5b158435986ad23b547e6121832d070a098ca24814d047a50a48fc53eda7da51dc6145491838a06f44d0548f91960a4c5e4547785262eeaa25d4770ea65022847d44b13d1422e84586d9211d512e5058295139950f61b683569c0706ec79493af28792f6670189f293872f6414f89c292a3254446251f98ebe512c8fc821aa91b3074a45c29317655226580829315c551f65e58293188151ee3ac9433290a476a8d1d1a3017951ce14a899e81eb03d4252472b8ab21caa5ecd47d17b106ee3a981bb28130de4a045411a8e6098a9dcc36d2771276e14b8ada91a31d643ad836d056a50441aa48cb987e0a5c5d541bb83761d6ca3b85f90cca51ec468938f13b64e9c8ed89511196145c46948cb8526232c287891e91a351dc31d85f90376175c79488d0a903175c1499480a8f751dc31f85f90bae3ca43ad948928f651dc28b9488a74f1d4c3ad90fda2864ce2468c75921fa23449d350fda1fa) (ReplayFast.packedGroup 6 0x547224fc49f193a15ac23486fb0ea61dd450c81d10aee134c4afd4f50ade15ac23488bf0bf6176c2328c4708ee31da45fc40714391bee64e8469078e53d42b5856d240e15f450c81ab1ba618fca6c846308ca22fc23c8c5712be1bea45fd4d9078e15ac2b688bf14221bee27c83e722ca1d8224fcc9d19de15ac2348c9b0df648b424f90ff8ad215d224fc56b08d233bc64e8c9b14321bec2be81ab29ea374c24f8a0908f2313a6e9c56f0ad6311c23c8a02893f0f1c2b5863f29b2119424f91c909f20f9c4af95129433374c50c847713f1374e23c847d18bd326e90381d10ea61d543b8857701de54742b484a1094a466c232859f09f643fc0dc4a1d8802374a37dc7750ee2287437d847d1935327623481a90afa1dd4a8d4c9b99361a7c64e551d8ade15ac92c8c6c943b282450d869f1439546ea8d856f0ad611dc23e8c47015627e2a8dc56f0ad631dc62f80ab08f228628e4c4a9079647241e984c91a4154662628dd2aa0312a4a805517a9ea0f4a926c159249931ae2b7856d18d544963b89124aa2b281c23d8c80aa07316c62e869f189949662b7856b2a0544962ac912524b1544e8bc876099ff108c6eb44b9886612e421b842109a237ac67f8d291822379a37dca0908fa321a37bc6f70df616a2a29d45318c954460558464aa1f00ec1ec4c6b98d631cc34f8c74aa1b285c34f8a14aa1711e450355098fa2500a011c01100460462a06c00d2819541e2ec86cd0b515416625869f1891540e63c869f18f554066fe83d30972374aa7fc03900ce023a8ffc4c9095e47fc6974829881e05a441488570aa953f61eb84eaa9f7132465a54f9899234ca9ded3bd091553de13693b4a9eb46442e1840719c953ce3b8857490a710344298552a9e3005c08c54ef89c2498a207c56f0ad6103a0a3c4d7028d154e2b58552891715ac2b68677091546462008ccc910715ac2b684b90cee464444145538e1a154a8c8d191091510362b7856b0c161032207c059081d53b625483d4a9d705a42aa448d8ad615b406e848ca9d3103c429d11510a5539e3ba85748f131a0c15847738ee60eba0fdc5bf03f5036606c80d701b61e223eac0710fa9538e02794e2a9cb43dc10d54e38bce0fbaa70ce651cb20fe472d54df8da21412a6ec5970b1e18029a9c3f71d2d4b7637681451b064b741a152e3828249d49719352a6cf16f49b354db9d520fdc75352f782824bdc93a4fa19f6a3e842138faaa9ab18aca6a841ca9b31a443468760a9af1b343b086910a0d5356056911ca8331e8c2ed9419009e19c28a0d1410545534e02394d18bba0862a67c6870d0a1d82a66c23723b9532e1e985c323e9532614c81c708e6030aa63c10d022647b28e6c0a3239953163ba848322b9530e23e876d102a1e7c9a3533b838e4ceaa60c35b233152fe0e380990eda18cc23a91a4a97b15842ba54bb83661192a5cc1c705324cee99d80c298030a7c7b0466f88fe18fc3ba866e96972d2c14d8c00a96f06340398040a96b01341f84b3ba95a2cec4de829316bd4fb681984bf2045423e9f6908ea9670faca2094b18bc61d82a57d4a50c0552b6a56829f052a26aaa56cb33052e26c2a55c1250512192ca2054a996c226fc14f8b88977f13c45df84e8809301241f64cb3838e0ea23f1c1c70eda32cc1d4427d8c6a09f43f190b78ed242daa53d33b0181529611c94a38bba17eaa50c5990bf54fc62ce93f0a93f071c05e9215074d52762cc9418a9370b8c16d868b0589526623a9242a92f2dfc2f68b7ca927185420c45678ace1ccaa48ce9f085a3a62a47c7590e9e19a2a46c7590e9e04143345489a7ca098a35fc3870e65042e35f929b10761f92082c5f70bf245e2000c10b000204129ddd3bb03c9521e20486330eca18842a286e90cb221f4403883b0a4e52160cd8450a9032b1c56a8295159951f606e80db208d2b2e1af8acaa8e30de48cc546d959a2d8c1b08b48965b0d7c596546b967a0a545b04c0d8b7a3032302c2970c0937e63098df8a6eb16fc9ba4c11830a3042a34c1c32921125e3668496a4b31bcc92c54338dde50ca9a1c7732685494631c9250a80716e46cb518b8df2500a7d2c6d5231537262f38fa48c2318446e4483d8ade20f2070c0dd01c14ab623e92aca0031d643a985d70e5a1ad430045e18bc2400222dc45b19f5518e190832315614e9e21e84231e99497e14d829516693d9692f914a9eaf3d5c7b28435087a108c7aa4f4fa74e3d3ca318c1c9e9f0c8c1938a849e9751a47a78435087a3d2a7a7cf4f088641f2a34d08d210610dc7a9546583a215ea81bc6dd0dbe40daa31c321153d50e6296815a99f333e426284c71f0908ce11987d710193d967b28425086e42e27b2cf5b08423d92644d43919112f4e0e28bd2a8b70a345d8544b835a14e240cc85510314ad601980351eed2eee146829b17752ede1468bb686fb0df495a543b8152032a7cbc5e104292f4e5e98f60924b3e5c492542f949e290c14a8a3c8cbf197c7b048cb870e232c1355429856a477a6fcc5e11bf1509e1658310a803177c22d864c97a7482c5e953fb8cbe485a9dcc5f30be23222962c5f30be22b0232fd20b0cbd3e5e9628f96a7572cdc5ac829516f94e9e5228b6f064a2d525edc2e317b60b7273bc2e305f60b82726ce9914aa38ca114c5bd2071088e1118e651c9a08a472a42238446))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc88e81b90c923fa267fc0b5193b5364890422184423a4249ec941127a009a46dc8db11ae009a21dc43b08723d6a643c38509351e26071878886d3038c1b48788990b16cc0f34c8399062d545cf82911835320e92f945b16d932062ce85950bf5255e21a89568b6316dc2d885bb21d931ee21b84431ff531e61918ff298ef2b041908c3c98c316341f84c278b2e4c92610cd231b923e9258cc39b0eea19043b04b15856e0c2250cc5c3238d28268ed8668940f16e49fc940294070d845fa4957879222ac21b84331ed918a630686288f231e4408348bf82ba12a408444bd81ba12f4248c677092122ee01a80331ee5221601c808e82a7054c07b41ff83fe0932421c7770cd11e9e6e480b529c51d260a781cd0ab6063a32ac39b0c921d8224dc1c9011606420cec3310761033e06784692322067432a849f0b8a15dc0d2849b0df71a2426c86ba8cab4644067819d0aae4e520ced191019e0674328c4df272906762b7819d0ad611a48c28c21019e1a643a281990e7a15dc687857503a22a9458a87750ee2280c63c8c7718f60a7c1928363075619443d3449f8ee215642ba449b8a721d3c2ba415782ae3272231d2e50e31067624f819d0ef21dc43ba849b019e15b43a484630caa316460b8c5d0df6155c42146fb819e1a643a281990e7a15b42348d0f15322c2419283630ca21e9ca2c4655893e06743a780cf08d222142ab8577034a14e426c86fa88c71d2424f819d0ee21dd43a980cf0ada11a464a8c9918b611ec3108a1503a2466c2bb85290aae118c641449f833a1d440678469110a127c32a9190910b06743b8849b019e210ea7a86ba8e9306743b8877509361d44067846929ea1aec32a8a19117e0f9c2fd465589b2137c58c85028ca3033c34c874903321cf43288655184d12e60e885768937033c358849a88c7118c7008fbf096234e224dc19d019e16442cc93951109105e9aa803101b6210a0ced24f033a105c2ab849e882f067424d856d08d2105c9038a06882f15b424d819d189a02e4a85419d88d215f40d484b903560674927849b019e11e423e88bb14124e544ac895718a222fc31f85c1082d2826927819d117611e424d856b189d22ee05c856b0aae374c28b8c60833b493c2b58469033a155c9038a1b0a2e26520cec49b019e15ac234857d240e069c0d481ab1412067445d4c2f8ad615b46178325156931d619583b098db15b45844c6b82b21bfc1aa4c278756224644886e0955721ac8a249ff8b2a169c35d46fb8df6373c21a8e06934b153c970873a8df710cc21c8dd68c8f170435d44b98c8e0f9c232449ba9ea12a41e9919088c7375c25684bf1c0214a4703419d8b8a170445f40cf88d233bca7a8407019e309c2ba857d0aae06a425c819d15560f4c23186fb2a31067625c8469184e15f40d581a9034e033c2ba8557240e0674a7a88bb08f225644ab849a917722f445d849b934a105c3ad8ca90936140a20bc6f70ec2118c36684170b5112e60678469184e15d42ab92070ade12e44ff8479188512e667780cf08d2309c6358469184e033c2ba855729ea0f4c25c4c6b8aea15642b79504897333bca7a80cf08d2309c2ba84b90a5247fc6434c27a32211a4067819d0ea2545c2ab87b31633069c2bb48858eea22124d2c5990b3a0f9c63648858bf622fa0cec0cf19de15bc2b68469134a06743a987750ee231cc64c8c9518b611ec3108a1503a2466c2bb85290aae2214700419d88d215bc2b69207033a280423c8c44833b033c23485750aae481c2b6819d2a1631320cec4690afa06a406785750aae48b4903918529ea33bc2b68b1907a6321c88f84630c7e2f040ce84b9897233fc6e2419d833a06642b68c1716122a641b18d6325821cea58cc469019e15d42ac92070ada285c23c8c5c934b033ca7a8cef0ade15b42348c6b134a1a7c58c85750afa15640d48c751556118a58cccef134a1a7c63580cf29ea15bc2b687750ee231d462e91c923362aae87f8c86934b033c2b684691556155c50e85751a1e15dc3ba81d1134a27dc23e8c58934b11e42b68a171426269431085511c0d2aae06784690ada3134555877508ee3202555c56d230a309c0ce81990e7a15d4903922d0a7e15645038b19190a01ec5558363064a4d7a635c0cf19de15b423487530aea481c2ac85572a0631ac31f951523931a7ca86847b192d43fe25483d900761304a7c8529099212bc6974c9d82a6009a64dc4c129f1321e26284c1095e373c2948dca98db32a422f8465082e06cca6f85a894330fec2008dc28df718fc9bf40cf819e127e2b6856b093e1dd4647847718ad127e2b5856d08d2481c63640cf9936127c20394f519de11a406784a90df649641f395010bf64af43ba81cd21fd033e64d8469230a127c3a2856f0ad6066439e8c9d0a06069c2bb857d0a7e1dd46438563019e308458a8aa518f231ec63b8c47064a0d8c310895fa4d60e9a067cc9d08d2127c28181a70afa1dd43a981b329ea15ac50c895f225a033a643c56b190e11dc6274c9d88d21d44903875b0ad632728b2d2c1074d374e54d84791329318663084791435326e234849f0ad61dc4903857d034e326c281875b193b19b450c4c9b8ad615b4636ca1108f2315a50ec77129791bee2b7856b0df6069c0d485050eb611946368c790a2a2a9237dc57d0ea21d4c3b885052976) (ReplayFast.packedGroup 6 0xa225c8cb9107a93e2e23694869ee711fc8954eaf88f64be232dc71510ee196a71ac6d52525357e12a910a8a5f1854297841e98171154a71406b80d6116420d4a758c560992474c5990b2217ea24cc4f520851246297949287e312bc824438b8c32099203bc4431d4e1114218807707e20e2c71a83d709c2170c83643f187fe01dc21e8431088a0fc424880d520c24e6c7c644919f124e6c82743f1a0b24e6c7c540d585de1154415800b001a4f3c1f74077887a10c403b800d14ea035441585c320a2418c177905a81ab1114218843d11d201dc0068a7501aa12a4015882b0b8a124424c82ef20ca0fc47ec4499895212641f88fd4892300ac2488fd6958319dc9b340d590560354269904d20be0bbc82b40d581aa418253ace53158223a453a84d300ee0034254802b07fe302c33b88890a2e4d9a605d11320d12b064748a7509be3ada55cc5c5105529d62228eb08933413c26f9052877f11541f7407791d2111403b858f1d62134c26f83bf1d5d01de474844500ee3ac42698eae87a301ec0004077888a3ac447484df00ee0efe003882a80ef10f421885c50b8601dc82e906520de0bbc605407791d2170c21e8431088a01dc53a83bf09a641b41ff80d4877f170c82b906905de2ae206ad05905de413a03bc3c111d20f442ca80d5004e00fc2e184a9087a10c403b8fd71fb20bbc560407781ba0efc01581d710e62fbc03b87c681ab23a42e185c50b1a12a40158431088a126406a90571fae416c248d05d07e319dc36c936681ab005c06a80f9083e14640a9812b07e22b04248906f18170ffc8294ac19fb60ffc7ea449190e61f1c41f849120d22ae61ff904c8933134c24c841f20b129d683090551a56417a474c431088a0e2a461c52909490e2e1e983d50b1e3ac4755800d071634ac757489784060a22371d215017d0f6e0a0836102e50e0e2a4911686fb0df44e0829f16c50df614d829d13e50ba62948d5e83b3034c0ec867901b61f043bd81f9181506ee1be8ac105d2464444b837d15820ba447588e901520f6c8c981bb15220a6c52886b51b5106ee0dd80a9223a091446182e923261cb43998a910dc61bd4379853f15022afc0a2826b00e6022c51c91d1070630d2461c77105d1225e174877103760e6c17486ef299e1cb41edc38705d10e0e98187ae86fb0ba43b791f507b60e1c44b85dd04d6230c548838306fa0e049d7832b0431230e1ed8a51053253144cc489785d20e1c1ed8a5123d219c44cc829903524a5454847878b32164430043db85d206ec47588e907b606a40569433257611fca46876f23ea17dc8ca82550c36496c20d43db85d21dbc8fa88e911d617e4a198da885d3225c5629121112e2344540838f1186266456281bb0eea51c43368a91153e11fc3b381c705320d7c5548a510ade026455c83db050a080c53a826500e60e1451c8f73028230d43d787b10ffa1e1c4058d7105d20e9a6ebc68f05890f6e562947115220d7c54f824507b62b1451c8f7325c52ae63ba91f50bf217dc0dd866d08fe5064554947115220d7c54f839b11d623a4131824504aa18ac2d494cf1bae19c40d994d715720f74851909f0e1a102497190a1157e156c51c4dd78bf253348834897918626645628897158251c45488767038e2a7c6eb90ed14723dcc1b191d3222e4cc428e8abea1db43b44cc51078736441c8ca82070bee08ea8cad27f0b51441ea67868f05b943b644b83db1581375ea388ac51bae0f6e0e683da9baf2a7c4cc8a91038e2b143b38a3923a63dcc1b69330912f0a7c44b48c3958a06ec054911d048a53145608dd723322a4491e8a9f15020d7ca2188c29baf0d6c0dd80a9223a091491e8a9f15020e14461cac514723dcc93a91071ba506ee0dd8897a8e22a420ddc8c306b61904560864b155218b43b681bb13320a7c23a81c70132375c659919b102220ec2288431153d06ee0dd88cb158906ee461835b0c822b043258aa90c5a2a7c310846d0376294414d93fb070a253a0ddc1bb1472253c44b41bb8c822b043258aa9153e18843ac875314da2a0417881ba912f230c3208ac10c962aa454f855108da188444b836d1501225e3258aa90c822b043b688c306b615bc3169357112e227445087fd26ba219c4098d710cb2517417585e906264a1c53a48c38c822b043258aa923322a443b688c3158a465451c894f06c643b454f8551246e2afc28e8a8126624d5c03988970ffa4acc130519b853e11d49fd50ed8c822b0446190ed158946563258aa90c822b048cc8a9111862b143ac862d14da2a048768a9f06be11b48ca829f1332022c6b081bb83762afa8cad19527f62afc0e3855b029e126c4cc48c38eb21d4c47588e9118546464cc829f053a2a449a18a50a2432b04876c621153d0f6e3ba920522be4af49a28a9f0a7e156c5588aa9133211bc55f83cb0132102437483db157212241ee8521255e113a1edcabf0dd210241ed882f21d90f6e20488351092363422784511b06148453383db0c5a2a04243923b21ff06cc28050ed888e3fce039945e9f0b1dd49164f73958a154451c4bd18152510a51fc36d0a39065e5f88ac0818b037451f858317a102fe05f819701893db626184c11f093d6e0d683549c031d9c0a185490491375e04c94988fdb10a43f643af8eee0eba3b9c6f926f10e061c087729ba71d94a054d398152)) (q (ReplayFast.packedGroup 6 0x147e4a0807b11e1126e24d844d12a625944ac8942899b1adc399444d899a23c4226856311a511364a084cd11e21134883894d0c42360c0398469099a23c428f89490a8a113c48783c521ba10244a189650902253445c88c10eca21f4757444d899a23c428f8949128215140e683c3078a15ec9398753129a117c31090d71286438422690dc8cc7046c56f44cd9282113c48783c3078a0f1c266836112664934331894312ca2534302893d1171198e4a489410aa2113c487844b08124544426883928623632266c94102ba00841e08013078a13344a686631eae4d140474663889e243c4b28943014625042a8815d0042004c1e283c708d2120c45c808f037e01ec33184091292493448d893292cb0f0c1e2863f08fe117a266c44f121e0f0c1e28605117213344a1893d8902513a266c44f121e188431a87650aa20f141e3923708da252492689331ba6227c44e883b10ce49441ff8658889f0f041e183c5078e13342278e1f1e22073c4a188f112a636744a687651eaa24f449989410aa2188491b8c19129209144b292130aae4b7c4a2894707960f74858493d9eaa3c442278e1f039e254c6ce894d099a250c47880250036008400983c5078e493449e89489eab113c70f8f11039e254c478836111a224ca49ed23712793c4622781cf089e390e3b881d10af21584469c9450a26234a229c55908a5387e22781cf1c3e022c2b28d829c3f113c0e7851f1292254c6ce894d099a250c1e083c3078a250431084091f16434c1fc90b89b3b53142274d8387820f1427b8940889f51c42274adf87860f1c2804a6d9c3a25b61fb8e1e92d70f041e3811509d125961e283c725da14d40d787592239114e1e283c715bd113e227864108a5122691392af10f5113e266894311720f141e38941089e24cc926894908121224331807b11e20dcc45e4489899a250c229844f1266126c4a083c7078a49344a4840900420f0400983c3011e48ec2b18a6d036625143ab8507128e12241e590b48cc70f041e183c51ebe0fdc7aa449b928225ac0108013220e023a227c453089e198c4a9896511e21dd41c4915f093525ae1e083c509ed25964a080210782004c1e2815d011e13da331c44f117213344a1894108a6008400983c50dd6441c478808f037e01ec2a88361125e3d8c3d784090ffa198c9768948889f22e42668943128225644a9844f0386234a4acc8b9128200841e08013078a15942ac856111e2023c4a4894500f610241e58f54889f14fc266894308de026422788f100f6246e8d1892e889f14fc1c784cd128611bc04c856f07860f1c28f89490812360c0a2884d10a21e2c41c811b089e140448d492f80f60f6a48dc3dd128d22f6128826088a713344a088b91286253423a848508a6254c3108f0c88a7250445c802100260f14917912511e2023c4a4807b08a5147e2ad851e90fb21f43ce80be899b192c1e183c5016a119a25dc1ad034e063a24dc49b004a0f0400991070232133445e8ee70976391245ec4b7096638ea266c3c1078e390c78884cd1dc9147e0a792ec893723cc24d83c1078a13dc4ac449b8116126c039814d126a06bc45e9199128a147c234891b125e237a28fc51f07860f14917927308c225c44b6896506be526248dc13d038e053449a838f035e147c0a7896b0ad601cc958829f220e25b228fc3c3078a025c04c90f48937126c8cc894489372564976896b232a48444b8876711be07141c6892f00e615ac1e283c70a8a126c45e910712da188423d829f1b3a439c86e891b0a3e102495889650c96466a497c3c3078e047c090892ea3370f0c1e2809108ce25942048958a32b07340c8492f925e0ce44b450f592ca43d448d5193829204340c75191a4c64e640c6432b86f20cac1d7512186be1bac3314ff59fea0b8a3d3c7a7223941be19383231525414693a9305227935268378b6c99f74ba467d8288973f0d8460c49e5a0a22e7c14789e487bf0f7c6a45117a9b2129259acb351365441e3ba9204a1db0ad418850a3a85e145c8514e0b9c16110c68150cb86be4d5a851d46b17113f96221842b1bd924064808f33005e3f92480c02d006a3d521a4c6170692097247ec405199523e648088f9052a23f259acb5505262cd2850d41d260d427e34482e0a0df193c82a829f13650b06185830f05824eda82ed05d053a0a6c4c5505f96c22d441af8b8c987f288414c8c3e93d30a6c4f44c0fa0be293a596c2d304d52bd6a1b8b2d15ea0d8c6074b2d86ba2cb2836c1851a1d418e974942120c527ee14d829913f541564f2905516a941a64d3829315c141961c282e097832f04879850f2785418e3158284a0c30954131505f932e0a64547505d9306290c14f8a4e9fdb432c9ba8fed0b5a3faa82dd0f3278614548474a1fa952287c14e829b13e1287e50f8299187930a65058c2916f94166974862a98530a646145057853a0a7c5ac4fa38256140a5ddcfa309823e7a2e6d47913f5000e137860d0b9a000c1264ba397762e8c1488c28939b2734147828d13d127365d182991399413e29484ec80fb016403e4d5f8b3e357a7edc893209e3f6a82ac29d1835414614c828d1391413e147828d13dd3f6e4e98299174d0dee1bd91b69fb30214a06411d8c820472544c26b00ca098a09ad4711511035e09a80d71219038625880e09faf18fca2a4f8d8152) (ReplayFast.packedGroup 6 0x497444d45a183de114a2cdc6f506ea47522c9d0310fda409a255cdd1239642ec2188f5c802715bc009449990165162227ccd9214e427421390ac87e30e1c17143c79dce3bd41fc8f18878b232c7c643c3823a19a219fc24505520cfa1e0c36d056a0b6a14ec29d25590dbe101926886d720ec403846d0812521491041f783de4732050c36f25cd0276192913c80bf0d848f240138c72017a004c3c3078e002400992db004b14043a889c280433ecc7cf84b12185004e00485a50b2616842cd809d11c2004c4b589770a2a25a2009c009013a329c0fb85a10b36164c2d288e107820f141e388f5002612a427384e912ee1adc16b82d905a20c944bc836320e241cc81d90771fbe091c83a4013813a23d42d0859b0b2616944708009004a0f0400983c712d204640808fb31f3e006e2558f9c8013002404e80a0801300240ae88d2801300241f892db0ea20084009808f231e0f0c1e38501067206cc3ad85a5004a006c1e093451a0e0dac91d82c51e6e24e428b88c70932236a1b5cd0707860f1c19c801b0b36086c11e8d0707820daa1f8c3c3078e4b6c3ad83390012006c01083c10b36004c1bc808f04be484c10d93451a0e08f41b5c8fb2389028645483f1089e247c0fb80090a7e008400991850ef225740478469268a4c448c7897512f20d6c1b587650c4218d449b80a126ae21dc32c43f18b42166c2c985a511c225dc28a89690ac2158c1f8897885671a0c15943f18b4a164c2d0859b11c223d445d8976876f1d9c99d41dd8eda0a543304009813a0022050c3c107861014912409d8a16143447540098012009400d80210026236c28b8962801302742d2859307820f1c00480a103ba231c47388ed0ac6188446f86bb218907760ee8517119907762d2859307820f1c25485150d7625fc45c897c814348442b088c70a2623ca004c8c1013a0fc415484990a261e2c46083f10552027424c851325b61d441e183c70a02069c2be811b0cc614fc05081dd037a11a41c883b707820f1420489010012213441c929b0a2e25fc494897d246e0d8c227449982ba0f0c96d875b078a0f1c28081b308ce06b43ab853d0cc60e4435e853f004a0f0400988eb11ca237447387690c664e04467835506b648dc47685610e52229c46f409d8786230496d875b078a0f1c28081b308ce06b43ab853d0cc60e440d3811b0ea20ce41f8853f11a615f49a2846909321fbc46f88e511ba22c42b081bf01391fbe46083c3078e14040d3849925b61d442be8469268a0fc44698663072206cc08d875b067214fc0de80a103ba02743c5c5610a2e25ba0eec3c3078e14040d683c525b61d5c29e851712f502761e083c50812240404e40a187864b6c3ad83c5078e14040d984670a2e259a04ec1430ad60edc004884d10a220e4409878b2536026445a88c5116e1fba004c14303ba21ec291874301c64da441e8847013a028400448d38932233428b88c70ac6237a466c96f0ac623da460c9770b4a164c2d0859b0a2e238245dc36303821dac29f8325227a155c408880b12ba25cc3db880710ca050c0b9915108624bea454c563115122e631090c4915325a42d285930b42166c28988e0914f046487e43f187e209aa43ed3a519651fbe227913d28b20d7491d893a8fbb10248a8466387860f1c19c88cd0a2e24c224cc5130a2223aa247c1c1028605c21f8c3c10786123c33182cd07e241241fb905287e3123c331818707e21264169887d06b603e43ee85a10b36164c2d288e111ea229c16683c1078e1fbc7e98f47208e00b456047ef87861fbc1fb8f4908562572453c1bd0a7e0f041e285570ac225744b989790ec61ee436e907a90fb198c16982cd07860f1c28081a725b61d4419c83c110fa0fdc81e9173114d21f61e18ea88fdf0f041e183c5208a0fdc8254499859a12623eec0250026046224cc49907860f141e3850b07ee412c7ea904d1e92414c2df867723ee1eb224cc3c107860f1c24c90468cc7123c1f8835b23b2198c16f8313070a0e1c1b6837911e625c449a81f70382222c3c6d3051ae1198e8ec83f111be0fc41c385a5004a0f0c1e283c712de143c4b48339058a49341b78568891f0fc416c82d5059e0f041e386630f1a13d43ee8fd31e8e3e1c81e802d28fa0a8409c87a1107e123c2c1912f0456402a3eec66307ee1e361e083c3078a412c8218fd51f123d2481f88bb0b7e25548d082a08cc70f041e183c7208e0fdc82643f1878e0fc425684c70cc60b641678f8e8cc70fc426284ad07820f1c87e82cd20d50fc61e083c70cc643f416683c1078e0fc4823466387820f1c16c82cf1f0e12c48234247806a16fc21382470fb90cde2df916c8567038c19b82b30fde469a2bdc90310dd15960a683508a3f076c21487d91555124e2b6856b0925146e2df878c8937232c9094453856a0c2c18487571eb508062ea8200889b1d5c39641f7889a254c721844d12a607dc01080132422023a0fbc8b9089a254c22981f70aca147a0fbc44f093623041e083c503ed114e226895308a62524227849b11820f141e3857b1e7a146c7a041f783ee25022bdc57b089e126c4608f428af711344a98453129215ac227849b1182253448788b9012e0e4c29f85650ac22504478894508f606fc0a180c125621e5c3cc866322f621243d88947232e05cc4548127048a0d6c49994291259))) (q (q (ReplayFast.packedGroup 6 0x15ec2c0434f869e09724abc28f05322e923e1c60129ba0dfc1cb825c868303740b4802b06821f0a3c8c05912ad172e01587910b952aae07b890e94570b1c135415582aa054401344fd89fa4b3a504c5770aea069c9a449ff89b24e524fdc317064a2f9a210cf6b235e40a42109020825304a407b49eb8c6a0a5c85b49e98bf216a24bfc929265125f6752822d1e4125ee2ab87b30ea215e24bcc4f90a5614b422dc7611282116a4bbc54f12d524662df92488f4f17843d38dc88c2b0cb448c4539883a106c30a853892eb0a04a2446879caa04e471646858d7625d434286870cca199c3b04975a9421aea4b9c4df235125c62dc81e692df0c4c1188b9292d71d8c987496982821bac231496783820d748b291e692cb0a3414789ea92c75364727495d92820fba4acd1552291255e8a5802d26e50d0688a883f06810fce2ed83f292ab16f474048498bda17c456b45d3a27200cc2e9482f872e1dc437a85de8a4f0f541e9800b229d11460a18409088e20bc41a884908a21d0c2934953813218e4149827a92a3192c1cd8cfe845f08bc8f844cb899628ac1af8a2c923b1dbc48e866c929b3724691494b888a408249cc549127124be0df8551125d252624a8500928f036c0eb4945a5e61f724a1c1b1035652da4a0c04d19e50dc60ac86ff06da4e421b2c37104b20d942d4493d811a021438a493ba31a470a428c14306c6461c49c88510272478a49cc143230e44c489e49379b92447ca7149358de61cb2499c7650c424bea498c4d70945075e0eb93ba925b155c2bc81a70f65177e2ef94b080130024977492b8012357a37bc0090ded24a60049506924f002450441578012055a0a5c00902950416004810492470024a6349218012494a48fc00925e10cee004833a8d8b002436246ad80121ab248ec00928f5246e004943e923300246784917801232a2489c0091b55243e004933c921700246d4490980124cb2483c0092365240e004924a920300248ed48fb8012442a39ac0090e6923e6004917c91ef00248bc48f58012443238ac009221d009e00480268b5300242d4436b8a8a18cc31087650dd20dac44f871491e71a4429584a68b031c342c048f1806223be33c93668817036c33c840a91db38d419944b383621d820fcc76703f1091e25982468fbb15143ee48eb8ece432a0eec63503b916762ce88f891cf0dd48dd48e586c63802470c46912ad088610f822083f700d40fd48df853e52fa46ec0992991224e44994ac8f031b343c048db99d632da44bc641112d234e0e38c00919f04a458a48cd86e250a2464c0cf1af9231e0678dc6918b033c66b48c1819e37d245dc0cf1a9922e60678df6916f033c6f148b3819e37ca458c00904da00648f648ad87223e423dcc5490f7122861e493a28c87190ca8847e3873a254239dc1bd0e751e062cc93588e2f1d9c98d46c7862e3c122d1c6611ca1167600c828d0522252a2b2c771251112263ba915e828b1b0c08f83930ad605140d18f910ff209d417c4483885a3b9a1b9c02f26dd0d6614f87e285d718cc160c5f1038a0c8433f42ad8bda18da155c1b3051509863a7920483f30d7c65941d5864252e200cc01902eb4ccc34981df25d2078489a828303521d4c98a40578812122200cc8b506b6015c0ea801f0eea120c1c3892b06da242400486eb116e242c3b3805702ea23bc0e0838d003216542d181df0b3a50b4895866d00e6245c3ad862d186a15bc3d787b10ffa1f144058d71074e0c4c17582c1120d007e0ba801e83ab05d402b853f269e007e00f942c82eb0e1445a405780ae05d490888ee82eb015c454890904c222dc48589230eda078c0e0814106ba0e1c17082dd01f20c4c1d388110f6e05d202bc92b116e242c1b988ef06c6070413081e30aca44ec40887b700ae0b8407c81d512120d644908549091d075645b890b06c607040a0817582da01cc0ba405792560dcc477856512460db448488c903c6077c02b89071c6a2474287892680af22dc48581c1227620243fe92751ae21bac0a0880b10ca20443db880d0fee0d8c3b688ad03aa0aac156811f0e2e03fc45881730e36449c02b8d3122321f7c363878103f20be238bc8b71216070489d88110f6e22c48f34565916e242c4648325124d0dce13081e306e60c4ca41437392560dcc48486eb116e242c1af826112461db40f1838511720b8408a88c912320714445880b10ca1c6c2a5891284c322dc48588bb125609841b1835f11de0dcc4844261924622ec4958699116e242c3b681e10aca23bc1b98385121222e437587171142204c460888b038e22cc04582609183078c18982db022a27fa2b2c923117624ac34c88b712161db40e088c11242050c2a486e90ac9230645b890b0382248c45d892b0d321db41ac890902821bac45885659182118a1b9c1e303c20dcc2b248c180e650b245dc6b7124e246428a88c89173188448948b786f222d60f0826291631544489435982b20d62454c1e303c20dc48ef473783a2229238fc1cd0ac6063238ec71f0e6e1c72453c33106f521ee0c2887780ce4912426cf6d1f0120f641e840123d520f676f83fb1dc50d660f181e10dfe0d6241ccfdb167503160b380c4902b3cf480c844320511fbe614905713d226da3c5d05513f6352233fc76d0cfd198e82e8c0e88db11ec236898e8cc3088473545a5902a) (ReplayFast.packedGroup 6 0xa4414d9480a27310c479d503786964fdc1624c7984aa44e263bcc77149e45b45af4c7798f231da7b6c62b24252e8e5d193aa96871f5463593d6963f454457f431b96c60a5459f431596860c545eb831b02692bee5ac8b8106c62b4a2cec1750b392bce9f684c50982407a56acaf3163e0d7c57d484d9eda213426490329093212459585f315a9404681b900f0db24042232c91708c945b61928b88a2cb4c0448951618be217b45b05151a9020a345704291a9020a4456d514f856a0d543ab90eca2832dbc89dc517148944e610885a8a25731a460e8363161d449e5868c6706c6306a892c98d13fa143c4fb511989e213b42ab84a6a21f0b54135510d8b6608b48a04ba585320a3c5d2510b86f20cca5d2cba9174a143c52c418b834e062a4f5c47d13d535f69f88d7c926716e431446938a8a24ca004c693001124ae2c7892aa0ff154483f490b82ea242a47dc17511f51bb629484d30b1e107c00e8591094917960f785e4828b1bb40a2487d837e21f232dc7650cb526960de89a480270e4c0094d39873634e206cc39101b1169614985a48a3f16dc28f40c5806203127b9c7751ee543d61b092f6a0ff0d849714909a71e242259ac2b905b527964f28b3485870c9c4f8415182a20b0a7afc1152489367625f8f5e977736745dd4433886641fa30dd345003e186a7afc4c51ebd41f64e6907c923b4d1400f891ca0fb2d644db8293166d2d765ae8b33169241f45ab4cf199e2395a186c30d03be0c22878c5970ce941f623592fca037406c7a2920d1e7d406e83e901b088640b283ec43d086e4082219d07d086610e4841434584ca0d1413550e796fe2d641928a4895530c8c1908aa8926314f44988ac092434e3c49050dd8a7a134c560508da3f6090a83ed08d20fa10fc84450d7a9b2140a869c325063229da161c8b505860d5a83fd09320fe10d4844504790560f5c8234b4396862922865cd87088633d218ac321062a29c2864c36d27ad2d4e75d84431d912b2e565946d06c60d745a94acb95b22b2c56650c582a2240a4afc1c112bd430e1af895f8ece257a85dc04119e542e6a248015282d42d60398d8323f60102161c25905860d52277c4ef05c142c62cf86171f9a1d82856c08901061c54735944d0a0203cc481461b9202186a3c8c4310f21429e05286749c43429c71084291c51429e221842b1e054276077890291e723cc2785077820a1d8283ad4e30bb63e941f55073a4821e8a700ce010ec141c60f78cbb25a243da736c2211ca925663b787308cc310a44ac42218cc208841158e6c80df01bc20d4e1f9c3e0b12835d0f7042d021e3878f0e810302040438026a0bb108c7704e759cea087c73150579d721c3c765505583820eaa829c7590e6141360868113004d0e963b583a49e571d5c795504b9db20ffc76747899dca1e247535049a2b6451a823c2df001e375a822c1ef042a179665d85e4929b34144a650439c6a372419c494d9b924cdc1f544b7929a38d21a0c4b7068140fe1cc88f5004e06e4078831096872d6418b8b42a07b448c08c503b8ed642f24b7c96f265d40be5b78a450a1e2da2094c2b70251409e5128a531486239452644039d823aec2018ec6a017448c07784eca00b23d41994fff8b1a166435d4fdf8e2a23d47e64a29a74e28a27eed4e307d6341499b4fd59c6a538c6914fd39bae0b7a479c8f309d93f362ec86d69f93045c088820f004d28ee2658a3a996732cc7b84fb780663dc2114c5b904511fc67478ea50fe23a727d5d3d313f63ca454249fb93f64f327cec1391c650c36367830c9bc7378c70c4f918366189c1444f8fa5fe19c27c4c6cf0621174e26885d28c37186c2d44f559eaa08e27c3cf031e36109c7754d498bba43dc6a44f6b8b7616fc90f90049ebf36747db4f5d80ce119a7aac5dd29c93d46a6794d909d93d3614082389e930b1c16980f69e8f176ca6f4e1f872e1d848b08e1e9e831d740da85049e57186c4944f279fba40143f88ffe9e4b0444013485d9dd6100478647f190ba1fc49b44f119d76100476044efa6fa13ba29bc5370e013c1689f81249d5f06ac0db80ca9d5339aca0e815a9d0300e42c7882a9cd7032406381b89c9f1b3c3b04e43861e0b1c18844518a8e114270fc6f90b51380694f86d10b512f765ee8c409bef30ac6fac517026937ce09c8e489bc704e47084dd19ea63d342168f509b9b1bdc9f04da981de46fa4fdc9fb1b51371ea288faa9b573c9479584291e4d36a618f8bd49b3b131c26484c32191177e2ef83ee8d9f1b4c36785a889fb041439840b7809a13f2034c069016d2e565ca831714cd360e3aa875f0cd135f638a8d049abf37546e64bdda6ee2f726a6c8b5035e06a4491818a867722d43b7833b0cd1352610c814b11ea06e2683c1af0352063a67fc18102f606e2679d4cf0d1e0b82161c2c30b5133c61168ed899d70cb49da40e981d2009a66cc70d0e26405a231c1430dd2118a66bc397057650740134cb39f923f3c7e683411e5932a681890291e8a0d048174c2984b2186a5f8c6f70a6901fe3a8875b0cd900ae01587a50f2601fa539d39f03c9065e5f88a73032d0d1e132834704d5306630083330bb2509a607c5bd1b2530068aa858097271c54280407d805a01f259dc60b21e12ce614d829117552c561498b3895bf08cc1d54ac18dee14ea2bdc5b50e1a)) (q (ReplayFast.packedGroup 6 0x47342028ee2a39b05fc7854a338a2e142c51944cb8a2e142c4c944ab8996145c2554c3d987a470e59591bb86c632822fac5f505c1469e904848499c7332c2028ce29a9332946a4417f8802101c774417982fe05e40dc519f88ee11e44de516b95222b141b18a38a2c323d418850cd8b6216f42d990cca273145c517509fa63e2e2a7b0d09f1ec117be2f7916aa1d3002ca784235a75a08d205fc07b017d435e1af9308a13f482c32e50758e9e15e2816c7570eb61d747004aa981ea427c25243279552309419391daa04f06040bd90a0a02f467c77584451c3940561e589e4a0271bdc29e4fe987963b9a7aed299239a3d7247bc8f70e5902be4a081b912ba02bc0134fa38ede13f27aed2991fd10fd672c83f51cb51f263e485b327e53c4618f8bcc85db0fac1f6859705d90b0e161902c9c9f144c2888a9e89fb4d1400f84fc97db2fb418b8c2a97af0c7c1928bd6820b04148ac4d4988b206e268fc34d22c1305680b90150e1a404a5adc4431dcd2b9e0308f5c80e301c489c4927830a49123f1cb531c311c063f18ae7271a28b2028c23900a118ee5658f3680a31c040289341291e249c9a2801f0eea0ed458c86690bca225410a863b1a3e142415c92470b512c56166826a924f01449a09345003e1dd41da8701112a3e9418582b90a12491c493470180a21c02490c2c526fa3e8a467c56109991f0e046808512411c0675d84051d8d1956a0e808e8613471c4c1405180a2170c3ba9345003e53743c3860123ba24042ec83d3225a20ac32a800d04ca09ac08bc3490f85043e58a8b5a80a31dd49a2870100a219048ae847f28325374a6a8787076a007c44a8f4f1a464c0418491dd0b8214241cd915f021e099427b827f0ae6402c08b891286130ed444a878729ba0a2446781b311620c3c36785c10a12045e08b911880a3537438083b50eea4d1400f8895073201442ee8217001600540238675275e0734902817b1a9101461da8701112a30843c394dd0eea4d1400f88cf2376199423f8f4f20ea3c448af8c150b82088488c902d022e01442bc88a50a7e155c18482dd06da2d7472791c7064a3002727cea5204e1b742868b8286130ad416691c280a3233c0d381a900a247441844c15a9ba180472786cf06160c3c15a81a7182a15e2788c8951842142260ac8a5234d1c06788847f268a1c0486b83b50a12085411090e91d223004288907c8e031dd48af87011e2211fc1da9345182a435ea0c8b00821f35cc0879118982b305458087a305de4ebc83d47018c02176c58046558eea44d432a828904a206a42bc88a50aae1c0260ac9e51d212ff65838c1506ba2ff2494cf470b5224a486b51e38b724fe48a350e7a1ce518c09a83271855477ea6786468587477c19082c2a3bf262c1918998a3b72aa45435027944a01ec81351d98c8245928eac259287947461668a89004d473612c85a8a397504413551c985ba4fbc1714b0196023aea8e3ca43052628f28e1d48904d546ee7d2807f107a0c3c2ed94b4821b043439a515b859a2a22600cb6105262cf2541c22b1cbd043e01b8d1b011e043c48946ab9a461aaa51dc5c32a1d15ee2dc8c0103d112d625a857a8f0b1c3c3c247a9a2b607a2265c4cb14762a4c1ae8a8289571ea425551b79f7e40428d9d39b0af146be00b8f24a34f155c8ce40079c2a001c74e519b8b8a4e246534a07940e38528caca9d231f263423a8a94a053109c814518da2324f644b151618c2e1c02874c9bf1cdb26dc28a89829cc3144c2888a509a0b4d1430145a3a9c63412233c12508a502de05b846689eb176c23342259cb613d473042218b4639b41108224a18f0dfc2d450858d9e0c3a682cfa507d634142f1830ea09f192c05a828aa05b260c4df832513613fa694585a89f3b3e747484fb3802a005ca1c89409e4b00540ad90f69b3b1b3c1854c099a3e446a602c0ed05890d2e1a5815a8d573fa428246a5a2464d6a2c1c6ab0b061a925fbc1c51ec12eee08b8f2496030fdc75e42159842084c6e48215025e537a255cb0117f60d846204021895613246d5401b9f660084261801a95ab36745dd495f980a307c1ae8b1091c3302456a8c2d06c22fda455c36312bd10ee45588e10875302656a836306ba30227acc36d250910ee21d90c7087a3d62812cc25175230e497e8bfa9eb7305c542850f183937666248c450a1e2a5263dcdd918f52c063d48b009e8b0ad47ad90ec8a47050c291418b835a062a79dc181275d008e45a8183004523fea1788ff14ca0a345474dc781da009a47fc29b11fd2d7e8b08b5e9b5736ac6e3843108863e6a461cd2b0b3e230a5b6d0e916da17b45b74f35953a2c7e62c850f18c9252e58f8f3b1296407a58fcb1f087e11047a24b1fa062110c7a14815963e205263dcfe718f63cd27c1d04f09e1216ea10885a894314a42504f63a5a62db20e4c1c926193cfe21e84231ec532a66548f829e7b140428284d30ea24822212cf3f1e7a10947a24f3d887a108c79e4f3f9e7e4094218902ca1030db4a4a4425884a40a283cd07921020fdc842518796920a54598507987fe101483c4b7588ee11ac5ba51618be6458461e4b5fa2c22d7a8bec5ed16a145e62a886eb12bd45ce3a1926ea2db0ccc885918ea2a33d047004e4f8732393a89cd06316852c7e58f92a11e89216e42d8760963f10a489c4291963e) (q (ReplayFast.packedGroup 6 0x98c61384ef1e6b4b4404488b503a24624a3280d127ca1d3c995890e89df02949a28c271e4a436c06480c719da47ec13188e9116a0cb417080ed12060b144689277025e13bc2844e89a68a3cd414a8f5a99db02946769345184e3182676c331014a08dc8fd836d070a097c6ff8f2519da238c8fd8cf9268a309c79290db03a2020c04488e91902031c7448715215a1e8c00b8ea912f64ab47a450318c423a8a7a4cc530a2e2a5a792c1d1015612040684ceda3f63c940e88cec9e4b020c04491fb268a23a464080c701923a2438a90ad1cd61e8c00b8ea912f63c9487e852d15a93c969a28c889d1349442844c61a26e47ac853469798c220aa299c1d123124892052c533058e0cb405281d12312098c9df80cd047a495491290711152165c9f2453385c202948c4823d19d602940ef93bf25a2495419681d1244a03442c6890f1e9212e41fe84d307b1029605280c9018e08f40ef821d0902538c299826d040a240c07780ed05c2097c81992130eb6184434b89070b5642ac05c8a559df2251c72d920f2061251e7448e651e02391c52a8f208a6708f424094e3014a020c044808b065a0324063821d20720b8412f836d219e00fc00b90f71e4a42ac24094e303be01745c985090aae13aa02ec5330a5a48243a893291df23bbc7448e651e02391c75983bd00ba00c44a34eefa68a194c1ff8f351dea10b477750cf8902538c04180890192031c0ef8903043603bc2c68b93225a402c284503983be0b1c076826324ee012c48150338eb2097c90940a5a3d60292818c6530549029611e832d1baa074406594e5014a43c266cc71119b240e27c1d0310e1e40ca68fc68f1a3e1d820ffcf830fa9010e137804303fd1a3630690ce80ef385c03b8eb489f313e42f1868d0dad48969689224a4db1d4c3ac872ca44f489c738521d8faa098a8f4c5b9243a500a8c3c6f50ee21cb2112c22d044a399c8f48653192942762028e649fd30a6c57c4fe7a4da3f9a710ce2124fd2d3e0ba82fb041e427434b4617a4163a52259d187169d0d3e8e28ba30522320c2a68fe880db01b42598617069d43069dc94969eab3d541214f6b9ed6430281fc1df009e009a816d44d207d17f6a1185fc8a0f40b4283503fa7fa40fa956ce951d4610a474c52a19d9a3b4476d8e570852146a839c17f26d620f27e5d24926d647127dec43f0a3533b6839883c8a633f047de826f1f9501be298806e9983330467688ef196d0a2e092828b209e51028c6d18d09d94a6690a8f18a5274d8c7b4434b80da0d2a72dc3ff1cb5393673d8e511c9a3a9293bc1b901da40da8becb5f1092427c0e0888b10121ff493b927522f94a2e48180ca92c7096413144a792c64afc2535289886a38a282ed05d1dd54a1674a8e59043e39ba905d20b1dd1096e12d82669dc33ad421f8eb089073bac2418ee09f5310fc2148fa8a4ff3bac77084311c3942be10192e89faf07140e38990825b1d6c71a8311025a3f5a1ddc3b9077642ba66eccdd1459493e0b48700a2a340b49279150a4e73a6c541ca831d8149ae1478ba8844b08b41124151803a054412e5269950a2a7414f898ca4c3070c05e40f7a45e03da8eacfff270e404a86ec98b051a2612858c965139d3f661168e2c90a33f64493406984fe01a2113c54910a1000e113800287eb0fd472f503780da40da79fc4391e7d1cbe3b8872e92c31bf48ea41c981160722495c175125503a60f180e8863f007c9a28960828b0c7c0a249318dee24c2754c0c91d5130662e08c189e571d6c7954cd78dee4372309c6132161118e2a484629153078c66b46858b821a12428c1c510a10d96454836485570ae4367830f120e0aaa5cacb95175129ce0168a72a4bf063c0a4814f094d497609c8e40a4b7080c7d25259920e4472871c29713bd1cd60f78cbb0e6940b63a8902ca117438c8454a3d947a2cf41928b32a1c71b7436f90e28d8b1b3c36245f584a617d2929d3c500f61c02914c9fd053e31928c7c5ed1e15325e5618a3706c62a3a61dc55724512c0e64b836316451ace3598af895fb30ec57e8b0288db11b48c7511f880e3b624edc29f13b542ae74b83ff1d4142a685486d92155117e88f8dc908bd487e2438938a287287c28b8662987f21242a8909e9877151c2a88c3a941330fc2698a08987f13fc280875122852bf62a28afc97170df461f8b8aa19b0a7c57c4fef840a487a7f5c20512253546489821a8b6343342d88fef0b5e3faa684cd5102d23422644cc890a2e04d4557829514bd49468059118a49f1a4427f524d82ae404a458c25311611a8e33c86a303cd492e47d93b4a4934d4c74a5241a35e085a91ece3512992f66675823c8ba317445ec48fba3c223ea84cd4ab016202d41f648fb91f6538c2c69098a45f13549c3522d835215e2913c21f1cbd416682c93d692fb25f47345225a9ca08f2458c8b10505487e14089128beb081401344ef89de486c2fa5215845a398a906cad700f626fa905c22d1cb147fe66e9458a3ef2abc4c8829f026947b66508c41053e288a8f5c1d1287547a636c8e68a3cf4ba47c68484a1d300cc716417982f243a26e3c1ef1976078413f820504a6371a8f2c08523b70234013410d83de32ec0864ceb99d63722230c12522664ed222fc46108be02cc99c48fba3c2538c47d949d050547469308e9aa39b143462d417f82fe) (ReplayFast.packedGroup 6 0x280c56e895e875744e48e04233838a1db42f8823307552b7628988cf17f92b6617086b51215280e5018af115f1280e1b18a0289cf53f42734a559eb20cca1fdc3fb1d2d26ee2fb8242936725bc2ee8220929b1e8c11b91e1246124f630191dd00a119862dc866103f5241e29487d490973c842028eec8dc70a7c37188d28efb1bc492b430f8f864404187418b916a24f40c5438987121df42e286b71095159e483944887130e242b3826a928f09fc13145678712159c931491f804e082416248f780e2098a226c751089922a63f785130cc5217e3928721299e431a425c08d07b120ee8b48266906f3e5c88d86688f5316e43d448319f423ea47cf842d1f3520662b6856b18ad201640c83ce81cb039473547f1805a4e846cb47c9805a385205bc1b3016d14ee28285010ea21d5c29d91168f2b01b48028e6a8227044c01e478da5d2506236bd2271d3514ae27f8f410ec214ac64e46b38aee15e43ba84848cbf122424243ab85360c841d540c18cbe20443ce883b1e620302356c3950732225231dc78d1ac5077614a8bb903b909de7f2827719f91756665851b196d148e806851b1f890a9e1538517286a2a12290c3850ad1010e2ea804288b71d9c38d444794ea2052204c75320a50ce61c3833a84f34d144df87750cd218b49a29341291e2c644d5866b136611fc4da863b137211a46c1827913820ce44dd892d1cd90ce63b183930ade11a420485451b1a1ba441b883b10be212c36192210fba14844d6813d133a121c19c81cd08b509e69a28b19135626cc4da82791b1a1acc4dd4279a68a26cc00f86ad136e0f2c31e8b19135626d441b883110961acc4dd854108124bf422389af00e609e44ce8523090e4d32359d345003e156448f91588c774d1428589be877f176c1df45b18aae125449685790eae4a0a06fccbb1b66037c6d14533950a13be28b8c1c89672b744d1829315f11266149813487cf3d4488c43cd8f9207921b3c3e70a0908962028224869f405483e434d8a1a2c921a5c34b0a2e14346198b83051a2f0a1a5c309174a437219ad47106650c0e57e86b28497145c512422587ee3bda106d245124e4812085cf2107fe3bea052ce5b1cc900fe01f808b070a357a01fc0a5007e09aa052d4710106022401f80a5116a01b4802810b1cd5079e2558f3682170ccc17082631cee3d6415b89250696159431d40a5807e0b840528a2b00da44b4131858f27ca3d648b6877906650296170806d0152234457781cf04c609ac19980890192498c73b82b705fa0bfc82c8f8d1d5240b43ac8c3b213100fe052803f00da442c163831304ca0db49eb824506f20e1c1ad8dd5268a0744630859720d638d4492917d23e240ba052d1eb007f01b48858379058e031c064803f0b8e029408585710192031c0368f25268a12dc284855720164632085c06d268a13c41a740f39b9248f2052c25f02ea40cc6ff921306062d3c483403f84be020c044806d22160de41c3836d058e0d6c079831300da498c01f84d3019201cc896858d0b56163c2ca90051cd6329479291330a7e25342ab9241124a40bc5ae90ab268a0a44259810b038230d414a87b109322e2201fc06d007e3724792923c807f01b48968595200a39ac2c680a51e4a42ac896858f083a4d142ca8291190600fc0f3921516be17cc2a8828d1795079e78f805d9e3210b4780403f82ae00fc02e84ea814b03249a292411c6a249481780a51d3e30fc75040a5a68a079c61f80a51e35079e0528f1e81e7097c04180c9018e0224036910b06f205d48198dff242640141078303169e39ac481890701e6498c2d592130c2209b447d8f3d1c9a042e9a280b914aa08944a340a5a68a0294053ca4f0a2e2e22052c6210ca62b645c385471e3101b60528b2d00da079c11b80a511520b2413180710116020c45a803703a20344053890f177603ac08585970b1e493427785690971042e8c4808b25a2042a0f3c06d014a22a413192d1047a022c04182c9065a22d40e88533231241c42cb8bbb02173cd49f28c6b008a15a2036c0c9014a031c891803701160464454832d05920cc403685e9046e47ec9a28c27114a3c94131862b048a12a4234821d03ce30442ab92a109560834468810b192e145c61e410b89560cd408592ad22d6142c1b38f6b1e4e3bac75a8f15079a092a085c517069a327c63f8bcb1882102414a810a869b145c286834d0fe10d9e3108794854f514c60e41e7819222947b58f250c5612a42bc87531f1a4f9419a92a1041a38bc95681e70f961fa49a280b906ce325c153851723850d9e0f387cd100a16c41b38295179617d628b8a688b6318847c3434d869a30947c58c38869b0a541b18ae2841b44ac28b8a85145e0d8c550406d9e4a022c01b808304c618ac06380c92246046425488b5120608749a2823d21ee17d481f804b041a37e447b834d182215c45c9806d0dae19cc2d88f371f263be4a70929303cd0d368e285790ea214141a68ef891ef138479e8ef921560d361a688f7085a3bbc78c48f79dde3c02454c2d3014b0294676826a89df22d43b888f6869b3a241a68bb30a1e296a1a6ce891759029627780a519da098c0448f2503a24d1461388b5065a0b841a693bf01a2442405388a927c90d36044808303a24d1447480c70ae203b416288d1069a49dca128fdf0ec113be0528ced268a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152437481430382204440587b7100e219424781732442149422d80dd0b9506d61ba91868363283c505862113e9015e2a38056835709441a881af113104de02e900280fb01f45eb8a71063204d203ecbed1561017e2dc85b32069016e3e688630d4d01068e980008037016c65d81ef0472006c11e91fb00be0e541cd8cbd008206d43aa81ab0eba09ac51582d305aa04dc03e850b0af2134c28184cb15160a4c5304137a1de010425485171981037e5d2946919b901f665e839b072a4dc202fc05b003632ec0f781b7035608f42e1868080b7016c65e8cbb03de0e540db88c3073620e4613839704ca4f5c6568cd30862339a02dc39b072a32f400d8397036e06ac9a28eaf0d0223fc041858f04ba236c65e8cbb07364f2428b86ad167a09bc73e4041997a006c1cd839500b6010441c92631d5d01060208cbb03de08f202dcd83008346a400dc8fd003609ac0398608803707f402d805f00fa01040398eaf07360e542c0839b008201cc757839513ca193c1cd8397008201cc13293d71d5e007c665802f036208742fc8387003604dc25480df23aa148209bc51b07be355a06fccbb1ad6174c3308d2709a237c200dc041199632ec1cd8395128612cc68481fb0b7e146c3e584a910da006c9c380df0ba6153c8a48de881bf32ec0fd91570ba501f602d804100e6332c1cb839b292a09da02fc05b00be010466580732195017e02d8d11199635045a793ac80b7016c6c38ccb00b635042df88db026e33d401781e90f9621b43e7881d0f261f1c88a80f906b60e5c1cd839508861fac02f8d5d27ae35e43f885670136016403e85a70c16104c2088765037e1ee41ac90f50d3e2fea02fc5bf005e07a43e7881d0fd6110c3e5886d0f261f1c3ec878f00be0dca02dc1371d5e0b34665839907360e5416980df043e072c02d844303e9016e65d805b19ed087e65d81ef05a6014206fc2d305b20b3465d839901be35646a18d4505ce1b745f340df85a60b6446d82cd199632ec0fd851b0f9a1fec28984c50a22037a0fec1fd197607bc169823b0d5a36b20feccbb199636146aa81fb0f8e034c69a8705005e01cc1c2838703fa383470590a483fb32ec6c28d55043e32ac0f78399072a1a6416782d51b3e08ec6d680db05ce0abc0fe82b115922d045a382750cfa05a41d093828e0b182468141f5997607d46d04609826e010202fc1bf08864514698936d06e618a42a7876500be4c9c9a345d39c1e429469b43b98bba302213cc76d20a907660b48f1a82bf09e44de405589a200cc1dc867901b6110c43a87eb0ba62bc43848705102e206c0de815f01a6218c6da8dbd26c2047c93a86c31002200c3ff87f70346218417c80550c12076201fd3450c0600fa630c43122912eae7708ea685170a2c2d449f397562d8c14789f296eb07046f24b4f898e332a461c9e50ce21e2a388c7111f6921d62da86a923e61faa3facb751ec51bb65a78e5e83e321d48bd87f503e1099e1c3826687b31bb426983d9001a003c4614c578b724ea44234c3d9e0210c402e8e26987716e48a3405d9e0210a4774805d187630f261fc0e526b530f69c28f209877017493184d31876399478984bd8b7212f261dc05d2736391a4ddc6dd158912f6447887281cb039c0728d7286ef0ddc25e488f8f9a218c3e780310cee038435345b7a212223a2b3c5b9137507860f085668b4f16dc9ef428b8b4e0a2a379c7710de502de3ad80b686cf1b441b34069850242e2023c04700d10ef6078903687770ef41dd4c39843216640ef858d24b2084a155c1e30555309e09b90b48d4716f4351428b8b320a2a612c1e118f11bfe0ac86ff28791caea5282428de71bcc3954c158bf217dc7ae44fd8bf20e5c1ba859b09fa258c42f4c05865a0f025fec3870ac91d361c887630d861d3232ac037030619525d2c1bd037e07044c54b5d8152242a2f1c5030a02178c1f74b4f80623902203c4071d412cee59d876d0ece319a59dcc1b0eca307a252c2df1fea4df2035c4a921fa4e5c294859f00d6129468b80ee964b176c2fd49bb88620164a018b3b0c1610c43f8854923d10f0e3ba83c28d9b29a4149899a809707bc65d93af008e012c67f428b8d9a3732024c125209e01241454287a4020a1c4dd821a848f3f8484190872122091c82044f5a6fe13d42fd4887982a33647c1477d887e40a2322c6450ef91d7e9d792308b9b2bfc4ed89a08b034f449ea85cc826f04dc0da83970eaa06ac3ae83950af2061460885030a1222942558cc6826f160409b82d3197607bc67182390c0517561698238800b00142bf45818eaa06ac8d941378ebe1d5433488db268a2c948fd8ccb196e3dac19b87c70f961f6443685810baa14fc09b45d5a68a193c65d85d527be38146c3892700ca221c6b645d5997637b46f48d79124e014c0328d6904de34b22c0c87727b6060c131413780e632dc66583370f9621b43e68863164a3dac09b93450c9e16047078da127ea25542ea8711084e37046f6818310ed16069ef843f0b0245146f893db1add2c965928399072a0ccc59286ad19852c9616b93fe95fb4f7412e4845805e2112578c033021246841e74aef898e12fc7c04add80da090a48fc0ed180a247c182941c957f0c5c55f4a03a4ea1aa24afc5511ba5226695c88988d4f19dc35343ab8756280c1ae895f1509280e53d895f86b6) (ReplayFast.packedGroup 6 0xa9c5178a9d150a29bc550838d215e080c54a8dff037615bc319824504a229ec37592750ffa1ffc4048861227a1b04189925b1531032e0b080ad019628bc27e80d915422a149a280fb16760324153810714f606ec9a28a9d05ca1b0c79480ff10125172083c36d036d03fe3fe82a724ea09148f09213152a18b4a0240cb82c213bc06580fb815a058406482a706b606dc1d540cb862e0714056934502c2036459d82a7074e20243fe80cb1bfe09141288517161e31a493a8c0281970c5c056934502c2036459d81c5074e20343fb88110f6e07bc36382f3161e31a4154801b054e02a49a280c9072e300c0a0873b18a60744290806d01950366056816101920a9c0ba8373075603641c3849b078a09ac12281ef040a01cc48180fb145e2be43638b0e81f70b947d59345054e03ec54e8a85037629ec27e945d0d8605044068811101203fc3fb87b70ffa046c09382f502da48cc54c82a901f22a6c24e815281f70b947d59345037a047c27786c701f6300c0a080fe81f7517407d40ff901a20243fb87fd165e0be206cc161054e0324056837307560e1c1e2826b040601cc7d58bcf15d22f545378be702820704a2c88110f6e30d40b6853f020213345ef40ad82c202b493480d901fe0a7c09d40ff82c203fa06cc161015a13bc93440ad81920a9c0ba86410732159c06c853f015a080c1a88897125644d482c81af03660dbc00d85f70bf2199c56086cf1a3e3e22056c0c90eea0a9c06c853f0c82041c06483c3003609dc06485a70ace11fc3ba82a702c23eac06c83990c82193c0ba85f7015a149413282550c5616a4a6c868f048e3b2c25a8ec28a4b006c1538d1b1ae649147e940ad80360a9c06485f70b4e1dd40b08fab0c82193c0ba94cf0b52242c3038255015a099404780291caa478c76442778192169c3ba82a707321904292858104ee090a2d3c5f90785160600d90468a4b1dd415380c901b214fc32081078cd208dc916867081b3032415380d9040624ac0834123865a496a083c2a70192225c0d98175078617e436240d98a4a159c23f816107320eac06f8fab0b0228bc4c68a8511aa23645378a7b152a0e343b59459028215bc04c89671022202c0d180d90f6e21940918c3500e601d403c877b0f42519c53d8aa10e2e041a2c0c5170a4b159c23f82a70732058406f8c1d18062c3c4fe81bb18920e340a0856f013214942868c5b0b022f9c08f87bd03461ec44088c35227a01cca338c688b03032415386d50b0114960b080c9054e05d418989fb25ae499c94382550a49160619692668acf0a9c29cc6410eea19b21b9c375036d0d46101892b02ea19041b983510a4b17e436744fd83822a120b0c2a7039e0a9c064833102c1116e35786b50b5106de0548175036d03ee5f286c718c9032e00d82a701f602a4064845b09fa448c07682db04be032a290c6b10d722d7227ed43b1e9a0224090445b8036032407d82a7015205d49098283040a148427e912308b5148615380fb24260324a23824289fb0b7c91f845b92060992197d2d704063d347c640fb81f603241538161914e0cbca04927906f2441498c92451ae6526a07dc3df01f649a409dc51713f903ee93481611836116c09d831701f5116e06482a724b62c7a0b0d269053e13ba09dcbd5053e2f9207dc0fb01ff49a428b8c6481f70a7c5ea9269023e0e4414f893f08b6070c064821d1caa331407f87f90f5603ec09d814102c22fd41b68eb881ff032411c81ef24d20a7c9918c1c81f7070c3d581a30276024c04a80ff01f6075a22dcb0d219a268a1efc0c9054e0f7c22d83851b120b6c121868b0b82251c48544b3839a158c8eb92ab23b6064a22dc2390191104ea71883c87bf03241cdc23906af0434a2f4155803a22c2090cfeb0011032609080c90c0608c48a040c980360484153817506ae51c43c580a90666510c8c481d123d602240418603200a24940dc8211041e055448183ab2246032416a803e8193006c13589030192448c73b917119e10e5e1b6889886af006c0909471054e1e2c054944306ae2d54522831302ea07448f580730112020c286900516d20e5c5b8873713c60e1c5b386a50756040471c439782420e5c28a913d16ce20444bd87b716d615241cd43db8b864772090c3db28e20e5c9a283df053204821efc51713190f6e89d8396873707041b182a707b605cc5a5814304a21bfc5b5439991a20a9a1abc357159d0e5e5b782a7072e27f414c947118390e5e9a28c650536073c60e43579fd22c32153d471054d0bb61b68962854f0bb415341218a2e2a12009c12100250bb69a2835705da2a121cac36d04d62a244b185a90d620af48c5924505c10d5e9a282ed06ad0dce9a0835086774d143b7835128660e1c19d94670eae256454484fd242235cc49382db04720c1c162435794b60a4c4c642ed89de145c176435180361dbc83b866885db522c4fe4277803617e4415800d00161dd48d49345003e17dc4ff919b09be15e4a7381a5034e06a4332847f0a72178ca678f5b224a16a4303890b04ee0a4c52d82af8a1a2eb213bd1a909be27fc25485f9225a0f5c327821d196636c46544275887e4eb2137c45505d9087e26284c71c9507f676783f71d9907ee3ec87d30005054645a85a904ba1be40a841f58b8644b413541b784a2447414182050eb222f4862835681bb)) (q (ReplayFast.packedGroup 6 0x125462e451d99de351c67481470942371438b851d1b9611146e78073120e099228ec02d18ae122a250cce90ade104441687d1229632e217cc56f0f15051e67784a90c8e051c2628c9b2732373a0a3c4a919d233bc28e84c529f64e6c07587951b8a14a40a384a10d921a442b882f88f2b15bc6a3878b88220f84416451d8f16131428e478b89524e6c264878a8f1f02746c043e58ade15b41f2478b972234ba323c4c119dd016602c856f0ad610bca7486468ef711142a947619a96354c1ec8d4e8ebb15bc2b5856d188a311c24a8c428e2f02746bb4669813a2322323c56b085e53aa316c56b19aa337c21788288a5b10ac20788250f5914762578dca89df16f4447449d8fa22162206c42908190cbea6e8787116a191c2e090010cf90c6e17a832f06364adc277432f8ab614b49d7832e87d71c34260895485d73b24760843d1c3109de17583eb04ee05348ce40c1985a322c0608c6e8937071ca534463a7c609921e2c09d2389089611283c487db388418a43c59dbe0ffc7744315813a4922175c33d07d90b060df846280332e8c3f7826d003108ce08e866c839f0cf43d141b786f20b8a083c019177a1c5c00cc107039e0e7400c815701db126c1e288cb13c60e1c054944303a247ac3b885650cd212742d3890301da0b6c17086b5184a0cca0b9c29b0465055e08381b7039e00641ce934523123c94234817302ae02746288a9705d6310a0b9c0a903a2510c1ad88e10a3a49f43ae4157a31211a40549443268a05cc88e81570c5a2c6c518829b058105ce8f592631e4a02a40e894430c56097c227858103f9055e05481d123d602240418073223a0a0c3a98761241214fc0b988f5041e055c0a9417383820e749a283151a7204f40b987b1101651744458c8a8ec302a488e875303a2510c3aec5690af106de08381cf268a2cdc5be8a4901521db40e2944315a606dc79291eb16ce2dcc039875d170218842a89237246a2dec51f8b4c8ebb02a4a2191eb24c606dc7928387078a538c0fe41b795a60e7457d835d13c62d32083c73b039e0e74083835b036e02a4a3788e104d60f14044875517b608dc34247558d6a1abc48546f989ee0272083c73b015251bc083849b078a0e1c465826b011207443b886691b8e127456c4107839e1ceca3781070df24d147a487550eb34a045574755873a01f43aa8ab3146229f431091788eab0714a2e880b10ca145c6038b1d12be323239dcbbd0e2f145c52f47098eca4cd2382d34500da180a2c0c0a929c623ec7c68cfb04a2160470141cf9bea073a37cc0a904060cb47c68f4d0505073e61581cf17791b3e3b5889116e91ab63788723254d0d0684990911ea6421c1a08f948d4f17744e18f8883b339240ec8e28869b28cc1a68a38807f08f467582428037006c01f40e58036039232ac01b0ca91a9600d903c850f006c143468f8036247a035c01b00d51a1600d8adc8d03006c3ca467d8036217a29dc01b0a7501b600d806c8cd3006c35243e780360f9a330c01b1a3d192600d8f54894f006c2534179803605e2309c01b1a91182600d89288bbf006c8ef45d38036409a2e5c01b19fd02be00d80ae8b4f006c8d7458180363eca2b3c01b201503b600d80ec8a4b006c6d445218036216a277c01b1939133600d8612896b006c700449d803633ca1efc01b1ea10e9e00d8ea88733006c73543978036177a1bfc01b12f10dce00d90f686a3006c342433f8036257219ec01b12810cbe00d90a08637006c88b430b8036375a17cc01b253d0bd600d941c85e7006ca6c42a78036533a13bc01b2965091e00d94e48373006c1bf417580361a3a077c01b01dd05b600d88f882c3006c891415580361d820a9c01b037104ee3d984952895049e00d8177209a05f44a041238386030a060c1c7053e18cc04c80c111a503fe30191c481972ce418d40c9803630fa04ec161013a14ca00ec00d003a048204ec09d07be006c15380cb0c820274064817501fe24ac33883851246048c3348cf30bee27a2091c775019503fe0648237054e032c07dc64101b31dd433440cb82c20274a3792290a2e49a2056c00d02a9027607f80cb01f602b49a2816101b22cec1538123024e0e3c09d81bd0282054c5ea8be917ce4c4c5f086eb013a15b436088111012068c9ae87fd25d5054e07f8161015a4d1406c80fb0196048c093813b037a2cec06482a7215e080c7c6862d02a61ff43ff880902da30741d38313065d05b61c7816d183e304c60b86eb0ade1b04430416d864a51620a9c0ad054e03241018f8d0eb637fc122812702c24d1406c80fb019603fc091813b02820cf4154832d061504ee59d80c9054e2c3457c8b1115d22c3c58481c5215e0c94a2c856d0d822c1498e8808824f048c07f80ad01920a9c09382031bfe0944601850f17fd049e06580ad01920a9c0838bce8247032c05680c9054e049c08380c9054e048c5e7412782da058407f8127019603ec056934501b22cec06482a702762be40e283a715d220241018e350ffa0cfc6ff413b82da058407f8127019603ec056813b02a505b606580d901920a9c0918be882a7032c0b080c9054e048c5ea413b82820324153913d102220243db87fd0e7649d412291e1242637fc3ad87530c92080c5ef892d17c6487c9a6412781920a9c189925b13f503fe06580ad268a058406c8b3b0192) (ReplayFast.packedGroup 6 0x32bc062826903260314067874b0ade15ac0cc81a10e7a0274623847f0902317c4fc840523490ab601280c5098e34a20a3ccaf019e1d2c0b481671bbe051c31b42618e5209aa012c0250326031404f856b04c2138c26e8ca7053a0ab423f8533013a0ba454d881918be44cc1fc831717c50ba62b6921b0a6a04ec3a782e918b10ab6012809f04c2138c14e856f0ada0ab409d8c44855b009404f826109c60a742b7856b188d0a760628caf085611046f54261804a0314657826104d310ac2218dee84c309a404f826105b2156c16b82d1076231ac14e4261804a486c6538261053b027c1d582d91991098613091f884d315ac25040258ad609a41aa80250942027c14e82d91ac10a7613483550716027c16b82d9076231ac1d58cc8804b09a41aa8193013e137414e802505590fe6067874b0332101433f40258ade15ac0128455188e04ee2d887510275009601284fe855b0314067874b0ada329c04e8c591032305c99f82e90e9e345462d8c6d07560ab2174cca70ada305c04e80cf0e96481463683ab080a18da14ec26905d21dd414e42e984d20d540c9856f0ad611fc3ba85b1188d0a769a28193195e15bc2b6847f240a1272134c193013e138c174826908ae11541fc8caf018a110c0c98571013e3d24256829d1bba15640a385df1bf90fe60c9826908aa03141fb8de084d3027c31582d904d10e5e03784910ae615c419e839687170b4404f4355818a32bc22184411c0d064e65780c51172110c334414787f2031202ccd5300b2352a062c8c5199a027c8cd8fbf0b8a0314657814707a6137c25489ff032610448998cdf196a493c6624193999a027c8cd8fbf0b8a0314657814707a6137c25489ff0ad615b490284931a021d44281838b192230bc6d740c5995e33340a3809f0b8a0f4c26f8fbf0326231404f919b0b8a0f4c26f84a913fe3efc20882cb085e1d443ab8579034a069c28080d50d6e0b5426b80c506aa01642558d1c885f027c26f84a909fe035416a84d7018a016465a441199ca0e2e1ff8cb519a209bc316419385aa064a0a3c1470716027c66685c5028e0f4c4ff84df2226003420f933f04ca41642ee86b1239d051e6668caf19aa027c7df81471a2619442178d32828f027c2b78651028e12a426c80591bf6123442088270822381a062c56b1a5236ec6a580c51bcd135e2b58d531a6636fc0628dfa885f10bc04e413b8e9e04ea257c5c10cce06e430044a1989e144c54d449d9626311403d8a008927156c0a781cd0319122e222809c87c33efc6e142f98d06038c2494147a72a027e0a38caf05f200e4a7682f900720f5424583ff19a20be404f84d3118a33bc06a8cdf19aa0f84674448b85f247ec672409f99b633bc245883f110233bc33b849d05f247ec672809f1969127617c91fb093a33bc33b82f919ca33a425786d9091620fc440939b0d42337a24ec2f907ca336a17cc2f919990f86216885285f333bc26282f919be33a467783e1006a32e21f0c5bb07c1103621f809c87c310fc4028552879f337c21f8ce885f30be4666438987ee339466884550bb601bc19f42f9918a0be466a840519ca0fdc6688455077e01bc2b9833c85f333a4214809d197d07ae20688252359051e0a38cef117207ac46088bb09820f820f5c14719de22e445d81eb118e131401785b508863d941e741eb83d622cc1ec88b705f222ea0f5c4af0916211c3e8914b1175051e6778ce903d600bc2218883028e1e3a14ec56f0ad6311c1fb84551bb9051e0a381eb19de33a4221829d071212742da852d19a912762b585290eba313c22a84d707ee34921c4c02f0b6a110c1e7881b10ae1dec40f87d12296354a14eccef19d2051c0f5802f0b6a110c1e7881b10ae1dec40f87d110e6354c6778ce9028e07ac1c4870f0b6a110c296829d013a35ea14ec74b0ad606640d0873d0a521d7462785710ac611fc2408b0b18be27e414e8b6b080a0274067874b0c6e50242994389805e16d422183cf103e1f44439881b10ae1dec2b583891aa614a4627856118c50e2601785b508860f3c40f87d110e614b46a541eb83d61474250814719d233bc1c483e5093a342c69983e18ef60f8442c449d99de33a40a384a10a3a07ac1c483e5093a337c0a38ce919de15b438684450ef6216442b87d110de21cc5a28d3d0faa1bcc323449d9a9637ac694877b093a21ca1f2c4db27310e261ec8cd483d71474250814719d233bc0f58de70916211c42087d110aa1dec6f5939b1a5221cc6a541eb8a3a12840a38ce919de1a440f586c901aa0f941c446c99722336a1f2d3170ea216c21c4c6f3028e33a40398cef14ea15b423f848107120f944fb8a170c42284a1f2c74b0332068439e856d07ca31746268c590e1a155c14e8dfb1aa64ef4a0143e580f62c9c3108b228713156c0e690751a2907ae2b7856b0ada07ac40c8c7108fe12046478a110c4201ec6498389164107ae06a856f0ad607ac552856b01aa0f94039847f09021b249cd8501035a2ab454d89950e3e01ec51a46c98e9615ac0cc81a10e7a37ec6a9848b157a2654423829d2a110f962228a9a83d7336c33b848b108e1f4428084ff034e1d44368857927361b246858d25005a07aca0183e51a3208741808d0c8d93122c42387d110e632e2348c82310421f443bf885709161dec3b08dfb10e64e6c697464798aa))) (q (q (ReplayFast.packedGroup 6 0x210bc217000205a42a88f53158a1b747b7421782723b220d8c6871cce111479c8f2f0e1a26ea075c0e7235212a488980290bf20f5c8fd85f7043a136435886b704d60b541679345003e16a498c945f04ca473c12a8bf1036203ac7318e4503ca1f3c3d281390542105c83341b19ba20d042228ec481cf17e42fb821d268a007c073823705a206c416b82d506620b2c7d188f7106238bc174844f00624d5425487cf0f4a085c0ae82f5872a12aa10bc21702110b4616884f705db09947b9862a85a34d14073823706620b4456a84f105d2019c831873b05da145c24c899085db1b2c50642e9823a4d1428487751ee648142bc93af1ae606940d387a30a750b461698a89268a441c92242c18e1a1ea215cc59f22a1039e0288f7301ce539a0d8c1b104c909a63a986650c7e09a2159d345003e193c381876f004a181c31142b18a3638fc2148e48807b023401e42ad9e1e1c3478642a7872a416214ece491c66122c7084287868a0c2a134c2330cda503c210421781b62eaa073c1a329c6039c2fc94cd0bee087432791111ef22c042dc82470062364c09c87cf0f4a09a415084c31f7a105c0008ee529b621e430382171b6109a677383f71de9091e71d83f71c79085e2a887a88347538c0f585f9299a0ed49a2821704063de48888d2305ca15cc04e8667023a039c10e850907be457c2ab85611ae645fc2539119180a068c25582cf03f9085e2fc94cd03d60ed49a2804b013a01cca718667023a039c2fb821d003e193c10d826d1a36085c8888f7916024f14468897106761f2c3f482a307420e7c0fe81891ae6023c380830b00520b7c34c802506a2181c2ab84d50f52068c1608319157d085e9a2804b29c617e4a6685f721b645fc31585210b3e14a414390ff1f9907ae04e8a751c4103ae04e830301d615442a28a35064a2ca2075c6cd064a288c1498bca81cf03ac51d80e70bf2533428483b51ee609ac13294e3042e18ac5808e211f5503ae07385f9299a09ac1329345003e03ac09294e30c7e07ac10bc2cd227d07ae02793b5003a2eea075cf7307ae18ac1f640e7a68a07ac9d781eb268a49142fc94cd00c2019414380e7024a03ac17285f9268a007c2fb821d042e16a430391fb00ce193c8888f791b622a2416681a2842f0b94033821d057247ec92491111ef202740d1c9710f8e034ca6d878903460fdc21490d081d717e49a2801f00ce018c07394cd0bee03ac2cf8695061a30440d382170ea619942ba4217824a4d1457386b281d724c42ff40e783d617e4a6680e7035203ac10b8065050e456c89f4217a68a4912075c1eb268a4eba073c1eb006e17e4a6685f7268a007c07581ad035e039c03186a5207e009c4a4897f05da169a075c037268a007c1b980eb00c2019417a8131050d03ae1b9871501d2009c0a9913f01d6091c05a85e283d7061488341b18bee17044a5843b09ee047433382a7239d068e1b489708343276ca39419998020a64935419385fe0c1c11c41678bca085a00ac0150e99015600a8054828f005445640e3802a1ef2067c0150345031600a87c4813f1c9c391815481031abc35a891680b301647db8fc680b300d40188f7e805f053c915853d0abe333a012c5c1054e16a2011cf052495005665c802300b233942ed809f0b82231400a802f098e00cc01285fb0c024d1410e8ce90a3607ac1e78cd5077e3cec1c44059880a00ba011c05919a10056012809f002a008c9a88d20804700540128023010a00940328067006e027ca0680c509ca0b4416c8dcb1b8a35946c882b31b6d008e04f80811f7e027c0128037018a372c16882d71b22008c6d340c589ba515a011c8c70046009401b80e30d060be442387f305620b9c072903f1ab502060118025009b060c45a8126804701641f0809e802b0164012809f002a1a2465a803709ba128c026802305ea020427d8db90306515a011c025013e137434484a30046007c01b804d1822515c2bc81270ea24ca2040c025013e137434484a300b215bc033806505a20bd427d8c111b2a377c6b38ddb084e228a026c1cd28ad008e075803728ae008c0bb817d0102243c0978152802b32d42028cb9009a031400a404da68a016404f8ce519a217045924015806a01640128ce5118a33442ed8015077e33540f58ce8802b005400f9245009a005c01b817702fa02ba062c4ad19b501661fb802f999a027c2e2912d004b00bc0c980250ae603142028388804b009465a8caf018a33a4221819300b211fc24080ce80b3016401280c5079215bc621875d09d1033e65780c519d2110c02c802f0326121422a8147019e3d220a3ccaf018a33a42218ca70a660274012856d1032316424981471611033e6538533013a033c2b581a10e7a348c09d8a9b17c627e418b933a80b300940b380c4805f0094062802f00b2059e26384bf1a650166657802f053a059c2079115102e0094062891900b2342a0b3c02f053a00940628caf0ad637ac69482ad02d2155442b881b1232352a017c2690ab2155c29f8025018a32bc0b3842b013a101401784c71a2500be65780c5085602740c9802f013e1a643a587450ade07ac6218c550cb611fc628416784d215642ab80250926064c29f80c5195e027c34c80cf0e8a15bc0cc81a10e7a34a41568def088602745838c4318aa059c23f84810e3206c4658889e84d3) (ReplayFast.packedGroup 6 0x83c189802f048508ce53583251e21085e4578bfa841f085c189820f005e4d043e1945e841f085c017948f2726083c1c28a8904c6089ea2480d8841f0c4c10b820f268a007c1c2826304a6413416d82b723ca517a017c00706260e1410b8233044e01449a2801f242200f459a83c11cee0b6c2e086bb056e2a24131945f23b240fc013928d27ae012c691802f177d09a68378a53064a2d8a119c313044e0d5c0284227870a07d210bc31306f622520f5c7210e4a05520eccb951c124e2a071d2cd01c5075e003866a836328bc28b8b0e834740843f6901882f730e4492415ba68a2adc14a8a8a82a34d14a2281d109021d4c9a2815b02f6022c0a894e3032617f42c08578832701b411c415182f6020c04480c702b6074424085d70eb64d140d18c810c0623a4a129329047209b4102819302c205420d1c15b0e09064e0e88193020e159c88c41938952149487e417b83a212049a2943b2849056e9a2944682a34d14481943b28561932099cf790062091a097caef09863dfa047c12f011d04769a2801f1202387a073ceeb080a3c7a05bd09d1cb1010e8858262800f001c04e80070082001c02185f90bee08747b99345003e193c05787810b52181c7288a071d4502be0578517239902be54f850b1531018e89284731bb1010e00380410bee17e48968775268a3dcc8af93af07de4922020ce4f1e91001e2fc8007225a3dcc9a287750086457c9d787a300824922021d345000e1dd42fc912d04d219b47b980630ae601042fb85090086007c0bd8189030a118c0c5808d010a0cfc2e586091726011c495831a800f01047b9844700c6010488991a909be134c00340638eea01042fc934529ce481423f806301233a8c74f84451c29018e8968043a75e1e8c924404180860994073823704d60db482c80410bf23dcc3d1800b10563882020c0af012209b4021826b06b60994122806301ce08dc020853f023a17e42fb9345003e519c98c832d06da41647109113001a0d2412e819308d2199c0aa84cd0a0206b405b901304da04cc14981510a2e288c4d48a05128a286a0a8c29304da1b344c08995128a263a099d0250a2e0a72057c04304ca01044838e2109a646a2048c0e70662010ca338f73008609943158e212352039c02182650c563884031934504d60d6c122811d0bf217dc00f8091035a3e4466b8313003e0e5405789850a2e2752057c0af02662f2c83f8b9c8267145c1138a58815f289c28b8ae28123010c132862b1c42444c007800d0082018c05793450122506c2ab8153068e056a057c57303250246021826b01ce08dc2fc85f7268a007c49585a905aa125c9a2801f0bee17e40738237125616a4339867103520244254804300c602bc8778041023a1dd42ab857d07be11a41e480b3069a01ec099850b0a2e2ad42288aa28267384c9b38e2a8167132c4cc850d1429018ea2f8043815e039c0208043010a02342318181031205ec2fc912d023a4d1400f8063002e0cf4090883d0cce305494693e502aa167c7ef85cb0166197c18d80f78a021422031c08d010a4d1400f802708c606240bd92110bf244b411b85f7065a018c07b82bf0b5224ac7b985d281ef03dc1704063823a17e42fb8f910256054483986670999010e2fc912d00e602bc073811d0bee4d149d78d7300862a240478029065a04cc1708063034606c42fc80410bee08740f287cb10da04742dc82b3245e1f1c41f80af1c763b9475384b126d2143420b41b18bf202bc17085f7043a07943e5886d023a16e4159826301ce08dc03893450662007c21a842922ea3b4417a8350834701ac8884133a68a007c3ba90bb0616258c2d4406380d63de2021c0e7046e097c9a293af015e010416a82c7065a0e1c021808f0052018c035cf730f45018e2fc912d015e010408e85f7043a20f47bc8667048e01ac03194da80d74d1400f84a921fa01ac2b482f30dee186a031c1a31df60fdc77640438bf244b49a28d73275e04742fb821d003e014c031806100ce3dcc1f7883d07763de4333857302a604cc15c8f2b0b5214ac30384a90086536c01880db034617240eb41a391de145c20b40438562010a057c0e700824d140578927025f0b4c54440af965a039a037c26f077e11540058017025e01bc2b980ae81cf039c0c9c77504650416230883c81d744cc49040e7808203ac07340439efa3e640218f7a81d717e48968f73034608e2073c265008204742fc877528ce039c2ab80eb22260f5c4b9800f05be0a1c0c9866081d73dcc0f540e79ee646a40f5404181ce46a42549113005200342fc83d723f617dc10e9345003e193c075810509ce01041898237065a0cc40d881d91e7e09941508675042e181c222842d1e660b047b342a1846e4d14974867103521aca10bd1fb04d60d6c2fb9345003e46a42fc839528be09142439113001a19d410b85170eea3dcc2668495053a1b3411389811272265214eca8d14f24b745434227a3fe1b34149881114ba298c51388070fb9085e24393450eea3dcc2668495204a085c1498bcb178a299c1138ae2842f26a4511893914350766132801f054d06c6135835b1cce07943e787a51c92076476d8109058e036c75a404187ae0b7c43c86070362398c76281e50f9e1e949a28f1d0dba38947228139008106c6327829d036207943e787a5042e11143d48de30aa2)) (q (ReplayFast.packedGroup 6 0x72206ec46928e22a1406e930b0361037623483c3153a11f44c681d109520d64550809d1ac60d8c06e8a9b0aae15da1acc3590d6e01021acc6bf0a7e0e1ca0383591e9e0f0c54e8a850eda027490886f3036a06c454d8a7b075609e44b3880901f21ff48b182e086b32a7c1e6898d280e0f1490881b109fa2a141e18a9d0bda11f41b283ab06b207741e78a9514b642bc7d5436587862a7454f85ed070e0f1490881b1280e2a1404e86f506ca29bc7d586c30d9e010434c872e86cb0e1ca309413119a1b4c1b243cf843a0f0c54e809d08fa14440d48522879b501c1e292110ee2277454f81b109fa2a141e18a9d013a3a6c2408a950c66142c2f68a990c6e19fc1d592a31f550f16a038a8507862a7404e8313242206c413c880f10ce0f1454f83cd258e120454a8633216d0f3654f83c5280e2a141e18a9d0626027490881b104f220443ce898d070e15944678a9b152e150ca3380731aea40ec52d89e314f50f1623483c3153a4b1c23e898c878751c418f43bb950a027453d83ab03f24844550431f87760c7c3378a94863f2a1454f876b0eea4d144c681c7013a112c04c83c300c60c4c6f2880922f611cc24d807307762a149a291f504ca091418f43c3878a0eee54280071e9e4d144c681c7013a2a7c6f288110f3a291446e8f731529082e0f7845314f5005609d8a9b013a1cdc55086e91ac600540d88a6f2616348c6108fa504160824383431f931a296c4a98a9480c70f0c03181a9813a3a6c08b83ba80c711a41e6864f063e4d141dd87750afa06a423485c323521e1c504846500c50f361e18a1907750f0e00383bb813a0eec8db824312de2dba1ddc09d04860eea1e0c3dd21a90eee4b78f9d14890eb62de85b921c90e5e22a8396827f1884384406f84be2d0a014c45d0449004674a851b1ca100161dd8005006e2c52002c005048608e42ee8037042600ec0088029027e080c1d6894b102a406c0379248875b084c7d58e90827f001412182390bba084c01d800b043644fc7e54029806e4c62002c03704d60b34002896f0442002ca68913f0016084c01d8fca800b00dc132824504d60d6c109803b00520044006800b01f22eec826931928ce0db416682d91d22001407fd34501fd001606f8005075a04fc87343ad84d2394474786a31d4900165128acd062e385474a8e511d463a3c7528443000a29ca09fc3cd0a9e26bc5a48a41062e1d9c43e8e511d1e3a9409f857e868f0d1c02842138776002c008800d177600dc10983ad268a47ac1e080190a2623fa1e0c243060619d2109c037001600340088bbb07760f04109826b06f222a41e1905a879b153c87a43c3840608e219fd2a306da119a109c3c10776002c008800d209a2eec01d803701f2084c12183030cea4c64132946711a2037c122833f032e1c049e2807d053e2f742a790f5042d0cfe01b83bb00760cfa1c8c391077e1be2109c60304260ed41cf889525d212142014213843242cc109859907860e0493c83791ffe47221e1c60307850f061dd800b002200345dd803b006e065402883c104d60b341e694d121660f0a1e6d13f0a110f0e44a90788783001c12143bb806e2cb21d9cdc904490e869da82248517171c145439f9072090c11c85dd04350d4e16b806c84b309641a94395813a3a421c8c43b01390e3e254927110990e3600383c287171d4c1d943898bda0bca055c469268a034405587f4870710fc751437f8c561864309437b813a3a6a02dc05b181d0da601a8d7e86ab176c1194351a4ba3b021a6c65d0f3e02fa14ec76500e60a741c1434986922abc14a81348693041c8fb4347801e48c21a2c5c104650d0e2e083418bba08ca19fc265013a41ec7a5939d16010cf62e1823280bb01747dc433b806a43a2019c033006239620fdc1fb0f8d0c6e5428aa112722a6a09dc55702750c0e2cb858f046506e60dc8232822f0be433380070606170c415800d23f6003c0fa811704c90c363b5876719410be617c83038b8620ac00691fb046653342cb85d70606479c33a430383ea170c11986670372001c2ec94cd105600348fd82c704ca0d247c7833485f3170ca57418da09a0632031c06308f211ac5028517131d059e0b3892485eb11dc2358c7d0a2e2a9a144c10d12460a22179cc3d21d50ba67fe8f771ff63f8c3c28ff685a339240b58f1a8467180400385fa842f08cc10b4175807250420aad19508da2a9c2378996813f38e43878710808f168c48d400f8eea001c04f800f0b823efc49e400f813e055404f9345001e02d402393b100a1003e003825329ba003c33883db032a0b7412f8f7329c610745808e211e9d05569a2920104ca098c0d481b30ca9027e00782df0b82027c003893c813f003c00386410b8647ec1ed81f529ba1e1c300826505124ba42ec81b904a206bc31582df013e177c32884d90a6d003e003864102aa05d4007801729a2444c028417582ea23441624155800e19049a2801f29ba055414480510366170c8424155800e19048ee83db060a0c1c2e08155056e459416882e904d600dc73b42e984be2bda168c2b70b8223ec1318505059a23cc28440cf8282033c401834285830e441c6838f17990ae611683cc8567348c899837f01ea12dc4a88fd48563025c061920325350a9e3298c3c8543001c257429d8c420272143cf57013909be7ec8e46841f) (q (ReplayFast.packedGroup 6 0x9661278b810a2a294a127c0a9049e145c529424f8a8a093a105c20b0a9a0964140c0a90a2e292212cc20b0a8e093e127824b0276292c28580a8849f2934125c5170151082e12580a883f344c4911417b843a05ea0c1c551227a0d8c961417d9d4608b47334127a02e07e2047c0c1006e023a060c10d02ee0cc40c2910702ee41b406082f9047903060c2817d0af202140bb818304c60304974823d0606097416490f881830614883817d0af21d4c3a88085041641b42348183116a0304093828917810306908831305ae04544438af30181082e1a98177830a329c042817d02ee060c45a8185006e0ccc164904d06e645843a89204824f060c45a8037024e4ca2060cc550182283a0fcce2516b63c6a0f1c6df0151002601382050011077621f8ca283931bf461441b7866206da0c6c7690bdd05ce190817282af1bf412c414d8eda0c32091c035259103b60ab873a81c3078c34740bf8b8219f205ec957216102c655b829f151502a6a3880b1017a082c054838701622e245b080bd052a2cf450f820b0152241446780ec817b2d840588b890eda03849088ad70382048c1d488110f6e2dbc05f80bd16fe14fc2ac8b85091e040452840bd824603849088ad7017a02fc5bf854d0796426c9ca8732824703849088ad7017a2d841ae8b51254a03842b081dd16fd038605e80b101522944070905f0246158c2898b7e824705340e680b10c0624148dc818f190e02147af9399024e089205ec0b1017a2d845c4835b02462dfc1c38b8d14a207145b786210a9645cc9fd412386b6048c5b780bf96c202c45c4921115ae4864408879d017a1cdc05f89be82470d6c070c0bd16c202c45c4876d171a02a452881c50752203c4338b6f0c42038432e40bd816207e45c440b1a68a26fc5b7847901624d144df81991d362d8405e8ad724222e340588b3d268a26fc0cc812320be0d6c04b847f16ee0edc31c8313112a16842d24123a68a26fc04b9211171a1d9c52881c7075220443ce8f8508d2048a058c0bd15ae48445b78775016212245bf94cb07960e1476640bd96c2057405e8b8d16de093c0c681c914a106362a8934502ba48343b388e5217a0632127c0bd171a2dbc9a2815d241a2d841b18767137e2cf423c8d98817b2dbc0ae8b61268a26fc906824f05022ddc04c80bd0ac215645bf8b850796114205ecb6105022ddc9a289bf049e05749068775017a47d459e8d750f2e20d46c68bfd170902f61819345137e2d841408b770132071c127815d241a294428680bd17061e643d8829d0cca045c15894d511ce120c5a883cb186a2dfc2a3813b17090ac65b081c7167a06641588e9f084e3a5214ecb61268a26fc0e392bb1e123c3459e8199085a0ac2140d345137e093c0ae920d0eea11fc33792bb167a35d43cc87b10aea14fc2b08c3516a20dd4197859a849f4d144df846f1ee62dda105cb8916c2287c14a8bd1167902c6482835b20be06ac6c582bb016247946a641dd8a2629420e4c0a9268a26fc0cc8641171a2d8456b809d039217a406c41c9a68a19044df836308f207245a8836d04a206ac91d8ed9226a0ad4a6941c980f624bc37587af0f6a1ff43cd926524c102a65c68b6115ae0d8c0e087671712072452880a903ba0a5459e91eb013a01cc14e85510c4248d40c641dd83ba07e623b8b6e83bb358c40788670cba18845b741c997122d844df858b16dd02a60548ad6831b2d4451f8b8481532d845c6818d137e2e241b181d116da11dc3108d9b167a02a42409108815306344df8b8916da11dc1b186211b362cf405485510ece07145bb9237170a44dc0399235147e2d420c6cb890b162db2070c5ed015e484484f85130a1a43045c1856302762e145b680dd8c42151478d40af949e17b4528409f870a51da000d471013e263400081b1015e296c06e81ef07862a74070880f10ce27ac54f40e1870a2a140e383c3153a027490b88d306260eec2298faa81bb0f0c54e8635150a11f404e889b0fca1e747f98d74815f02bc00081b1039a0f0c04f809d153a263423e8e9b090a51c454283591542235c96a92e923c20a0453d8205048a094c375835f03f220243fe92332242499454d92430ab601cc0c640af8786027406e8a9c80030f0c04f809d153a263423e8e9b090a51c45428001015e2a5a06eca450be2180c75040af813a0d6455083630a9e0f0c54e847d1ac620448b7807510162194057896b153d02be04e83591542358c404917b06c60f0c54e847d11aa23643a186eb0dce1b9491c863714f6187c2f592d50f7e296c3f0824f232d027e7929471150a0d6455083c3153a027454a863308e251bc0d88363078900568e285272155000600a898d28e22a140e380dd06b22a841e18a9d013a027c0008a9f1e9e3eac2f680af14b6077404b827d06b60d7c10540afa15e121474d409f8626000600a898d07862a74a388a8511a6203c43388110f6e203444680dd06b22a843b288d511b2027454f85ed216e197405787470c6218bc30f813b0dc22a6c34d870f0e1a1f043dd87a100020c6c472848f00f20382000c4a9036200042b18385022a027a00ac01528e22a1200ac3c3153a0d942408a950c66037404e839d03922a7c28590b7153221fc4338813074a0c4c7a78fab24b600521e2c6370bda2a7a1b2c0dd06f507261ac8aa106be0d8c53d81b1022a) (ReplayFast.packedGroup 6 0x5624094710012538c4929345014e3a8c5aa862116c61cdc00a40cb890202240418d7d073204f40458009268a538c49280a7008e0c4c039876d038a2fdc40887b7011e2b445b2818301da2de4124816f06b6233c5b9408f901e219c23484810012538c4929345014e18cc85b80a8808f002424093450c06020c044808f083a163c41591c5090251c400493450c06023c02380e101ca18ac04e8ec7268a31dc3108263070e032a072d095112a168c77c40e18112020c240808f083a163c41593450012180ca388b5f01c2471414d85ed015103869a280090c0625bc053408fa68a002430181d108d2023c9319351035225bc45280a70512188484f8c3c811f4d14004860328e2120407f809d011e225463b85a3054e3be2047cebf001203fc04e8ec908523aea023c4810c223db2004c00900da01c411e800900da4d4403880c7065a06ac036807103be020c10280ef0a121ac4923890a8013090c04480c703a24d1411c85dd001223a41a2808e8013120411c94e30486054484693e70112020c04580c7019203945dd8009008e074404580c9114a51c45809345032e07647d591112492188414a8bdc811f0b8c16f836d01c100ee1738ee306823efc01d808f2762080201dc03b2762023c11e403b8076444c054808f1f7e42a49cd91850e6615dc68781a5034e0ccc8a78aca811f023c9cc83d71d3622d42708a89230a12e4a7383331f9220e2047c3d71f7e01b404743d79f7e0f741eb42e79dc60d0417383db05a63efc1eec2ad21150f6e16983d7855a0f3612180a8878b16bc9b28c8485cf0d041738ee286bb194c05342e79f7e05941698200847719ac11e8657014d0806845823b0151059616982d9059a47ec78781af1d8239c47568ef11cbe388c173802d040205949e540879e1a021c76943419dc6474436b82ad8b860d02145c4d3055a160a10fc21d23a249cc36b8e4100e2446c78782e505f621cc2058eac81d3001407441ffa5a2442432441e780e21c120c9c19300e208e20d5c3a1047905b608382cb05aa01c4131821f03fe0cb4198823d074209fc0d5875502da00f40f3416d916a2a24135826304fe081407791cb039a05b2077c0891e4a0744945871501de178a0ffc10700e207fc730421f895214220ffd20b098e09ba083c21f020e38ea01fc03f0449041e10f84c91dd9008604e810704d6099416a90fd15aa241c0104107879a0f1404e831304d64c64a2f946706da28aca16826505aa4f5c3ea862b20b218640ff826d020e0f5c1ae8237051614221ebcad316b22e045a689b703820f3e0a08364879b0f1410e826b2632099416a862b03fe3dcc00c43c59c4202720adc50b0a2e056c53043c3813a33e21d5ce391b560eaa17cc2f9172e438c17c8bf887770e5c58043b78246451a1d4c17504d50e9e74d835127850e962e094ae86eb253c548434b9bc60d4421e8df285af001c0388051001e0ee205fc5b9209101c62e082330bae176ca66947100e24d14003877518320ccc0d381310af219447c8834b249101c616a826b0b8208cc2ed91fb062a0b5418185c10466175c1318a89299a176c038860306ea479c12e80bf059631ac45a826b090a02244bf846923f6087416b91111ef2536c1d28246817f22d405f92a4874b16e47ff84a90c4a105c28b850d17863264639894519210dd613591fb107901c67b9860306621704a6692e9059608cc2ed82d51e4a09ac13191fb00e213d40d98f47178249221b9c1c70382269a1a3c0331ee90cfe566828f1341034606893bf25a22aaa19ac09d0ba215440d0430b8c8645fa0dad1031e19019e1ca8ec9036a045c75d843f08523b140338ebe836b3b0476482eb087210d476293851d75019e08b85c11d2202745a98e1900ce14bc15094ae81ef0e1c07b4179a68a4ebc1a340f7836a16442c7926d089a05e411b826b04c62a2407b93e482f30c2c399826b04c6163c0da93e504fe2a24226926d0b22484407b86270e160b8400280e5124e244c1d3855d02f103de8e4930101ee0014484430b8bba0cf4012830b046e0cd410189e3294616441c391c8866b20f41858387046e4ed4135826306060cfc9f2430b804a180a17ed17511424172012c025123908368aa9146804b4d1400386652422519c1b98025299a17742e093af043248c468d924501ef0e1c73b402586e60c0c3329345003e1dbc00380f7017e170401282cb0d4e0cd207bd46706e60c0c90886650ede4d142cd8387126a233c5448263041a0b849f28d7315520c2c17e878d01ed0dcea3391fb00a2519c0079211000e4d143af40cf8282033c8de80e286cb01ec0c1435d840e4ba21acd2991d3d0d566da8e8e835f170c1aa40f1835e06940b080f105c10ab61568f0886a706bc948412f95de04bc80f41a38346164a197c297184630dc23789448637098c186c30327c9068e3be81a283f307e46b141a18b9a068483442f9a1f62e6c14989e085630b4c047c08f04d50a76252924a8513425c05442819c3a4a248b3424f80f604fa076c20b2422082c29f80ed049e0a2486f82810a960a748838b8a853b053c0e6919107963a52140c24f05010a261278289170215045c342898a9615145bd4259822a0e143a440eda68a093c07682590a96430212cd345213d03b6054824f28e24d1412c854b01da2df45248b590032439c31a862117a5))))) (q (q (q (ReplayFast.packedGroup 6 0x53c74986531cae213c3e5886d18c201aa017c035005d056601a814f1db63a4c0ac8ed7013a056c766842901e23b420adc14f02b23b5c76d80351db23a4c3298e57045a00240ba9385030a3b7471c84c90db200c415c85870789056676d80351d26053c0ac8ecd013a10b4035c06b1da10566749840d1db500d60a780351d2609ac8fd8ecd15123b6c1818e570012027421f84291dae3b442979397124e45a41508ed51c7214641bb8edc806b053c0048603022e3b3401a8eb9046e3b6c74984852332027497483cb087e10a4131908f1dae3b442ab87d4806b395c0a78603043a045c766803506260e9476e83370f9e20740ac85db04663b6c0a782ef23623b420acc14f022e07f20a7c14f1d9a1004769414f9db63b4c0a791fb223e3b4a0a7ce1b087a0274749413d804a0ce2095d48f02cd041608b83031d463a5422184291c2a436c74c4103870a07340a7855b0206063c08a92f482070e140c8818f23261cd418740ed838223940fc836308620f8a05fc4a90c4901ae06a904a805f0f2479b402b805e03b4015866b03ae4d146d2807f04d61b5c58c875e805f040c035866b005e02fc0eb818502ee4222081c0ed06820f24335810500e2040c74d808d013a01fc04281d7268a083c02884330bba012c4848218820b00ac0ae80ed1d36369403f8263013a2c6410f80ed06824ad41e490bf017e00ac7fc82e9120e3f9a076c66b005603b40ac81d7268a3a6c0958071001e0412095c02b0cd607d403f8da506f600ac335812b04c604f458c830c827b075c01580ed02b2295409e415983a64a5209ec02b05c603b601580ed04d504ae771812b18f503b60768185268a00dc015941081db3c2405fc37b03ae03b41a0843f1e1901ae135802b9cbe19ac09e81031c46075c09583ad0682365c3e7806b01da02fc0b48f0f099e00aa035c13d1c4604ac1a0866b02060eb46cb87cb10da01ac32790e118c2436409e8539210104f6035813d036a0dea09ec1590cd502fe17386ed068201ac3278fad1eee3ec42bd8e4a80d704f412f80bf00d64d143278f0d1c823a14173887b0c1a0f2401a82fd23c505668fd8ee2827b02fc035866b0c9e388c081812b005a0eb41a082e703d23ec43e5886d18c20bb47d340bf80d63ddc17383c9027a14e413280bf1d3504f60358f7705ce3fec9a2825f10f63f041e481d70c9e3fc428f826d0a6237241fa406b86f63c3409e866b268a06249d7815900d620f20acd1fb0cd50546269937a827b397c3358e2308863b8c21881031e1e3bf41ec84bd1e0d04ae095866b02063c3a095c3c91c4604ac221885c825713149d6410586a20c22081c26b059e3a6c0388a83000e003c03f934505ae0ee40b28351130606548e340bfa1920a1a043c6eb12ed016e02d80092311016e00480cd1e4a002401d9345013a11dc05f80a7010e016c20940bfa68a00ec04e846b08ee51c47928bb7184502e61c389470ea9026e497809c810f064c11e405ba6a247ec342403b81e600240438ee3068200ec931912d26a247ec25485ab1c821bb472f8f0f1e1607a436c805b0f9a3c1c431828a810f00241bd80870012026c939807123a1026e0048e5f066e1f2c3f481b5010e0f249a280b91d36022404d83a50cad026e1e480a7054a0f2c11c826d0eb21354082408980e205fa043c009019a00247878089011613140418e5f006a3c340438e9b013a228404d8f07017e39041668ead18ae040c9b4851909e60c2c20f81250606249411d40bf89de21ca04dc00901063a6c04e81b5114214a4792841a810f3c3478785bf006a3b4c04381ed0f9a218c4388f07013612a426894571c81026e2df803503da1f3443188711e0e1f2c436809b1dfa1f3c40e83691ed2160c78485891a5602fc181918e81ff13bc6c940f380120332078c397044903be74f83831d2903960008101036103865dc865c8197188400040c784720d0c121401b9e3e389c78087911cc900560be8f1e801300242408a7503a2002424080151baa073c08b83ec802b005400d8242802b4d143018014811f17b42f880a8802b023c00d801528e2120406388950b4642aa063d34511fe08c4125408f802a51c49a280c70196428c04740cb8012006c06584811d8e0ffc75e94e30445032e08b87e2818f006c1ca408f9d22006e00d806d0012443a023c0170256178a00dc01b001209aa00dc2d305aa006a00ad1eb0013074406393510012032c3a991b301c10026004801501164d14a3882910902031c896858f21b6011c931873726a2023c04480830b3a0274199801b0d020b4c1f282c92736098c82193e502b203941ac85470aa2056c64f40e5814e03b41c480a88197031c896858d008e0024a38935101123e34909830104be0e6407891650665031e0448083018e0e642408d7d011e0892063c009268a51c40238481035a032c16982c904c60ccc063875b01c9031e004804728e2023c0e880c7019605842408333059202248b280f2819703840d680cb01de0024023808f28e2120419986b105aa0b2c35c826301fe03ce079822481ff30947c640ef801251c4023848101c21d6c9a2833305aa0b2c13180e59bf20c42070c0470012006a065d345002a51c4004801902da011a047c0091a09005600493450c0642ac0238313001212049a294e3124a029c045801501962894523808f04f1) (ReplayFast.packedGroup 6 0x3a2c0ed8f0280d70274189806b10d2397421180e3049a020c7e040e38b5a194c3ef87db0fb21e0c3f3886b05460a943118d3b00122c5c20a814306c901ae2d68653062600c46c9910d0f8e1f2c00487d90fd20a940358d2d1d0501ae01886530846182c3d4888b0ece20343fb8d3b293e31f45f5819f26410176176805d1c9216b47168e310c1a454c126406195da2bfc51b86c71655017e02181a1013a000c1ad80730626017c29f838707120db419682f90542037c0e582c1027e050408f818301c62e9c04b819080bf010c14882ed00e60e1c04e8389066a0bcc3b181a106b60db417c80df0db225a2021c38d0007000c8fd800300e23dac02f82d304be0a2c3c382c71ef204cc123911129b630ec06d87c70f9e1f3441f87a510c6041c486850d0a2e010c9b493611a463c5c88c91be80bf000c02f825f054e1e8c47d8f7306f20b9a001c05f013a018403582d30006089417680391732498c896810b09a616ac0198e5b07fe38f407f8ef2806730f478f400380be0274030837300d60b4c001803300ba3ebc06a80f080670b4c001806b054e101471d926300721a5c26980328007097c02f8061000601aa019d1332215000e47d8dc9013a03bc7f68033016e05fc07381e9072e30f43e384050fb21f4c73f80031cdd03be04e82ed00722e64931912d09a616ac077812f026e1b64054412f9b2613bc7438eff28fe39ca077cf23187a3a347348e7903f6364a030c05f00d60b4c12f892504de1e9c0528225045a00e45cc8f21124a005404e82a705da0fdc61e8061045a05ec17282fb15d6394a02fc12f238a3944097805f01de01ac16980391732498c2698e331b2608a4752412fa3f6492472882d300d638cc0388ea31d2a3a948528435085204bc74d40ef9ca201ac169825f054e03bc0ca83f71d4a38cc03088730f8e034c1058151045313bc74e420b924a05ec17282fb06a90656169806b01de33e47518e95275a238c9248429025f0e5c74c40ef80e24e148e2406b85a6097c0ca806b01de0bb472882d5025e5244751412f845206c474f8ea31c6600c48a387c7222a04bc38685492012183c815412fa28e1f2c43693b30c52401a077ce51025e082c30b807109e203bc7a4420b9d3e04bc13a8ea280d70654169825f06b2082c16a8e5104523a947518e7b1c661c34018806a86b33a7c0cac09d06ee0b540ca82ed06b247ec17980a90db23c721acd1fb06b1065616a8377013a0b4c12f82a709e206541ac8e7529a214244a68d22832b13c456a8ad3032a06fc189836d06f21afc5a68b59079e2e021bbc09d04160ddc0388015087e10b490582ed080630f21bbc379013a082c12f82d306ee0bb48fd8015187a10b4201c22d1cb90dde04e820b020e13c400c830b24021dd4916437386ee11ac23c8f7303a1002600483728803002442843a980120ea21fcc00928210cfe004833e85f3002417c43a780120e9a1fbc00911090cd6004833487eb0024a3a42b180120ac200fc01f08b50e7e004839e82eb00240ba43ef8012450a059c00901650fb60048f5e8103007c0404155801205521f2c01f0965037e00480de87c700244f9415f8012057a1f0c0091749012e004804a834300240d043df80122e2a1a7c009069d0f7600486b287b7002432f43d7803e141a1e2c0091fad0ee600f8d9c875b007c36240bd801202f21ccc00917810e2600485d087070024929437d8012132a1bdc00923fd0dde004919e86d300248f64343801221da184c00906110b0e00482c28683007c25a43398012259219bc00910f50c460049244861f002450f430d80123f6a185c00913990c06004866285df00241be42ed801253fa0a5c01f02950ba6004889285cf002441c41cb8012072a16bc00928d10ae600493c4854f00249d742a180124f0a14ac01f0c290a4600490f2851700246b94287803e1c5213cc009132109260048996847700244e24027803e009a119c009137108c600489aa844700244d6421f8012267210cc0091361083600489e0840300244ef41ff801226ba0fec009131107e600f85a883eb00244e841ed8012267a0f3c00913ad077e00489c883af00244e341d1801226d20e7c009139506d6004898e835700244f341a98012266a0cac009136d064e0048a0e832300244f7418f8012260a0c2c009139d05f6004898482df00244ea416d8012264a0b4c009130d059e004899882cb00244e0415b8012288a0acc00913b1053e00489a681e700244c040d180122882066c00913a502ae004898a811700244f8408380121212036c009132900ee00489ec803f007c004c009019a022c01d406b841a24ca02dc69f134900ee00492c70012461400484b900120334041803b03a201ac004817f007244b49cd92630b2a134c16380d0807703cc0358083015600ec0a7806d00b5053e00480cd270a05fa02dc06b0626016c9a28c97038a053457a80a70666143415a8b031c6a07bc56f88490be646ea01dc03b01e64d1404180ab224e11ac7928c2281e700ec079847708e23c9460940f3807611dc23881b1010602ac1b18f25189502ae88f803a8107079c035c0f3015601ac0ef81d10012481c3a89255010618540ff40e581ca3d22055c06b03a200242db89b303a202ac01d406b8442074401d8239015500d66188ba6805f3b6c01a8ed90b5a00bc76681591c36)) (q (ReplayFast.packedGroup 6 0x3b636d8ebe81d303541ff8ebc81c70e540288ebb1d9211a421c842305d63b1475f938507b20bb419b8ecb1d8605740c48e37005e1c3c6068e5480a33b240288ec51caa09d402884bf1d8901460718051066e3afc214839481c70f2407140518792395475d8e3700a203a40ee8ec481d3395475d80e91d96429421484351d7e3b046058b0081d33aec0338395085210d475f80f11d81014672a805100ce3b2c75d8e3709a2429413a8429086a3b1475f83bb1d8101460288ec71d222494120835c81c71f8c1ca40af8c063e74057900e81bb018c02840afa58a02ba05ec36d017903162a380ec8163023408940a385ae0dd2033c07100cd02662e080f68117171437d40558b6a0152032c039071d016e15583b880b302c40b640578c422a3a012c02500b604ec02b8a8d151e1dd4244866f150e5054516831f027a47d4549894514b10096055830300b604ec02b8a8f000e290c18f8479005611fc08b810508320a3c0128e21001e5064691805880b704d42888a9080af015c02d915f01be28b400080651526158409d8a8d00ae016c8af80df145a00040328a930a8e15e40d383671522507c1a286be80b7015c09d8a8d0ee22a4c02d80df145a0004032c0ab0c0a093c52c92d514f1016e3b88a930ac60374000405782762a3454380570ee22a4c548800106d61b647c54057950e02ac04c847502762a348af8a2d00b62a4c37480570001016e3278a1d0ac2469a008d1ab002100ee54480e88027022c02d9341291e004c1318a89007601947a2822680cb022c03283b2807700ec00980650116016c0518332817b1dcc4b081f8814709ac544826326821ddc421832b0c7a0e2ca2482cb05760af42e3811c8117022c0098a8904d60c44181803b00e2004c131826b27ca026e7ac8058811700ec009860304c64a3ca2f817700e20c0c52a93e480cb004c8cc801304d647ec01d801304d60b9c131948f02ea0ccc9c98e8127c900ee012803b051e02a40098297014e0ebc28b91c68077004c8cc803b0152145c184403b804a0a3401d808b0a2e02aa01dc0132331009694e8025124a026c032816f042a00ea012c06502de4a74009805b01360ebc0eb8323004a079c11085dd1d920d1482b409b80b64a74009919904c62a24135809b00e20c0c8fd825d01464a141a783ed14a9028e038826b1512446c73b83570621026e3ba948f124a0364095904512ea4e4c1534065a53a0a64009919900ca2962043c2a704d501960328dc9010e4a7400991990332143c69180bc80cb004c8cc929d0532019449280870332143c05e86d502623e9471a90ed063628aa043c0132332016c3ba8837253a24940cc8299171e0c7402d8013066600bc76480671d9604f438783e280b7004c8cc82e68027004c04d80a30282016c11881bf06f20e1c59980ff013a28f41b2405b86f2026c051808700b60a4c1c383e28147004c1bc83850215026e1bc801306da03ba043c37902821bac02d81bf002602a43b18297014e025c1498a431ee62d5c31c81471682021c3d7809a810f02a43b187fd018a35c436082a9096e038a02dc01306f20b9c7b981d1014618e4174815f070a042c1b680ef02820e1c07f86eb04320704054876b06b6063c161837b028e204440482231b1e0314287811b0d7a038c7218dc90bba1aaa009c379061a0e141b683870026016c14c8adb07c62e5c7b98ba1013211cc0df809d00f6468c497405b80260e1c1b68385061a0d6c0f681d703ce08ec0b78323227a2044405880710ca021c39d805b1ee604ec0e781f50fba027202dc16f0077142c0c24013870e0db41c2828d051e0f8c19f820101161d8c375814100760ce4360828f051a0c347b981ab051a0f84009806480770e14146833f06da0a3c1008141070e0f8c375808b0ec60c341ad83e100ca016c1858f73027606ac01d80a3028a056461082c7096d016e3b1805a818b1bac1c987fd018a09c493a410b958e2b34149821e81ff2d8c59f829302c903be5a48b31052607fa071c10f046502e61fc826a815b000c0ba406b86ae0fe2032c0ab051e296202fc05f050210f4775405f850210dc8b3405d880a30f428d404584fe242a019c6b70a12484401940438676048c1a340338006098c02182a70d5e1ad4038800300ca078402287210e4a07ac1a086d504aa00cc02cc00323320cca022c06500860b2c35786b500e2000c02c928d2332011411e88ec80b31dc43984045984a02e419940438d6e0b2c35786b50006011449d8157035a0f5c417801e80672a241318afd0479000e1c2825f000600cc02191fb047a42ac196924a808700cc8e282d30066000c1538071249208747b580591ca207a43e7881d19f2238c1df8e951d4646b474c4033870e0de4019403581060bd47714033806a00cc001825f054e0cb41c6839923c2010c02e823c80870e341cc91e107e6020c41e40358066000c12f82a700e60db4196838d006a08f4021805da496020c1fe404380ba08f201ac38d046e00d48f083f4806b037c04e831300be0a8419a81a107120a4417c80430ec614540a092351912060c09d8035065e064202fc283050a06cc3ad87a30a0901768f083a0808706841c4813f05f100ce1bc91fb00860fdc02982ed013a000c10e82d304be0d6c039805f04da478405681ef04060174019806b1cce16cc6c987c70fb2) (q (ReplayFast.packedGroup 6 0x158c1f2934b26160fa4041401f8b16000200cc257004d00360458814800f003400380ad0802519a003c007015e484400c838707510066a38801f015a1dc4908838705c21cb4012801928ce49ec14591ee804b4844056800d0ab20e1c8c3844d05c203d43b8872d0dde03aca3382a71f95007e0068559015a43f407a838705c1001e1f880ad0d6a0f4c00f86b5001a1c84020809b070202b43b89211010606e404081eb01ca142436a8341004a41ec15386450486001a012d211015a0034072853f025a01f438082b907060404012829f0eda42f40e48216803f1ad40068041070202b4041808103d6142471b86d5029a2252006c3870e6602bc1c392a50ee21cc4399801f015a4844006940d06221ab2006c771070e0ec495287310aca1ccc00f80ad2422032413387d5251a003493884f700b503263b883870e621bc4952801f2911016e07283aa803f038c1c380ad00821dc490887330e621bc435a801f025e04c414580c905b647bc108805a8263099c097c3870e661ad43b8873125521024071921104d6094c377828b06220b6c8f78c2525b1038e1c38733006609aa06ec5f3011d02b635b85610d7d001e0a58006808353cc2b080ad008102be0199466815b0e1c90880ad015e0ea417e40af870e1dc439686f1093e1f5441d40ad815e53ca054cbdd21a61ce204fc6dd2045025e045901a811b484404693c7012e027c0ad80ad188211f405486e30a2601cc6468c690ac60242054c0ad02b611f41898321062e02a45f980dd18fe42bc5e58635298616942f492ca81bb02b40ad847d038614348a68c990f2e496c7d2917b03ee2f2a04fc517012f023490880dd035211f474d8083011a484406e81a908fa4f1c5498ac5013e0c4c134831914ee42bc534809727d609f204fc08d242203740d4847d0002022c9e38a93038e2b142f6867f0c6a14442858a6915662aec8f0856302761f540d1408da78e05649088131026e04bc1c281cd0ac6027c8af92ab011a038a097d211025e057c14f81a90a2a064a0afc0dd0a2a053a0acd2111526145c09741579d36101c74d88e3035e0fea047c08f014d02be13093850e4a1c840bf85c10371001e00380ae80c3001c0304035800e00d20aac00707490026003800882a7001c1d34151800e0fd20a7c0070eb1029e00380a6829b001c3954059800e01620a5c007073d0526003814c828f001c1f74145800e0d220a1c007295d05060039170827f001c0aa413d800e068209bc00707bd04d600388e88267001c5af4131800e0e22097c00706d100660038018825b001c0cb412b800e0c3a094c0070601048e00394008243001c150411f800e2bd208ec00726fd046e00382488227001c106410f800e2992085c00703210416003814e81ff001c5e340d1800e0342066c007019903ee0038c9481ef001c5704083800e020a074c007176103760038ac281ab001c5e440ad800e328204dc7290ab24872045cea30116026c05680d91c2902b621e8e9b086202b474c80d51d2d02b61ff80ac81b34e1403f40ad9d42026e08b8e9b087a47ec70a408b8116045c74d843d087247ec7a1408b812200e455c807f80c600e41ea882b01de000c2c7859102ea158c68384bb039a457c27583dd02a6497c3a9814b07d20d4a031d01112de0f3202bc1cd25cd00ae00380571525003e301800780560364031808b04d6003c003910b2156022c13580070bc20b1c096406381ee00ae01580ad0116001c031811700fe369407f842480c7022c01580ad1c4100ae056808b0c9e02747518e991ca2182c3e491e2801f003c23f802b01ba538c0318314805700b404580ad001e388408b802b045e022c0748e668057022c056800f1c42045c8f8800703c5003e0568007001e24dc41e80ad000e003c22f87750aea0ed4015808b00c64e6c04d8a28801f02b4045800701ba19ac0078013084902b67b9808b14e9026e015808b000e0b0c1a5846f064e291a04ac0950185022e082809b011602b4333866501f601c409e847f0006098c8cc82e102160a9c3d180070666348c284410b800e0bc419982ff0cc1041607780fa813703ec0458071015a47ec3338665000e026c001847f2332457ca0c80ef05160ccc69183e6813703ec001808b01f601c4181800704c64f94077809a815b02b404580070a7248c46e4800b222620f2056d18501f6000c07d808b000e1dd42be81a5034e0c0c199914f04c645749f2408b8cd603ec04580032331022e07d8003011604f41128f3708fe001c19980ad0eea0b2415a84ab039a1d241ed9107056609da056cfd51fb9022e003810501f60ccc01c8ab9000602b406082e1056a20ac2c7808b010a47649f44105815a03ec001929681174a3c0a480c1027a001c19982b70252022c83240ad815a03ee00380fb020a00b41078178820b03ec07b91c481ff2c6400940fb800e03ec8fd896f23f600e400380a91572404207dc013001e03de00380fb002503be060803705a60fe2076cfef12160afc35882e081d3384c2188e5c800f001c337838d047a538c85540e38ea60482028c26d049900b67648e5501c63b040288ebb022e25bc0288ebb005a386401c8ab901de3b1c76586d9079900b60778ec70b72038c760802d28061f1c3e787cb222a1e4c43680e901d903be0718ec100a2045c75d40e980a23aec07180e91d81) (ReplayFast.packedGroup 6 0x13b49be800b25d204d416280470a1100ee021800b004e08e4103803b0d16170483081f88077009c1718027001608e4102803a8087007c00588d104860b24165800b06de4df487e8fed076e1f3443185c7047a009c13180450ce63cdc4258f6901cd002e0058013001e471200bc2fb00b5002e005833105920b2c1898007007e17a40a8815719f2005c234814f1bee18d41e2867e802f002c16582c909e213b401f8303065a009c0ab9249119e048c27c85710aae1984131400b8016009c00b803d8056007c17183570441005e005839b0486009c17185c104721774005803d0086005c1de826280870c1c1828295075a021412d400b8016009c043803a8017002c013802b05c5002e063824304721774021821b0016009c05c4043804e0b8c11c82090075005e10d80bd002e526a013c2cd059e009a015c01f12de26cc0a0402780f2000c03c804306b6097c1bc8387070a009c10e808f04421e9c924402780e6007c049828b0156009c23c80a10106478400381211d4600ac0a48d98814308e412180a102a502ae7ce80ab016b020c8f081508157217421a835081270f0c28d4043812a010c0f287cd0ff6024c055807904be0de409088fb23c2020c41e40ab805a04e471d40a1840604d439f4079858e01e204fc0dd0255025674a808f845600b203cc079011e023203cc08f1ed6010c0f487cf0f9a1e943fd8093013a1f8c70e8e3b020e01e2049c01f04723e748068f7f013e408c444832924924074172829c811f0874007896e811b010c7b581e90f9e2074083851b024e388402f839722221fac4b6405f80be459a03cc13907a2009a03ac21d009208ac14c829b28be09ac1b69467015d01b6189946728be02ba004c3a30cf6002202dc925003f092c04794710251001e036800714b2001c28b8ba8800f016c03c839d000e024c0468027024229a40e3801f144e07342b1811504b202840008a6300ea29fc310854506be49ba00fc05b004e01e4003815d003d024e02d8a66811b144439d405b80b6001c28b8bca80b701e4049805b0b16025202dc05b011a01e4049829f038a145c5718563022a0e145d980570c42435c03a405b8156145c02d40ab80f2024c2c58baf011a04ec04980790b160aba02dc07901260a7c0e2839d00b64a745718bc5070a1d246b0810d01822ecc11f810308f618842f481d91ec1024e0b780930a2a1cea049c16f064a01e40558bf71016219404980b503da03140ef40b580f207342b18259022a07d40ef80a10a8a18844758074815705bc192839d038a01e404e8621015604f40e6856304b204540fa80a10a8a1ba48618074815701e404e862102de0c942a888ab0dd2024e2878092812b145c5d94093830a04ec0fa408d8a261cea03cc10f0a2e03fa03acb9d0a2e295a036c05b23064a7202dc05b043a01b400980ff000e01d42f893c70155016e00385f5043a01e42f980130a2e043c0138a2700b601d203cc21d278e01b203acbb30a2e0002036d29d0026012403a81c700da0574046876702ae11a403c80e9000217c4190817303aa3a847b086e303de024c02c85130c3e2114942407980da004c0458e951d460f2c21f873b0ac63a7a036c00700ea0124009806d00f20352036d29d002617c47508059009201d40e3847d253a004c0038095176a06c46b18915122217c41b180e100da20343eb801f1d2a0c8411a4095a53a01d423e80070092004c751862115ca01ec371832114d1007e534801f144d01e6074808b01ee358c1b1807b0aa2204405a916e80eb004c0ef80cd000e40c40f3406d8be211f40e3876d1ac60d8c30f861d0a9e2044405863722de1edc3ce88650e8618c403a8079012a030c38c819b0d3a01b40b8408f811e003c75040b59d4610d474a40b3952228e4562863b150102be082811301a2414408540ad80e2055202cc5c30286170c08e833d015e0ab405685e902a24ba47c88f47016601640dd850d186631cc46f80fa80b3145c2858058815f4ec40578071036e003a057c5c3028502b608b8156815705bc571805b1795026e288851712190206128811e80db03f48bb405b88ee18841a64049801e04cc0a38ea0808306fc0de8027800e06a404081d30ef215f400381a90102530423480070352059c000811b0c421d9402d804900da009c07992370d2606d444e88670bda196431a804102f90206000811b0c42016c024806d004e03cc0558363018a48dc09080410369016e024806d004e03cc2a4805a809302042349185000e06a401380f3009204840558d6310162194404917b10221edc40687f706c6037c08d876502fa18d404d81fd0dfe0db41b88c6b048a05a4154827b0336067c00086210aa21c740b8871b0d3203e43a082e306260bda04dc0070352009c0798049024202ac6b1880b10ca0d8c08d895f0001020608d8007035201240be802701e6026c05583630101026e08d8379033a059c63a818f031a07c40b440818196366a024c04900b7001c0d440498102009c07980010aa2046c310805b0eca2e7c122809b0276155c0b6804923c206d404183c08137009c07983610aa2046c6e9889f10661d943108b9f048a09e48da8448810328fc0fe405b804e03cc08d8001027e18842a880418c9602d408d8765004e03cc8f0923b048a2e7c0fe402782ce0e142888279022a0df4012c18b039a)))) (q (q (ReplayFast.packedGroup 5 0x6e005897d1d1e471433c808b036238cc6de84c914050066000801e802f17740a04013a3564eb2008c107275a3a52000c0010472004c005801100320b6a008c0010486016411c801300160e141bc825f0046005c16c834300220bf405a92488027006c0008013047201640aa801100be302c710401b8026000411c85dd068a004c02c8273000220f4041802d00160b7416f801100ee049c71081870ae61164924911114da0584109844302323bb425486dd11dd004604e821d0021006601b806a802f000400582df0002031a009c24300030ac400580011d6a087400b85bf0026392406d84c7225e039c28b807111e23c8a00bc00100263baa000c00101de2cb4000c013002e008400c807105aa00bc01980010036009c10e83cb00ba020c0788455078d009e10e8e4f0a35008600b80130036006403882d51dd200bc01980211dce3a54329809d04c62a2411e8013066200d4014803f044a020409280b1050e172a010c013043a005c00c8e3b05aa00bc0058ea70b7200ea00dc0170026022400cc00b0031000621f87130002145c634401980060b8200bc26b0026087416a808d0026008474a4013802603bc596801380b2087400580131e3e3ad472485b3190a1f34431801b002e4e1416a802f1e360b4400c401b843a01640098f1f190a1f34431826b05aa005a009c059047a002c2dc80131c8e006c00180271db200e401e8f18803708744b887cd10c61f3c3d287c701a609ac02c8e2700163acc06d8ea119c216e41ad82d51e420fac25e84c90cf236f478c8f1301ae1aa45f783d902c6010400d80bb019d004e10e85b900b208f4005801300060b84013802f007200f47588e4502ea256c0ae80be802708744b887cd10c61f3c3d28059047a07bc19683310626002c135835b05aa004c021865328be519c132836d00c20914057807b0b0a1b6475b8e4b01b6026a021c00b1c663a3c9e08ea48073098c17085c500720bb48fe806f1a0e03b201ec21d12e21f2c436800b0e2644a471f8eab007705ac00c4027a70a53bc17040198986189200bc00b1e463c7c72493c11d69004e0058e2b1c224f0470b400b8016016400c80270032002c02c82c90596005c00f897d145601fc009822d04de2344439937d09de3c4a013c96f003d0066005803b24c6002c02c823d04860bec013803b00320b2c16484eb26fa015c0ba401984c62a2401c83a90096060400c8dc715f900ee1358027801601642e7401985760062005c027001608740074027804e002c01d821d124a4604112403b843a25bc11085dd007a2a24135814106220b8a005c01f00760b2c0058043046e0cb416488d126fa) (ReplayFast.packedGroup 4 0x240f780170ca601b403d8060802b00bc1328a2b002a091402a802080030004052404184da2f6200ec26d02a1001e00e8006807f000405b403d80021a1a01dd099000d00e69748006806f2344003403584da0482019c0011f7500c60008f78805f000469f402d84fe001a015c0011f8d00a60008f70804f00047e7402180023f0a00fc0011ca1006e0008fc4803300047e840178002399200ac0011e59004e32580068023080c003400d80021a1c16f82a90165002e0008e668013384c000c001003e002400680590002002c0478221012a3a8c00b81f3002610a416e82df0f8e0e143ec801104be0a9c1a183112462401c346805300a1004675184431c290036004800100560024000800b05ba003404e808f070e0de405382890c420bba006c06300130c4c00582b100320034004806705c1002600482b1013a002c116801504de3acc61e85b90062036c8a387cf0f4a0034135826305c20044112939d02fd00460ba88bf12b50036004800306f20994122807480133a8c2dc800b0562002413582e100e23a3c719803101b6451c3e787a5238a05d406c815d00ca0422004c2b11d4616e400c831300020d6c00182d506da0e141bc87c904ca01248a3824500121f1c3e6880901a6218c3fe801b00b200440068097012241642b9862706fd)) (q (ReplayFast.packedGroup 3 0x3e416682d306da0de489f80230036091436e80a3042e02a487a8700800f1754001c007015a001c0048237001604d402c81b7065a007c018800305c2007401b803900764df402382c480130b8c0038239029a02640db838506da0022005c007015a001c132826b00b24c641c2836d070e002411b8021062600a40158019002a3a8a004c00700b208e4008801b00321b740064007847a0004a7182430082004c003832d2496049401f800904be498c01283f68013007c000823d04860cb49258245008200dc005833104d60d6c004809c80230b7c01e8107028a00d4276801126f9008604e90591c410026196945f047a) (q (ReplayFast.packedGroup 2 0xac41214001800e000402c8030800f001c00580090bce04940278003000a0b34169836d004644fc034825f29ee354401681610486016401985730721002e16c80028013001c00180190012009c26085e7024a013c00282cd05a60db41bc913f0046006c0348d51022201f2004c0190006001c0c3853f024a) (ReplayFast.packedGroup 1 0x30002003c00b40038002007ca38809e800300049088003000a519c1c383f88003001c02c800100060014018826b151201341fc40078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30827 : (runProg 6 (evenMask 217) (s30827,get4 s30827 0) p30827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30827 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R (R Z7288 u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z941,Z4877,Z941,Z941⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5677 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6667 u118 118),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z275,Z3842,Z7649,Z275⟩,⟨Z1168,(R (R Z5000 u76 76) u124 124),Z1168,Z1168⟩,⟨(R u112 Z2065 112),Z5840,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2930 49),(R (R Z6784 u4 4) u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨Z1375,(R Z5146 u124 124),Z1375,Z1375⟩,⟨(R (R Z2237 u108 108) u111 111),Z6078,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3175,(R (R Z6860 u4 4) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z712,(R Z4733 u76 76),Z712,Z712⟩,⟨(R u86 Z1541 86),Z5297,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2510 49),(R Z6379 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7091 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z7529 u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z972,Z4902,Z972,Z972⟩,⟨Z1925,Z5727,Z1925,Z1925⟩,⟨Z2767,(R (R Z6723 u4 4) u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z318 15),Z3879,Z7701,(R u15 Z318 15)⟩,⟨(R Z1203 u22 22),(R (R Z5028 u76 76) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2131,(R Z5872 u124 124),Z2131,Z2131⟩,⟨Z2986,(R (R (R Z6803 u4 4) u68 68) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z4350,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨Z2316,Z6131,Z2316,Z2316⟩,⟨Z3209,(R (R Z6882 u4 4) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z739 15),Z4757,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1624,Z5456,Z1624,Z1624⟩,⟨(R u113 Z2535 113),(R Z6442 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7135 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3701,(R Z7576 u118 118),(R u1 Z102 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4925 u76 76),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1942,(R Z5752 u124 124),Z1942,Z1942⟩,⟨(R u127 Z2841 127),(R (R Z6741 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,Z4040,Z7753,Z377⟩,⟨Z1277,(R (R Z5054 u76 76) u124 124),Z1277,Z1277⟩,⟨(R u44 Z2148 44),(R (R Z5978 u4 4) u68 68),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3024 63),(R (R Z6822 u4 4) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4520 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨Z2353,(R (R Z6178 u82 82) u88 88),Z2353,Z2353⟩,⟨(R u63 Z3237 63),(R Z6953 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4783,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6526 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R Z7195 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,Z7614,(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4960 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2025 u111 111),(R (R Z5809 u102 102) u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2884,(R (R (R Z6758 u4 4) u68 68) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R Z7828 u118 118),(R u1 Z424 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5099,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2180,(R (R Z6017 u4 4) u68 68),Z2180,Z2180⟩,⟨Z3093,(R (R Z6840 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨Z677,(R Z4610 u102 102),Z677,Z677⟩,⟨Z1510,(R Z5266 u124 124),Z1510,Z1510⟩,⟨(R u112 Z2386 112),Z6302,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7009,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4846,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5619 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2633 113),(R Z6595 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R (R Z7236 u82 82) u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7410 u88 88),(R u1 Z18 1)⟩,⟨Z951,Z4884,Z951,Z951⟩,⟨Z1873,Z5692,Z1873,Z1873⟩,⟨(R u49 Z2701 49),Z6698,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3854,Z7669,(R u86 Z285 86)⟩,⟨(R Z1180 u88 88),(R Z5005 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,(R Z5850 u124 124),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R (R Z6790 u4 4) u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4322,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1388,(R Z5159 u102 102),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3188,(R (R Z6865 u4 4) u68 68),Z3188,Z3188⟩⟩,⟨⟨Z717,(R Z4739 u76 76),Z717,Z717⟩,⟨(R u86 Z1546 86),(R Z5310 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),(R Z6398 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3345,Z7098,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z7544 u88 88) u118 118),Z35⟩,⟨Z979,(R Z4908 u76 76),Z979,Z979⟩,⟨Z1930,Z5735,Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R (R (R Z6729 u4 4) u68 68) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,Z7715,(R u79 Z334 79)⟩,⟨Z1235,(R (R Z5034 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2136,Z5915,Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R (R Z6809 u4 4) u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4364 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),(R Z5185 u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨Z3222,Z6898,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),(R Z4766 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1630,(R Z5462 u124 124),Z1630,Z1630⟩,⟨(R u113 Z2540 113),Z6470,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7148,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7596,(R u65 Z127 65)⟩,⟨(R Z1044 u22 22),(R Z4930 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1950,(R (R Z5794 u102 102) u124 124),Z1950,Z1950⟩,⟨(R u127 Z2850 127),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z394,(R Z4062 u76 76),Z7765,Z394⟩,⟨(R u90 Z1317 90),Z5060,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2152 44),(R (R Z5987 u4 4) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),(R (R (R Z6827 u4 4) u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4536,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5247,Z1482,Z1482⟩,⟨Z2358,(R Z6202 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6962,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4804 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,Z5507,Z1712,Z1712⟩,⟨Z2594,Z6546,Z2594,Z2594⟩,⟨Z3489,(R (R Z7207 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,Z7620,(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4965 u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2030,(R (R Z5816 u102 102) u124 124),Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z6763 u4 4) u68 68) u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u76 76) u124 124),(R Z7842 u118 118),(R u65 Z440 65)⟩,⟨Z1344,(R Z5118 u102 102),Z1344,Z1344⟩,⟨(R Z2184 u108 108),(R (R (R Z6023 u4 4) u68 68) u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6845 u4 4) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4652,Z689,Z689⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5279 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),Z6318,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),Z7018,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4852,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1809,(R Z5624 u102 102),Z1809,Z1809⟩,⟨Z2647,Z6614,Z2647,Z2647⟩,⟨Z3547,(R Z7253 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7511 u88 88),(R u65 Z22 65)⟩,⟨Z961,Z4889,Z961,Z961⟩,⟨Z1894,(R Z5707 u124 124),Z1894,Z1894⟩,⟨(R u113 Z2738 113),(R (R Z6713 u4 4) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3864,(R Z7676 u118 118),Z300⟩,⟨Z1189,(R (R Z5010 u76 76) u124 124),Z1189,Z1189⟩,⟨Z2108,(R Z5855 u124 124),Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4333 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1393,(R Z5164 u102 102),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6114 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3196,(R (R Z6870 u4 4) u68 68),Z3196,Z3196⟩⟩,⟨⟨Z721,(R Z4744 u76 76),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5436,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6411,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z7104,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R (R Z7562 u88 88) u118 118),(R u1 Z43 1)⟩,⟨Z988,(R Z4914 u76 76),Z988,Z988⟩,⟨Z1934,Z5740,Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R (R Z6733 u4 4) u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3976 u76 76),(R Z7739 u118 118),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R Z5040 u76 76) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2140 44),(R (R Z5957 u4 4) u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3001 90),(R (R Z6814 u4 4) u68 68),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4464 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1431 90),Z5210,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2330,Z6154,Z2330,Z2330⟩,⟨(R Z3227 u118 118),(R Z6907 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4773,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5478 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2544 49),(R Z6486 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7156 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3741,Z7602,(R Z139 u68 68)⟩,⟨(R u86 Z1051 86),(R (R Z4935 u76 76) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2001,(R Z5799 u102 102),Z2001,Z2001⟩,⟨Z2871,(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4078 u76 76),Z7770,(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1324 90),Z5065,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2156,(R (R Z5995 u4 4) u68 68),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R Z6831 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4548 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5256 u124 124),Z1494,Z1494⟩,⟨Z2368,(R Z6218 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z6978,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4808,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1758,Z5591,Z1758,Z1758⟩,⟨(R u49 Z2608 49),Z6558,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R (R Z7214 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3817,Z7633,(R u65 Z239 65)⟩,⟨Z1133,(R Z4984 u76 76),Z1133,Z1133⟩,⟨(R u36 Z2036 36),Z5823,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6772 u4 4) u68 68),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R Z5129 u102 102),Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6030,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6849 u4 4) u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4672,Z694,Z694⟩,⟨(R u90 Z1533 90),(R Z5284 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u112 Z2494 112),(R Z6350 u88 88),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7039 u82 82) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z922,(R Z4857 u124 124),Z922,Z922⟩,⟨(R Z1815 u100 100),(R Z5650 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),Z6626,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3560,(R Z7265 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7523 u88 88),(R u65 Z26 65)⟩,⟨Z967,Z4895,Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z5720 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6719 u4 4) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7689,(R u15 Z309 15)⟩,⟨Z1199,(R (R Z5023 u76 76) u102 102),Z1199,Z1199⟩,⟨Z2116,(R Z5862 u124 124),Z2116,Z2116⟩,⟨Z2965,(R (R (R Z6798 u4 4) u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),Z4342,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1401,Z5172,Z1401,Z1401⟩,⟨Z2295,Z6123,Z2295,Z2295⟩,⟨Z3200,(R (R Z6878 u4 4) u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4749 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5447,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6422,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7128,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R (R Z7566 u88 88) u118 118),(R u65 Z68 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4919 u76 76) u124 124),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1938,(R Z5745 u124 124),Z1938,Z1938⟩,⟨(R u63 Z2826 63),(R (R Z6737 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z4008,(R Z7746 u118 118),Z353⟩,⟨(R u90 Z1265 90),(R (R Z5045 u76 76) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,(R (R (R Z5963 u4 4) u68 68) u82 82),Z2144,Z2144⟩,⟨(R u90 Z3011 90),(R (R Z6818 u4 4) u68 68),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4508 u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1464,Z5216,Z1464,Z1464⟩,⟨(R Z2344 u111 111),(R Z6163 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3233 63),(R Z6916 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4778,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6499,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z7170 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3749,Z7608,(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),(R Z4955 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2007,(R Z5804 u102 102),Z2007,Z2007⟩,⟨Z2880,(R (R (R Z6754 u4 4) u68 68) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4087 u76 76) u102 102),Z7799,(R u1 Z411 1)⟩,⟨(R u90 Z1333 90),Z5072,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2170,(R (R Z6006 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u44 Z3085 44),(R (R Z6836 u4 4) u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4596 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5261,Z1499,Z1499⟩,⟨(R u112 Z2377 112),(R Z6230 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3254 127),Z6997,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4827,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1763 u102 102),Z5605,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),Z6566,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7220 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z258,Z3829,Z7643,Z258⟩,⟨Z1142,(R Z4991 u76 76),Z1142,Z1142⟩,⟨(R u36 Z2043 36),(R Z5830 u124 124),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u49 Z2921 49),(R (R Z6778 u4 4) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1366,(R Z5139 u102 102),Z1366,Z1366⟩,⟨Z2229,Z6054,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R (R Z6854 u4 4) u68 68) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,Z4692,Z704,Z704⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5291,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6370 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7050 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z937,(R Z4871 u102 102),Z937,Z937⟩,⟨(R u36 Z1821 36),Z5660,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2686,Z6658,Z2686,Z2686⟩,⟨Z3578,(R Z7274 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7290 u82 82) u118 118),(R u1 Z8 1)⟩,⟨Z948,Z4878,Z948,Z948⟩,⟨(R u36 Z1830 36),(R (R Z5678 u102 102) u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6670,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R Z7650 u118 118),(R u86 Z276 86)⟩,⟨(R Z1176 u88 88),(R Z5001 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 Z2076 112),(R Z5841 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2932 49),(R (R Z6785 u4 4) u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4244,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R (R Z2238 u108 108) u111 111),Z6090,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3177,(R (R (R Z6861 u4 4) u68 68) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z714,(R Z4734 u76 76),Z714,Z714⟩,⟨Z1542,(R Z5301 u124 124),Z1542,Z1542⟩,⟨(R u49 Z2511 49),(R Z6386 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7093 u88 88) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7530 u88 88),(R u65 Z31 65)⟩,⟨Z974,(R Z4903 u124 124),Z974,Z974⟩,⟨Z1927,Z5729,Z1927,Z1927⟩,⟨(R Z2775 u22 22),(R (R Z6724 u4 4) u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,Z7704,(R u15 Z320 15)⟩,⟨(R Z1204 u22 22),(R Z5030 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2133,Z5879,Z2133,Z2133⟩,⟨(R Z2987 u26 26),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z529 15),Z4358,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1412,Z5180,Z1412,Z1412⟩,⟨Z2317,Z6134,Z2317,Z2317⟩,⟨Z3210,(R (R (R Z6883 u4 4) u68 68) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),(R Z4759 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1627,Z5457,Z1627,Z1627⟩,⟨(R u113 Z2536 113),Z6446,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7136,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7588,(R u1 Z104 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4926 u76 76),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1943,(R Z5789 u102 102),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R (R Z6742 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4042 u124 124),Z7755,(R Z378 u4 4)⟩,⟨Z1280,(R Z5055 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2149 44),(R (R Z5982 u4 4) u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3025 63),(R (R Z6823 u4 4) u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4524,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,Z5240,Z1471,Z1471⟩,⟨Z2355,(R Z6182 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z6955 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4800,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5497 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6535,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R (R Z7202 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,Z7615,(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4961 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2027 u111 111),(R Z5810 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2885,(R (R (R Z6760 u4 4) u68 68) u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),Z7831,(R u1 Z426 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5100 u124 124),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2181,(R (R Z6018 u4 4) u68 68),Z2181,Z2181⟩,⟨Z3124,(R (R Z6841 u4 4) u68 68),Z3124,Z3124⟩⟩,⟨⟨Z682,(R (R Z4616 u102 102) u124 124),Z682,Z682⟩,⟨Z1516,Z5267,Z1516,Z1516⟩,⟨(R u112 Z2387 112),Z6310,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3265 63),Z7012,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4847 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1785,(R Z5620 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6603,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7241 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7491 u88 88),(R u65 Z19 65)⟩,⟨Z952,Z4886,Z952,Z952⟩,⟨Z1881,(R Z5696 u124 124),Z1881,Z1881⟩,⟨(R u49 Z2706 49),(R Z6702 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3857,Z7670,(R u86 Z287 86)⟩,⟨Z1181,(R Z5006 u76 76),Z1181,Z1181⟩,⟨Z2104,Z5851,Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R (R (R Z6791 u4 4) u68 68) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4326,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1389,(R Z5160 u102 102),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6103 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3192,(R (R Z6866 u4 4) u68 68),Z3192,Z3192⟩⟩,⟨⟨Z718,(R Z4740 u76 76),Z718,Z718⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3366,Z7099,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7545 u88 88),(R u1 Z40 1)⟩,⟨Z981,(R Z4909 u76 76),Z981,Z981⟩,⟨Z1931,(R Z5736 u124 124),Z1931,Z1931⟩,⟨(R Z2779 u22 22),(R (R Z6730 u4 4) u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7717,(R u79 Z335 79)⟩,⟨Z1247,(R Z5036 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2137 44),Z5943,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2991 u26 26),(R (R Z6810 u4 4) u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),(R Z5190 u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2327,Z6142,Z2327,Z2327⟩,⟨(R Z3224 u118 118),(R Z6899 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4769,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1631,Z5463,Z1631,Z1631⟩,⟨Z2541,Z6478,Z2541,Z2541⟩,⟨Z3437,(R Z7150 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7597,(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),(R Z4931 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1977,(R Z5795 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6747 u4 4) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4064 u76 76),(R Z7766 u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1318 90),Z5061,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2153,(R (R Z5990 u4 4) u68 68),Z2153,Z2153⟩,⟨Z3042,(R (R Z6828 u4 4) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z646 79),Z4542,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R Z5249 u102 102),Z1490,Z1490⟩,⟨Z2365,(R Z6203 u82 82),Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z6972,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4805,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1723 36),(R Z5508 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2597 49),Z6547,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R (R Z7208 u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,Z7622,(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4979 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u36 Z2031 36),Z5817,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z6765 u4 4) u68 68) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4116 u76 76) u124 124),(R Z7849 u118 118),(R u65 Z441 65)⟩,⟨Z1345,Z5120,Z1345,Z1345⟩,⟨(R Z2185 u108 108),(R (R Z6025 u4 4) u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4656,Z690,Z690⟩,⟨(R u86 Z1528 86),(R Z5280 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6326,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7020 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4853,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1812 u100 100),Z5629,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2653 36),Z6615,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3553,(R Z7254 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7518 u88 88),(R u65 Z23 65)⟩,⟨Z964,Z4891,Z964,Z964⟩,⟨Z1896,(R Z5717 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R (R (R Z6714 u4 4) u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R Z7683 u118 118),(R u15 Z302 15)⟩,⟨Z1190,(R Z5011 u76 76),Z1190,Z1190⟩,⟨Z2109,Z5856,Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4334 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6115 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3197,(R (R Z6871 u4 4) u68 68),Z3197,Z3197⟩⟩,⟨⟨Z722,(R Z4745 u76 76),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5440,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6414,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7115,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R Z7563 u88 88),(R u1 Z44 1)⟩,⟨(R Z995 u4 4),(R Z4915 u76 76),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z1935,(R Z5741 u124 124),Z1935,Z1935⟩,⟨(R u63 Z2814 63),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3990,Z7741,(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R Z5041 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,(R (R Z5958 u4 4) u68 68),Z2141,Z2141⟩,⟨Z3008,(R (R Z6815 u4 4) u68 68),Z3008,Z3008⟩⟩,⟨⟨(R Z562 u76 76),Z4472,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5211,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨(R Z3228 u118 118),(R Z6909 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4775 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),(R (R Z5479 u102 102) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),Z6490,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3742,Z7604,Z194⟩,⟨(R u86 Z1052 86),(R Z4936 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2002,(R (R Z5800 u102 102) u124 124),Z2002,Z2002⟩,⟨Z2872,(R (R (R Z6751 u4 4) u68 68) u82 82),Z2872,Z2872⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4080 u76 76),(R Z7774 u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1326 90),Z5066,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2167,(R (R Z5998 u4 4) u68 68),Z2167,Z2167⟩,⟨(R u127 Z3062 127),(R (R Z6832 u4 4) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4552,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5257,Z1495,Z1495⟩,⟨(R Z2369 u48 48),(R Z6219 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3250 127),(R Z6980 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4810,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5596 u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),Z6559,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7635,Z247⟩,⟨Z1135,(R Z4988 u76 76),Z1135,Z1135⟩,⟨(R u36 Z2037 36),(R Z5826 u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2912,(R (R Z6773 u4 4) u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,Z5131,Z1362,Z1362⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z6850 u4 4) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R u86 Z1534 86),Z5285,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u112 Z2495 112),(R Z6354 u88 88),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 Z3294 127),(R Z7040 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z934,Z4858,Z934,Z934⟩,⟨Z1817,(R Z5652 u124 124),Z1817,Z1817⟩,⟨(R u36 Z2667 36),Z6631,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3561,(R Z7268 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7524 u88 88),(R u65 Z27 65)⟩,⟨Z969,(R Z4896 u124 124),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5722 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2750 u118 118),(R (R Z6720 u4 4) u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3875,Z7693,(R u15 Z314 15)⟩,⟨Z1200,(R (R Z5024 u76 76) u102 102),Z1200,Z1200⟩,⟨Z2121,(R Z5866 u124 124),Z2121,Z2121⟩,⟨Z2966,(R (R (R Z6799 u4 4) u68 68) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z512,Z4344,Z512,Z512⟩,⟨Z1402,Z5175,Z1402,Z1402⟩,⟨Z2300,Z6126,Z2300,Z2300⟩,⟨Z3201,(R (R (R Z6879 u4 4) u68 68) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),(R Z4750 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6426,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7567,(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4920 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1939,Z5746,Z1939,Z1939⟩,⟨(R u127 Z2834 127),(R (R Z6738 u4 4) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z356,Z4022,Z7747,Z356⟩,⟨(R u90 Z1267 90),(R Z5046 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,(R (R Z5966 u4 4) u68 68),Z2145,Z2145⟩,⟨(R Z3012 u124 124),(R (R Z6819 u4 4) u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z586 u4 4),Z4512,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1465,Z5219,Z1465,Z1465⟩,⟨(R Z2345 u111 111),Z6166,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3234 63),(R Z6949 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z758,Z4779,Z758,Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6503,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7171,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3756,Z7609,(R u1 Z211 1)⟩,⟨(R u86 Z1059 86),(R (R Z4957 u76 76) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2009,(R (R Z5805 u102 102) u124 124),Z2009,Z2009⟩,⟨Z2881,(R (R (R Z6755 u4 4) u68 68) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4088 u76 76) u102 102),(R Z7801 u118 118),(R u1 Z414 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5091,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2171,(R (R Z6007 u4 4) u68 68),Z2171,Z2171⟩,⟨Z3086,(R (R (R Z6837 u4 4) u68 68) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z669,(R Z4597 u102 102),Z669,Z669⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨(R u112 Z2378 112),Z6255,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3257 127),(R Z6999 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4835,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R Z5606 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R Z7224 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z262,Z3830,Z7644,Z262⟩,⟨Z1153,(R (R Z4993 u76 76) u102 102),Z1153,Z1153⟩,⟨Z2046,Z5831,Z2046,Z2046⟩,⟨(R u49 Z2926 49),(R (R (R Z6779 u4 4) u68 68) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z460,Z4196,Z460,Z460⟩,⟨Z1369,Z5141,Z1369,Z1369⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z6855 u4 4) u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,(R Z4704 u124 124),Z706,Z706⟩,⟨(R u90 Z1538 90),Z5293,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6371 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨Z938,(R Z4873 u102 102),Z938,Z938⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5661 u124 124),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6659,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3585,(R (R Z7276 u82 82) u118 118),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R (R Z7292 u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z949,(R Z4881 u124 124),Z949,Z949⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5679 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6694 u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3848,Z7657,(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),(R (R Z5003 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5842,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6786 u4 4) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4246 u124 124),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1381,(R Z5157 u102 102),Z1381,Z1381⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6094 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3182,(R (R Z6862 u4 4) u68 68),Z3182,Z3182⟩⟩,⟨⟨Z715,(R Z4736 u76 76),Z715,Z715⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5305 u124 124),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2514 49),(R Z6390 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7094 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7539 u88 88),(R u65 Z32 65)⟩,⟨Z975,(R Z4904 u76 76),Z975,Z975⟩,⟨Z1928,(R Z5730 u124 124),Z1928,Z1928⟩,⟨(R Z2776 u22 22),(R (R Z6727 u4 4) u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,Z7708,(R u79 Z328 79)⟩,⟨(R Z1205 u22 22),(R Z5031 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2134,Z5883,Z2134,Z2134⟩,⟨(R Z2988 u26 26),(R (R (R Z6805 u4 4) u68 68) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),Z4360,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1413,(R Z5181 u124 124),Z1413,Z1413⟩,⟨Z2318,Z6135,Z2318,Z2318⟩,⟨Z3215,Z6891,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),Z4762,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1628,Z5458,Z1628,Z1628⟩,⟨(R u113 Z2537 113),Z6454,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7142,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3704,Z7589,(R Z113 u4 4)⟩,⟨Z1023,(R (R Z4928 u76 76) u102 102),Z1023,Z1023⟩,⟨Z1944,(R Z5790 u102 102),Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R (R Z6744 u4 4) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z379 u4 4),(R Z4044 u124 124),(R Z7757 u118 118),(R Z379 u4 4)⟩,⟨Z1287,(R (R Z5056 u76 76) u124 124),Z1287,Z1287⟩,⟨(R u44 Z2150 44),(R (R Z5983 u4 4) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3035 63),(R (R Z6825 u4 4) u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4528,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,(R Z5245 u124 124),Z1478,Z1478⟩,⟨Z2356,(R Z6186 u82 82),Z2356,Z2356⟩,⟨(R u63 Z3239 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4801,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5501 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R (R Z7203 u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,Z7617,(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4963 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2028 u111 111),(R (R Z5814 u102 102) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2891,(R (R (R Z6761 u4 4) u68 68) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),(R Z7832 u118 118),(R u65 Z434 65)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨Z2182,(R (R Z6019 u4 4) u68 68),Z2182,Z2182⟩,⟨(R u63 Z3125 63),(R (R Z6842 u4 4) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5277 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u112 Z2390 112),Z6311,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3266 63),(R Z7014 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4850 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1791,(R Z5622 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6606,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R Z7249 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7502 u88 88),(R u65 Z20 65)⟩,⟨Z953,(R Z4887 u124 124),Z953,Z953⟩,⟨Z1892,Z5697,Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6706,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3860,(R Z7671 u118 118),(R u86 Z290 86)⟩,⟨Z1187,(R Z5007 u76 76),Z1187,Z1187⟩,⟨Z2105,(R Z5852 u124 124),Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R (R Z6792 u4 4) u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4327,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1390,(R Z5162 u102 102),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6107,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3194,(R (R (R Z6867 u4 4) u68 68) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z719,(R (R Z4742 u76 76) u102 102),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5312 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R Z7550 u88 88) u118 118),(R u1 Z41 1)⟩,⟨Z983,(R Z4910 u76 76),Z983,Z983⟩,⟨Z1932,Z5737,Z1932,Z1932⟩,⟨Z2806,(R (R (R Z6731 u4 4) u68 68) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3915,(R Z7728 u118 118),(R u79 Z340 79)⟩,⟨Z1248,(R Z5037 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2138 44),(R (R Z5954 u4 4) u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2997,(R (R Z6811 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z555 79),Z4428,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1422 90),Z5191,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2328,Z6146,Z2328,Z2328⟩,⟨(R Z3225 u118 118),(R (R Z6903 u82 82) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4771,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),(R Z5475 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2542 49),Z6482,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,Z7599,(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R Z4932 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1978,(R Z5796 u102 102),Z1978,Z1978⟩,⟨Z2855,(R (R (R Z6748 u4 4) u68 68) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4072 u76 76),Z7767,(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),Z5062,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2154,(R (R Z5991 u4 4) u68 68),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R (R Z6829 u4 4) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4544,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5251,Z1491,Z1491⟩,⟨Z2366,(R Z6207 u82 82),Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z6974,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4806,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1725 36),Z5587,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2598 49),Z6554,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R (R Z7209 u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,Z7627,(R u65 Z237 65)⟩,⟨Z1129,(R Z4980 u76 76),Z1129,Z1129⟩,⟨Z2033,Z5818,Z2033,Z2033⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6767 u4 4) u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),(R Z7852 u118 118),(R u65 Z446 65)⟩,⟨Z1355,Z5124,Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R (R Z6026 u4 4) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6847 u4 4) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4664,Z692,Z692⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5282 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6342 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7032 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4854,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1813 u100 100),(R Z5636 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6622 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3555,(R (R Z7255 u82 82) u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7520 u88 88) u118 118),(R u65 Z24 65)⟩,⟨Z965,(R Z4892 u124 124),Z965,Z965⟩,⟨Z1897,(R Z5718 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R Z7685 u118 118),(R u15 Z305 15)⟩,⟨Z1191,(R (R Z5021 u76 76) u102 102),Z1191,Z1191⟩,⟨Z2110,(R Z5860 u124 124),Z2110,Z2110⟩,⟨(R u113 Z2958 113),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4335 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1399,Z5167,Z1399,Z1399⟩,⟨(R u44 Z2258 44),Z6118,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3198,(R (R (R Z6872 u4 4) u68 68) u118 118),Z3198,Z3198⟩⟩,⟨⟨Z723,(R Z4746 u76 76),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5441 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6415,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7116 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R (R Z7564 u88 88) u118 118),(R u1 Z45 1)⟩,⟨(R Z996 u4 4),(R Z4916 u76 76),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z1936,Z5742,Z1936,Z1936⟩,⟨(R u63 Z2815 63),(R (R Z6735 u4 4) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,Z7742,(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),(R Z5042 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2142,(R (R Z5959 u4 4) u68 68),Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u44 Z569 44),Z4488,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1447,(R Z5213 u102 102),Z1447,Z1447⟩,⟨(R Z2342 u111 111),Z6158,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3229 u118 118),(R Z6910 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4776,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1657 u88 88),(R Z5480 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z6494,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z7168 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3745,Z7605,(R u1 Z195 1)⟩,⟨(R u86 Z1053 86),(R Z4953 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2004,(R Z5801 u102 102),Z2004,Z2004⟩,⟨Z2875,(R (R (R Z6752 u4 4) u68 68) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z406,(R (R Z4085 u76 76) u102 102),Z7778,Z406⟩,⟨(R u90 Z1327 90),Z5070,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2168,(R (R Z5999 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R (R Z6833 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4593 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5259 u102 102),Z1496,Z1496⟩,⟨(R Z2370 u48 48),(R Z6222 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3252 127),Z6993,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z811,(R Z4811 u124 124),Z811,Z811⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5599 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6562 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z249,Z3826,Z7637,Z249⟩,⟨Z1136,(R (R Z4989 u76 76) u124 124),Z1136,Z1136⟩,⟨Z2040,Z5827,Z2040,Z2040⟩,⟨(R u49 Z2917 49),(R (R Z6775 u4 4) u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,Z5135,Z1363,Z1363⟩,⟨(R u44 Z2191 44),(R Z6046 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),(R (R Z6852 u4 4) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨(R u86 Z1535 86),Z5289,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6362 u88 88),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7043 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z935,(R Z4869 u102 102),Z935,Z935⟩,⟨(R u36 Z1819 36),(R Z5654 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,Z6639,Z2669,Z2669⟩,⟨Z3572,(R (R Z7270 u82 82) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7525 u88 88),(R u65 Z28 65)⟩,⟨Z970,Z4897,Z970,Z970⟩,⟨(R Z1920 u102 102),(R (R Z5723 u102 102) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R (R Z6721 u4 4) u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R Z7695 u118 118),(R u15 Z315 15)⟩,⟨Z1201,(R (R Z5026 u76 76) u102 102),Z1201,Z1201⟩,⟨Z2122,Z5867,Z2122,Z2122⟩,⟨Z2971,(R (R (R Z6800 u4 4) u68 68) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z513 15),Z4346,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1403,(R Z5176 u124 124),Z1403,Z1403⟩,⟨Z2312,Z6127,Z2312,Z2312⟩,⟨Z3202,(R (R Z6880 u4 4) u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z734 15),Z4751,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z5452 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6434,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3688,Z7568,(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4922 u76 76),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1940,(R Z5750 u124 124),Z1940,Z1940⟩,⟨(R u127 Z2837 127),(R (R Z6739 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4024,Z7750,(R Z375 u4 4)⟩,⟨(R u90 Z1268 90),(R Z5048 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,(R (R (R Z5974 u4 4) u68 68) u88 88),Z2146,Z2146⟩,⟨Z3018,(R (R Z6820 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z618,(R Z4518 u102 102),Z618,Z618⟩,⟨Z1468,(R Z5220 u124 124),Z1468,Z1468⟩,⟨(R Z2347 u111 111),(R Z6175 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3235 63),(R Z6951 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4781,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5492 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6510,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z7181 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3763,Z7611,(R u1 Z213 1)⟩,⟨Z1075,(R Z4958 u76 76),Z1075,Z1075⟩,⟨Z2010,(R Z5806 u102 102),Z2010,Z2010⟩,⟨Z2882,(R (R (R Z6756 u4 4) u68 68) u82 82),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7813 u118 118),(R u1 Z415 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5093 u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2172,(R (R Z6014 u4 4) u68 68),Z2172,Z2172⟩,⟨(R u44 Z3087 44),(R (R Z6838 u4 4) u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z671,(R Z4600 u102 102),Z671,Z671⟩,⟨Z1503,Z5263,Z1503,Z1503⟩,⟨Z2380,(R Z6294 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3259 127),Z7000,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4836 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1770 36),Z5607,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),Z6579,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R (R Z7225 u82 82) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3831,Z7645,(R Z270 u22 22)⟩,⟨Z1154,(R Z4995 u76 76),Z1154,Z1154⟩,⟨(R u36 Z2049 36),(R Z5835 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2927 49),(R (R Z6781 u4 4) u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z466,Z4210,Z466,Z466⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R (R Z6856 u4 4) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R Z4724 u124 124),Z708,Z708⟩,⟨(R u90 Z1539 90),Z5295,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6375 u88 88),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3320,Z7072,Z3320,Z3320⟩⟩,⟨⟨Z939,(R (R Z4874 u102 102) u124 124),Z939,Z939⟩,⟨(R u36 Z1824 36),(R Z5673 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2695 u124 124),Z6663,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3589,(R Z7277 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7403 u88 88),(R u1 Z15 1)⟩,⟨Z950,Z4883,Z950,Z950⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5691 u124 124),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2700,(R Z6695 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z284,Z3849,(R Z7665 u118 118),Z284⟩,⟨(R Z1179 u88 88),(R Z5004 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z6787 u4 4) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4318,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1382,(R Z5158 u102 102),Z1382,Z1382⟩,⟨(R Z2241 u111 111),Z6098,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3186,(R (R Z6863 u4 4) u68 68),Z3186,Z3186⟩⟩,⟨⟨Z716,(R Z4738 u76 76),Z716,Z716⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5306,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2515 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3342,Z7097,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7542 u88 88),(R u65 Z34 65)⟩,⟨Z977,(R Z4906 u76 76),Z977,Z977⟩,⟨Z1929,Z5732,Z1929,Z1929⟩,⟨(R Z2777 u22 22),(R (R Z6728 u4 4) u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R Z7710 u118 118),(R u79 Z331 79)⟩,⟨(R Z1208 u22 22),(R Z5033 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2135,Z5895,Z2135,Z2135⟩,⟨(R Z2989 u26 26),(R (R Z6808 u4 4) u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4362 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,Z5182,Z1414,Z1414⟩,⟨Z2319,Z6138,Z2319,Z2319⟩,⟨Z3216,Z6893,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z743 79),Z4765,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,Z5461,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6455,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7145,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,Z7591,(R u65 Z126 65)⟩,⟨Z1037,(R Z4929 u76 76),Z1037,Z1037⟩,⟨Z1946,(R Z5791 u102 102),Z1946,Z1946⟩,⟨(R u127 Z2849 127),(R (R Z6745 u4 4) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,(R Z4052 u76 76),(R Z7764 u118 118),Z383⟩,⟨(R u90 Z1315 90),Z5058,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2151 44),(R (R Z5986 u4 4) u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3036 63),(R (R Z6826 u4 4) u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z643,Z4532,Z643,Z643⟩,⟨Z1481,Z5246,Z1481,Z1481⟩,⟨Z2357,(R Z6195 u82 82),Z2357,Z2357⟩,⟨(R u63 Z3241 63),Z6961,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4802,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6543,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3488,(R (R Z7205 u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,Z7619,(R u65 Z227 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4964 u76 76) u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2029 u111 111),(R Z5815 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2902,(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),(R Z7838 u118 118),(R u65 Z437 65)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R Z2183 u108 108),(R (R (R Z6022 u4 4) u68 68) u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3126 63),(R (R Z6844 u4 4) u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,(R Z4644 u124 124),Z688,Z688⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5278 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2393,Z6315,Z2393,Z2393⟩,⟨(R u63 Z3268 63),Z7015,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4851,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1808,(R (R Z5623 u102 102) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3546,(R Z7250 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7509 u88 88),(R u65 Z21 65)⟩,⟨Z960,Z4888,Z960,Z960⟩,⟨Z1893,Z5706,Z1893,Z1893⟩,⟨(R u49 Z2719 49),(R Z6710 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7672,(R Z295 u102 102)⟩,⟨Z1188,(R Z5009 u76 76),Z1188,Z1188⟩,⟨Z2107,Z5854,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,Z4328,Z492,Z492⟩,⟨Z1392,(R (R Z5163 u102 102) u124 124),Z1392,Z1392⟩,⟨(R u44 Z2252 44),Z6110,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3195,(R (R Z6868 u4 4) u68 68),Z3195,Z3195⟩⟩,⟨⟨Z720,(R Z4743 u76 76),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5432,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7101,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R (R Z7555 u88 88) u118 118),(R u1 Z42 1)⟩,⟨Z985,(R (R Z4912 u76 76) u102 102),Z985,Z985⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R (R Z6732 u4 4) u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3974 u76 76),Z7733,(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),(R Z5039 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2139 44),(R (R Z5955 u4 4) u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z2998 90),(R (R Z6812 u4 4) u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4444,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1425,(R Z5192 u124 124),Z1425,Z1425⟩,⟨Z2329,Z6147,Z2329,Z2329⟩,⟨Z3226,(R Z6905 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z748 79),Z4772,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),(R Z5476 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2543 49),Z6483,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7155,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7601,(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z4934 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1999,(R Z5797 u102 102),Z1999,Z1999⟩,⟨Z2859,(R (R (R Z6749 u4 4) u68 68) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),(R Z4076 u76 76),(R Z7768 u118 118),(R Z403 u88 88)⟩,⟨(R u90 Z1321 90),(R Z5064 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2155,(R (R Z5994 u4 4) u68 68),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R (R Z6830 u4 4) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4546 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,Z5255,Z1493,Z1493⟩,⟨Z2367,(R Z6211 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z6975,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4807,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1737,(R Z5589 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2607 49),Z6555,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3495,(R (R Z7211 u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3814,Z7631,(R u65 Z238 65)⟩,⟨Z1130,(R (R Z4982 u76 76) u102 102),Z1130,Z1130⟩,⟨Z2034,Z5822,Z2034,Z2034⟩,⟨(R Z2910 u88 88),(R (R Z6769 u4 4) u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5125 u124 124),Z1356,Z1356⟩,⟨Z2187,(R (R Z6027 u4 4) u68 68),Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R (R Z6848 u4 4) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R Z4668 u124 124),Z693,Z693⟩,⟨(R u90 Z1532 90),(R (R Z5283 u102 102) u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6346,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7036 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,Z4856,Z917,Z917⟩,⟨(R Z1814 u100 100),Z5637,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R Z6623 u118 118),Z2665,Z2665⟩,⟨Z3557,(R Z7256 u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7521 u88 88),(R u65 Z25 65)⟩,⟨Z966,Z4893,Z966,Z966⟩,⟨Z1911,(R Z5719 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R (R Z6718 u4 4) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7687 u118 118),(R u15 Z308 15)⟩,⟨Z1192,(R (R Z5022 u76 76) u102 102),Z1192,Z1192⟩,⟨Z2112,Z5861,Z2112,Z2112⟩,⟨Z2961,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z505 90),Z4338,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1400,Z5169,Z1400,Z1400⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6122,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3199,(R (R Z6873 u4 4) u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),(R Z4748 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6418,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7125,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z7565 u88 88),(R u65 Z66 65)⟩,⟨Z1005,(R Z4918 u76 76),Z1005,Z1005⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨(R u63 Z2824 63),(R (R Z6736 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z4000,Z7744,Z349⟩,⟨(R u90 Z1264 90),(R Z5044 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2143,(R (R (R Z5962 u4 4) u68 68) u82 82),Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R (R Z6817 u4 4) u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z577,Z4492,Z577,Z577⟩,⟨Z1452,Z5215,Z1452,Z1452⟩,⟨(R Z2343 u111 111),(R Z6162 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3232 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4777,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,Z5485,Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6495,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,Z7606,(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),(R Z4954 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2006,(R Z5802 u102 102),Z2006,Z2006⟩,⟨Z2878,(R (R (R Z6753 u4 4) u68 68) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4086 u76 76) u102 102),(R Z7792 u118 118),(R u1 Z408 1)⟩,⟨(R u90 Z1330 90),(R Z5071 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2169,(R (R Z6003 u4 4) u68 68),Z2169,Z2169⟩,⟨(R Z3068 u124 124),(R (R Z6835 u4 4) u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4594 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5260,Z1497,Z1497⟩,⟨(R u112 Z2375 112),(R (R Z6226 u82 82) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3253 127),Z6994,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4812,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5601,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R Z6563 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,(R Z7219 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z256,Z3827,Z7639,Z256⟩,⟨Z1141,(R Z4990 u76 76),Z1141,Z1141⟩,⟨(R u36 Z2042 36),Z5829,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u49 Z2920 49),(R (R Z6776 u4 4) u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,(R Z4184 u124 124),Z455,Z455⟩,⟨Z1364,(R Z5136 u124 124),Z1364,Z1364⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨(R u127 Z3162 127),(R (R Z6853 u4 4) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R Z4688 u124 124),Z702,Z702⟩,⟨Z1536,(R Z5290 u124 124),Z1536,Z1536⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6363 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 Z3299 127),(R Z7046 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z936,(R Z4870 u102 102),Z936,Z936⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5656,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2680,(R Z6647 u118 118),Z2680,Z2680⟩,⟨Z3575,(R Z7272 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7527 u88 88),(R u65 Z29 65)⟩,⟨Z971,(R Z4901 u124 124),Z971,Z971⟩,⟨(R Z1922 u102 102),(R Z5724 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,(R (R Z6722 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z317 15),Z3878,Z7697,(R u15 Z317 15)⟩,⟨Z1202,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1202,Z1202⟩,⟨Z2130,(R Z5868 u124 124),Z2130,Z2130⟩,⟨Z2977,(R (R (R Z6802 u4 4) u68 68) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),Z4348,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z5177,Z1404,Z1404⟩,⟨Z2313,Z6130,Z2313,Z2313⟩,⟨Z3203,(R (R (R Z6881 u4 4) u68 68) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),Z4753,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1617,(R Z5455 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2534 113),Z6438,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z7133,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7569,Z88⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4924 u76 76),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1941,Z5751,Z1941,Z1941⟩,⟨(R u127 Z2840 127),(R (R Z6740 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z376 u4 4),Z4030,(R Z7752 u118 118),(R Z376 u4 4)⟩,⟨(R u90 Z1271 90),(R (R Z5049 u76 76) u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2147 44),(R (R (R Z5975 u4 4) u68 68) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3023 63),(R (R Z6821 u4 4) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4519 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,Z5221,Z1469,Z1469⟩,⟨Z2348,(R (R Z6177 u82 82) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3236 63),(R Z6952 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4782 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6519,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z7194 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z218,Z3765,Z7612,Z218⟩,⟨(R u86 Z1110 86),(R Z4959 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2024 u111 111),(R Z5808 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2883,(R (R (R Z6757 u4 4) u68 68) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z423 1),(R Z4096 u76 76),(R Z7817 u118 118),(R u1 Z423 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5095,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2179,(R (R Z6015 u4 4) u68 68),Z2179,Z2179⟩,⟨(R u44 Z3091 44),(R (R Z6839 u4 4) u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z676,(R Z4602 u102 102),Z676,Z676⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨Z2381,Z6298,Z2381,Z2381⟩,⟨(R u127 Z3261 127),Z7001,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4838,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1773 36),(R Z5618 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),Z6587,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7227 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3832,Z7648,(R Z272 u22 22)⟩,⟨Z1167,(R Z4997 u76 76),Z1167,Z1167⟩,⟨(R u112 Z2064 112),(R Z5837 u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2929 49),(R (R Z6783 u4 4) u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z470,Z4212,Z470,Z470⟩,⟨Z1371,Z5145,Z1371,Z1371⟩,⟨(R (R Z2236 u108 108) u111 111),Z6071,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z6857 u4 4) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R Z4732 u124 124),Z710,Z710⟩,⟨(R u86 Z1540 86),(R Z5296 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2509 49),(R Z6378 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7085 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z940,Z4876,Z940,Z940⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5674 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2696 u100 100),(R Z6666 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3591,(R (R Z7281 u82 82) u118 118),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30827 ok30827)
