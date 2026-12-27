import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544101027) (lf 1044953874094161990) (lf 57349)) (node (lf 127005875314855) (lf 1135023665605214292) (lf 127005875314855) (lf 127005875314855)) (node (lf 134705007206549) (lf 108864469516324) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 118756651597836) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885787659) (lf 13087211598) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 138550008840288) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803997) (lf 105015709040696) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 990910675210174484) (lf 3326211) (lf 3326211))) (node (node (lf 15944596496389) (lf 100062001020952) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260044443) (lf 954868682172563520) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 120960776134748) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 118758396428326) (lf 3506497) (lf 3506497))) (node (node (lf 10805813397) (lf 837755300651417628) (lf 10805813397) (lf 10805813397)) (node (lf 180326886850568) (lf 1098953083654496264) (lf 180326886850568) (lf 180326886850568)) (node (lf 1990771) (lf 118756382998536) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 129756868476976) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597575) (lf 107214062059566) (lf 9003002015344788996178) (lf 1597575)) (node (lf 1044936279962468488) (lf 95669055258670) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9076798002144061571270) (lf 134148203995172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050861) (lf 747678904554389524) (lf 17249050861) (lf 17249050861))) (node (node (lf 1206980094170578948) (lf 92369445945368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515699) (lf 954858786567913518) (lf 1515699) (lf 1515699)) (node (lf 876645) (lf 122609103093828) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 4563796004) (lf 3375385) (lf 3375385))) (node (node (lf 5838675991) (lf 1135012667535654936) (lf 5838675991) (lf 5838675991)) (node (lf 2072749) (lf 8053850190) (lf 2072749) (lf 2072749)) (node (lf 15638233256) (lf 1062977062656868447) (lf 15638233256) (lf 15638233256)) (node (lf 3457353) (lf 8560118005998136262698) (lf 3457353) (lf 3457353))) (node (node (lf 86441664369572614215221262) (lf 981870488190664732) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722061) (lf 945860934504169484) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 1098953083654275080) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 118759604387896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 11543707715) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715851) (lf 102266124894266) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733439179) (lf 105014769516586) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 81368424251412) (lf 2105591) (lf 2105591))) (node (node (lf 1171471) (lf 105564391079960) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 100062001217590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 909835989198389318) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 118759604289572) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345598984) (lf 8053981208) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 8053981280) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 990910676686569514) (lf 3293523) (lf 3293523))) (node (node (lf 1318945) (lf 119858311528538) (lf 1318945) (lf 1318945)) (node (lf 120410953392339) (lf 81370236190740) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 666609713080860684) (lf 8121147507) (lf 8121147507)) (node (lf 107212852920344) (lf 9003002001051137835064) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 13355786375) (lf 1135014320695902262) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 138550008840270) (lf 61026184060967) (lf 61026184060967)) (node (lf 51133398294557) (lf 108864469516336) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 9002839851673342902292) (lf 8658067521) (lf 8658067521))) (node (node (lf 1812111379) (lf 11543511064) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719529) (lf 864793390553235514) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906709733) (lf 990902975072010314) (lf 15906709733) (lf 15906709733)) (node (lf 3309875) (lf 118761349333028) (lf 3309875) (lf 3309875))) (node (node (lf 14698111123) (lf 954857689472204828) (lf 14698111123) (lf 14698111123)) (node (lf 6912860231) (lf 105012487651336) (lf 6912860231) (lf 6912860231)) (node (lf 7449960495) (lf 1098953083654012936) (lf 7449960495) (lf 7449960495)) (node (lf 3440993) (lf 111055641018416) (lf 3440993) (lf 3440993))) (node (node (lf 1466531) (lf 100066833399862) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 990873288258060308) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 972870987395973132) (lf 66528306077753) (lf 66528306077753)) (node (lf 138551552344088) (lf 120960775323716) (lf 138551552344088) (lf 138551552344088))))) (node (node (node (node (lf 90119) (lf 107215269986368) (lf 8707908146763358076998) (lf 90119)) (node (lf 8486322024707362447522) (lf 138549740404832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269653364884) (lf 115461539381284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 972886380558991372) (lf 2072701) (lf 2072701))) (node (node (lf 5033517067) (lf 1135023667417153620) (lf 5033517067) (lf 5033517067)) (node (lf 167133284139057) (lf 7822239238048180518958) (lf 167133284139057) (lf 167133284139057)) (node (lf 794719) (lf 118760075100216) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 8560280123490093989908) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 864793387331960856) (lf 10537312403) (lf 10537312403)) (node (lf 16980123835) (lf 9298122889031309770816) (lf 16980123835) (lf 16980123835)) (node (lf 1908841) (lf 129756869156972) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 990910676418134054) (lf 3195205) (lf 3195205))) (node (node (lf 14832345237) (lf 864776896805077020) (lf 14832345237) (lf 14832345237)) (node (lf 58829979607051) (lf 76972189581324) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986896979) (lf 8117369107938839773192) (lf 7986896979) (lf 7986896979)) (node (lf 3539313) (lf 1062977062656868400) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335443) (lf 105564660326464) (lf 1098999269853921372) (lf 1335443)) (node (lf 58827831894059) (lf 864791195556511798) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 891817740720455718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549853) (lf 81368424153108) (lf 16980549853) (lf 16980549853))) (node (node (lf 147336437276676) (lf 837755296490422296) (lf 147336437276676) (lf 147336437276676)) (node (lf 2007219) (lf 1135002771931463726) (lf 2007219) (lf 2007219)) (node (lf 106994141370981130044981282) (lf 14496292932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 120952453464100) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 138546787237912) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 981901275053113428) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 1099008059235991647) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 990885382684442666) (lf 3244363) (lf 3244363))) (node (node (lf 1564833) (lf 85769960816668) (lf 1564833) (lf 1564833)) (node (lf 1941645) (lf 990868890211549196) (lf 1941645) (lf 1941645)) (node (lf 68727329415253) (lf 8560199052099731406856) (lf 68727329415253) (lf 68727329415253)) (node (lf 3539325) (lf 1098979471933341752) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 878307492130979886) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 105564659630144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410684874907) (lf 909832139498405930) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 990873288056373268) (lf 2056431) (lf 2056431))) (node (node (lf 1171595) (lf 11275075608) (lf 1171595) (lf 1171595)) (node (lf 7010591510958326464662) (lf 9298113876334496874550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 118760544133190) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1098979471933243428) (lf 3326247) (lf 3326247))) (node (node (lf 1946378251) (lf 783718704608559132) (lf 1946378251) (lf 1946378251)) (node (lf 1153027620231119008) (lf 105012756471820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639371844329750628) (lf 8559955857719852957704) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424599) (lf 97861098684464) (lf 3424599) (lf 3424599))) (node (node (lf 4362346521) (lf 138550009200764) (lf 4362346521) (lf 4362346521)) (node (lf 120410819158163) (lf 81370236354580) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896951) (lf 7748299120674179547148) (lf 7986896951) (lf 7986896951)) (node (lf 13087637528) (lf 945864778902454340) (lf 13087637528) (lf 13087637528)))) (node (node (node (lf 13355901063) (lf 107214866939962) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 116559776186452) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057693) (lf 127556167467056) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 990873288056537108) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 819750793317302296) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 954865383100809274) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 1098989372571549770) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 129756868476964) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 94568469889052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 891817738707189768) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 127550328700976) (lf 3539297) (lf 3539297))) (node (node (lf 1315106069256880132) (lf 102265856655418) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995510293) (lf 1062930883168428052) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 891789696731316236) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 783715955829489692) (lf 1044956066809086020) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1106053) (lf 11275206691) (lf 990910678834053194) (lf 1106053)) (node (lf 101716168335497) (lf 819750801236213806) (lf 101716168335497) (lf 101716168335497)) (node (lf 12618104422856248573974) (lf 14967046180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 9002956940865608237068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624254603) (lf 119859854442586) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 864786791201767470) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 1044936275599810616) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 102262634922008) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550774941) (lf 105561170116672) (lf 12550774941) (lf 12550774941)) (node (lf 8121032805) (lf 134155385634932) (lf 8121032805) (lf 8121032805)) (node (lf 3342661) (lf 93463052156970) (lf 3342661) (lf 3342661))) (node (node (lf 270351) (lf 85768350056476) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 860288693293219852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 8117396129536604045320) (lf 16577896691) (lf 16577896691)) (node (lf 3211639) (lf 972878686527619122) (lf 3211639) (lf 3211639)))) (node (node (node (lf 872488965) (lf 119859855065178) (lf 9003056064037875679324) (lf 872488965)) (node (lf 102816082665643) (lf 100067101638710) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564376788) (lf 990896932522786854) (lf 14564376788) (lf 14564376788)) (node (lf 1056863) (lf 1062930883167944724) (lf 1056863) (lf 1056863))) (node (node (lf 11610988683) (lf 85768349646872) (lf 11610988683) (lf 11610988683)) (node (lf 16443187349) (lf 837769594302578742) (lf 16443187349) (lf 16443187349)) (node (lf 1876163) (lf 122610311200836) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 97861098684452) (lf 3490079) (lf 3490079))) (node (node (lf 963870385950048390) (lf 116556286296088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 1135023662652194900) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 630578719186059272) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 972886382572257322) (lf 3408207) (lf 3408207))) (node (node (lf 1564827) (lf 1134992876326813724) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1062926485121916940) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798484) (lf 990910674404868104) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3441023) (lf 972888582535069752) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2617319431) (lf 107214061633582) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 105564659777600) (lf 15906218155) (lf 15906218155)) (node (lf 9224371956933029675162) (lf 1044940128319766570) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 828743699860488212) (lf 2023615) (lf 2023615))) (node (node (lf 11745222791) (lf 95669054717976) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1135007169977778230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 1044943972181205062) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 14496071716) (lf 3326251) (lf 3326251))) (node (node (lf 3959644171) (lf 92369446502428) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 127556167467103) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 801715503818375176) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 891813885987192880) (lf 3391835) (lf 3391835))) (node (node (lf 12953329821) (lf 95668786544686) (lf 12953329821) (lf 12953329821)) (node (lf 8043744303020015894674) (lf 909832138022010900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 828739301008506892) (lf 16577880279) (lf 16577880279)) (node (lf 107215269134360) (lf 1098987168514752580) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 1677795335) (lf 981891934036115520) (lf 1677795335) (lf 1677795335)) (node (lf 91277957943849737030778894) (lf 117659287814230) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12839492374438441861148) (lf 97862910771250) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249042624) (lf 972886381095862292) (lf 17249042624) (lf 17249042624))) (node (node (lf 12013723795) (lf 95665028186136) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 102262635364410) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7986798631) (lf 990907379560972370) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 1099005860212703268) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875818004) (lf 783712103512260636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 126457193447558) (lf 945830694914506760) (lf 126457193447558) (lf 126457193447558)) (node (lf 70926084186217) (lf 7453250292487068925960) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342691) (lf 990900775847247920) (lf 3342691) (lf 3342691))) (node (node (lf 10846928735012479320070) (lf 105564391342144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510599237843) (lf 105014769303588) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389615723) (lf 1098955282677366796) (lf 8389615723) (lf 8389615723)) (node (lf 878307490923020316) (lf 1099005860212703300) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 1597573) (lf 13087604856) (lf 8707908148962381332554) (lf 1597573)) (node (lf 101166412513416) (lf 954858790057574446) (lf 101166412513416) (lf 101166412513416)) (node (lf 135804250415303) (lf 127556167467044) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599029) (lf 1098997065730392076) (lf 16980599029) (lf 16980599029))) (node (node (lf 13624500363) (lf 13087211616) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 864786794020339758) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695200) (lf 108864469516356) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227925) (lf 909820588183601188) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 981890277923356696) (lf 1237015) (lf 1237015)) (node (lf 1581213) (lf 1135012667536113728) (lf 1581213) (lf 1581213)) (node (lf 128108541542568) (lf 1062970465587028060) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293511) (lf 972875387455815722) (lf 3293511) (lf 3293511))) (node (node (lf 778267) (lf 954848890963263516) (lf 778267) (lf 778267)) (node (lf 1810635) (lf 891817738975625228) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 118756383162376) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 8707809056576439468082) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 11544060016) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 864793394579767354) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133398278219) (lf 1098969576328912934) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 7453250299084138692628) (lf 974959) (lf 974959))) (node (node (lf 11611119757) (lf 11544100888) (lf 11611119757) (lf 11611119757)) (node (lf 31339772796967) (lf 864791190456238134) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 129749620613188) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 1098976173398310948) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 1135026961187029016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 119854821277786) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 8559919828922833928200) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 7748542331546732412970) (lf 3539279) (lf 3539279))) (node (node (lf 1826967) (lf 105564660367424) (lf 1826967) (lf 1826967)) (node (lf 102157552558725185994768402) (lf 81370236092436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549845) (lf 9003001974662858768392) (lf 16980549845) (lf 16980549845)) (node (lf 107214597963811) (lf 990910677626093624) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 4765048839) (lf 981891933365026870) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 116559775957070) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 105015306240048) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 972878684514353172) (lf 2105473) (lf 2105473))) (node (node (lf 1319053) (lf 11543363608) (lf 1319053) (lf 1319053)) (node (lf 66524279136281) (lf 864793388271534138) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 1098987168514957382) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 118760543928356) (lf 3244337) (lf 3244337))) (node (node (lf 10537361547) (lf 783720903631814684) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 666607518017028104) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 118756382900232) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 990893079265738800) (lf 3342685) (lf 3342685))) (node (node (lf 352291) (lf 864791195288076342) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 1004418175557320724) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 1044912086343516172) (lf 16577650871) (lf 16577650871)) (node (lf 7516741656) (lf 118761349333060) (lf 7516741656) (lf 7516741656)))) (node (node (node (lf 11342520453) (lf 107215269527616) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 119858311135322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353243) (lf 990896933328093234) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 9002920916466635718676) (lf 3260675) (lf 3260675))) (node (node (lf 14161436819) (lf 864791188308672536) (lf 14161436819) (lf 14161436819)) (node (lf 12550824091) (lf 1135012667535769664) (lf 12550824091) (lf 12550824091)) (node (lf 15638257863) (lf 1062964968028889170) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 118758396264486) (lf 3375425) (lf 3375425))) (node (node (lf 10537361557) (lf 819740900531290140) (lf 10537361557) (lf 10537361557)) (node (lf 7047012361) (lf 1044940126038065160) (lf 7047012361) (lf 7047012361)) (node (lf 13577380161132323242088) (lf 8707628889501600137224) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309933) (lf 1098989367538040880) (lf 3309933) (lf 3309933))) (node (node (lf 100617059377319) (lf 116559507521614) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510330785941) (lf 101161445556260) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803)) (node (lf 981891931620196380) (lf 8560199086184591867974) (lf 981891931620196380) (lf 981891931620196380)))))) (node (node (node (node (node (lf 90117) (lf 11544100931) (lf 1062968272603676742) (lf 90117)) (node (lf 100617059360903) (lf 117659019378774) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269854716114) (lf 108858027065380) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16846250171) (lf 1044912086343778316) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033271307) (lf 138551552344142) (lf 5033271307) (lf 5033271307)) (node (lf 167130062790702) (lf 11543707760) (lf 167130062790702) (lf 167130062790702)) (node (lf 139103053717661) (lf 101161445654584) (lf 139103053717661) (lf 139103053717661)) (node (lf 3350935) (lf 1044953870738718740) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 100063074762776) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 9298113881832055013440) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 120960775348316) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 990883183661187110) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682645) (lf 864776895597117468) (lf 121506840682645) (lf 121506840682645)) (node (lf 180326886834184) (lf 860268902083624972) (lf 180326886834184) (lf 180326886834184)) (node (lf 8255348851) (lf 990866690986606600) (lf 8255348851) (lf 8255348851)) (node (lf 3457393) (lf 134154915053616) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1204363) (lf 107214598930486) (lf 9003074072938827055186) (lf 1204363)) (node (lf 127555698237576) (lf 95669055324206) (lf 127555698237576) (lf 127555698237576)) (node (lf 8191327264458147414166) (lf 860280998456541222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050845) (lf 81367081975828) (lf 17249050845) (lf 17249050845))) (node (node (lf 147335430619140) (lf 94568469200920) (lf 147335430619140) (lf 147335430619140)) (node (lf 12416606357) (lf 9298113871936450363438) (lf 12416606357) (lf 12416606357)) (node (lf 942181) (lf 115461539381316) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 108856349163556) (lf 3424537) (lf 3424537))) (node (node (lf 5838659591) (lf 6443089944) (lf 5838659591) (lf 5838659591)) (node (lf 2072733) (lf 138546787385422) (lf 2072733) (lf 2072733)) (node (lf 1925227) (lf 1099005865245966440) (lf 1925227) (lf 1925227)) (node (lf 3539273) (lf 891806189405896746) (lf 3539273) (lf 3539273))) (node (node (lf 1319067) (lf 981870488727535644) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 945832893937762316) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 972886380290555912) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375485) (lf 990893079265837112) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 13087637624) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022219) (lf 102266125025338) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510733439131) (lf 93464864260138) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 891794094777827348) (lf 2105583) (lf 2105583))) (node (node (lf 5301723147) (lf 11274928152) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 100063611830326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 909835982755938374) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 990893079265738788) (lf 3211559) (lf 3211559))) (node (node (lf 10330428900450345582600) (lf 138546787516440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705503264) (lf 138546787516512) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 68727060930667) (lf 666607516205088776) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342675) (lf 1044953872215113770) (lf 3342675) (lf 3342675))) (node (node (lf 2214830105) (lf 11544100960) (lf 2214830105) (lf 2214830105)) (node (lf 133605092925651) (lf 860285395295158292) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 666609713886167052) (lf 8121147495) (lf 8121147495)) (node (lf 11275624472) (lf 8707908139066776682552) (lf 11275624472) (lf 11275624472)))) (node (node (node (lf 11208351879) (lf 878307492936286266) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 963886880033259604) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 115461539381296) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 891794094777991188) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422724115) (lf 11543642136) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 864793391090106426) (lf 12953526441) (lf 12953526441)) (node (lf 16443580645) (lf 1044946177043005514) (lf 16443580645) (lf 16443580645)) (node (lf 3326259) (lf 1098993765584617508) (lf 3326259) (lf 3326259))) (node (node (lf 12550627467) (lf 963864888726962204) (lf 12550627467) (lf 12550627467)) (node (lf 6912925767) (lf 860288693024784392) (lf 6912925767) (lf 6912925767)) (node (lf 7449927727) (lf 747672309497905160) (lf 7449927727) (lf 7449927727)) (node (lf 3473761) (lf 115454224400432) (lf 3473761) (lf 3473761))) (node (node (lf 160531180961796) (lf 1135007172930797622) (lf 160531180961796) (lf 160531180961796)) (node (lf 46734814781461) (lf 1044940126843371540) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 8707628891700623392780) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 94568469258268) (lf 127557845188676) (lf 94568469258268) (lf 94568469258268))))) (node (node (node (node (lf 155655) (lf 117659019796566) (lf 9003056051943247773766) (lf 155655)) (node (lf 8486285992611741450374) (lf 11275272304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269854716052) (lf 115455096930340) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727732084845) (lf 8560181039900245147660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9597722763) (lf 117660831187030) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 819750796135940142) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 122610043519032) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 9003001981259928535060) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 981886979388424216) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532077) (lf 981890278326222912) (lf 1532077) (lf 1532077)) (node (lf 8121032807) (lf 129756868477023) (lf 8121032807) (lf 8121032807)) (node (lf 3227973) (lf 1044953871946678310) (lf 3227973) (lf 3227973))) (node (node (lf 14832345229) (lf 864776897878818844) (lf 14832345229) (lf 14832345229)) (node (lf 12175328519692063694914) (lf 860278797688422412) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896947) (lf 828737102790721544) (lf 7986896947) (lf 7986896947)) (node (lf 3178869) (lf 1099005860212703280) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1597587) (lf 105564659540032) (lf 1062977069904658536) (lf 1597587)) (node (lf 10994736881380318601250) (lf 100067101491254) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14564376788) (lf 909832139229970470) (lf 14564376788) (lf 14564376788)) (node (lf 16980484317) (lf 945837291111481364) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537246859) (lf 864776894657298456) (lf 10537246859) (lf 10537246859)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 1892581) (lf 14967046212) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 127550328537124) (lf 3490077) (lf 3490077))) (node (node (lf 12282159239) (lf 981901273039798296) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 9298140914424935563348) (lf 516155) (lf 516155)) (node (lf 7449960491) (lf 5460866824533992112136) (lf 7449960491) (lf 7449960491)) (node (lf 3260747) (lf 1044928579018194986) (lf 3260747) (lf 3260747))) (node (node (lf 1826977) (lf 1134992876326617116) (lf 1826977) (lf 1826977)) (node (lf 15906611341) (lf 1044940126306500620) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867109) (lf 9002920909869565952008) (lf 68727597867109) (lf 68727597867109)) (node (lf 3359103) (lf 972886383511781432) (lf 3359103) (lf 3359103)))) (node (node (node (lf 81373256810629) (lf 95668451147822) (lf 81373256810629) (lf 81373256810629)) (node (lf 8633913990596238000266) (lf 954868685662224448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855771) (lf 945860936517435434) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 1044916484390125588) (lf 2056415) (lf 2056415))) (node (node (lf 1171591) (lf 11275206680) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925158) (lf 981884780768084022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 990900782491205702) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 108856349327396) (lf 3162411) (lf 3162411))) (node (node (lf 3959660571) (lf 819747501627588636) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 12818571300) (lf 1597507) (lf 1597507)) (node (lf 1639378441399517284) (lf 8707529810309797806088) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473751) (lf 118759201587248) (lf 3473751) (lf 3473751))) (node (node (lf 6509830169) (lf 819750800967778350) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 122605479165972) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 972858892767887372) (lf 7986798647) (lf 7986798647)) (node (lf 95668450738200) (lf 118760543928388) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 13356032135) (lf 1135014320964337722) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 116559776251988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718556701) (lf 134153237332016) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 1044916484390289428) (lf 8657969217) (lf 8657969217))) (node (node (lf 10403094675) (lf 837765192095219736) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 981886981401952314) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449944167) (lf 1098989367538212938) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 134154915053604) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 94568469954588) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 891787499385962504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407344877742) (lf 9002758780282980319240) (lf 131407344877742) (lf 131407344877742)) (node (lf 3162467) (lf 129749620391984) (lf 3162467) (lf 3162467))) (node (node (lf 1368103) (lf 105564391194688) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 1098983322371915796) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 945832893065068556) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 878297595318222876) (lf 1062970465587003460) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1138821) (lf 11275624560) (lf 1044953874362597450) (lf 1138821)) (node (lf 128105521160359) (lf 837765199745728558) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311441748167) (lf 120959097602084) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619436) (lf 990910674673303564) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11476787339) (lf 119859854639194) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 7822284274044454305838) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 1062954527768805432) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 118758396182564) (lf 3326221) (lf 3326221))) (node (node (lf 14295474325) (lf 1135009369000722456) (lf 14295474325) (lf 14295474325)) (node (lf 16980074669) (lf 1135012667535917120) (lf 16980074669) (lf 16980074669)) (node (lf 8121098345) (lf 1044956072647655516) (lf 8121098345) (lf 8121098345)) (node (lf 3162439) (lf 118758664699946) (lf 3162439) (lf 3162439))) (node (node (lf 778273) (lf 8043735265026314502172) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 105012756250636) (lf 15772377291) (lf 15772377291)) (node (lf 16846332147) (lf 8560117987306438590472) (lf 16846332147) (lf 16846332147)) (node (lf 3252619) (lf 118759201734706) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 11543511075) (lf 9003074078436385194076) (lf 1409359877)) (node (lf 96218878664843) (lf 100067101769782) (lf 96218878664843) (lf 96218878664843)) (node (lf 1777878) (lf 1044940128051331110) (lf 1777878) (lf 1777878)) (node (lf 1007735) (lf 1098959680723779604) (lf 1007735) (lf 1007735))) (node (node (lf 10537246853) (lf 85769423388696) (lf 10537246853) (lf 10537246853)) (node (lf 2007189) (lf 864791189248278582) (lf 2007189) (lf 2007189)) (node (lf 1876131) (lf 127556167467076) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 118759201587236) (lf 3522847) (lf 3522847))) (node (node (lf 31337759301653) (lf 117655261069336) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564859) (lf 1135023662652325972) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 7305541231908302716936) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 8117459198623085019178) (lf 3440975) (lf 3440975))) (node (node (lf 1826971) (lf 95669055717422) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 1098983321835044876) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1044953869933412360) (lf 16980549875) (lf 16980549875)) (node (lf 3506559) (lf 8560199078488010473528) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764803079) (lf 1135002774548742190) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 105564659908672) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224371956933029609626) (lf 1062954526829281322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 7305739396888977145876) (lf 1958111) (lf 1958111))) (node (node (lf 1171597) (lf 100067101294616) (lf 1171597) (lf 1171597)) (node (lf 1515577) (lf 100063612108854) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1062958376529264710) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 127550328700964) (lf 3359023) (lf 3359023))) (node (node (lf 6107127819) (lf 92369446633500) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 860264503768612872) (lf 680003) (lf 680003)) (node (lf 15906676909) (lf 828737101985251336) (lf 15906676909) (lf 15906676909)) (node (lf 3490139) (lf 909828284765110320) (lf 3490139) (lf 3490139))) (node (node (lf 1581217) (lf 95668786692142) (lf 1581217) (lf 1581217)) (node (lf 8929188018558074372242) (lf 909808494965243924) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 76970377641996) (lf 16577880247) (lf 16577880247)) (node (lf 119859854393368) (lf 118760812396612) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 1677795333) (lf 105559559241763) (lf 1677795333) (lf 1677795333)) (node (lf 131403384971431) (lf 117659287879766) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853205) (lf 891810589130145842) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 95665565057048) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1135009369001230394) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6912794663) (lf 990907373118521426) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 1099008059235991588) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875817996) (lf 783712105122873372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 118756383383560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 972870987127537672) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211625) (lf 1044943972181000240) (lf 3211625) (lf 3211625))) (node (node (lf 10847144912193109418018) (lf 105564391473216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 134704738771155) (lf 12818186276) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615707) (lf 972875385442549772) (lf 8389615707) (lf 8389615707)) (node (lf 107212853329948) (lf 1099008059235991620) (lf 107212853329948) (lf 107212853329948))))) (node (node (node (node (lf 1138823) (lf 138551552704636) (lf 9003074068540780544074) (lf 1138823)) (node (lf 127555698237606) (lf 963865989312331822) (lf 127555698237606) (lf 127555698237606)) (node (lf 119311441649815) (lf 127550328922148) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599021) (lf 8707908114877520871436) (lf 16980599021) (lf 16980599021))) (node (node (lf 7453250302387237781643) (lf 138551552344160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 95665565319214) (lf 12550824083) (lf 12550824083)) (node (lf 12987084341976450695200) (lf 108858027065412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 118758664650788) (lf 3277077) (lf 3277077))) (node (node (lf 1677910035) (lf 105559559241752) (lf 1677910035) (lf 1677910035)) (node (lf 2072769) (lf 116554675683406) (lf 2072769) (lf 2072769)) (node (lf 128108541542568) (lf 1098999268176199772) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342663) (lf 828755794488393770) (lf 3342663) (lf 3342663))) (node (node (lf 188431) (lf 9298113862040845713436) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 891789698409218060) (lf 1941707) (lf 1941707)) (node (lf 16577880243) (lf 990866690986770440) (lf 16577880243) (lf 16577880243)) (node (lf 3506553) (lf 1098997068280528946) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 11543642179) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498123) (lf 102266124746810) (lf 129204227498123) (lf 129204227498123)) (node (lf 67626072694859) (lf 105014769352746) (lf 67626072694859) (lf 67626072694859)) (node (lf 974943) (lf 972870987932844052) (lf 974943) (lf 974943))) (node (node (lf 1286285) (lf 95668786282520) (lf 1286285) (lf 1286285)) (node (lf 30239992635415) (lf 864791191529979958) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 134153237332036) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 101159633616932) (lf 3260709) (lf 3260709))) (node (node (lf 10330320810210796666888) (lf 7516979224) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953509409) (lf 1135026961187078234) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846250187) (lf 8707493781512778776584) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 972888581595545642) (lf 3162451) (lf 3162451))) (node (node (lf 1564815) (lf 11544100942) (lf 1564815) (lf 1564815)) (node (lf 102158438002440724053245970) (lf 860278798225293332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 8707908112678497615880) (lf 16443547861) (lf 16443547861)) (node (lf 107215269134371) (lf 1044953873154637880) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 9597689991) (lf 107214598307894) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 119858310889550) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 105015708942384) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 8117396136133673811988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319049) (lf 116559775957016) (lf 1319049) (lf 1319049)) (node (lf 66524816023577) (lf 7822284280641524072506) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564549) (lf 945866978798223434) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 1044943972181000228) (lf 3162419) (lf 3162419))) (node (node (lf 12550643867) (lf 819749700650844188) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 105012487553032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211047) (lf 990866690986508296) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 1044936275599491120) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 963870387090407478) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 118760074805268) (lf 51132995625029) (lf 51132995625029)) (node (lf 1112522164304265398) (lf 1062926485121433612) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 13087146008) (lf 990907372917112900) (lf 13087146008) (lf 13087146008)))) (node (node (node (lf 92368171745412) (lf 107215269593152) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 1135026964408533082) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853149) (lf 1044940128856637490) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 972892978165727252) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 100060793061400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 8043735284817523802176) (lf 12550758555) (lf 12550758555)) (node (lf 15638257831) (lf 1098993770618060882) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 972878685722312742) (lf 3408193) (lf 3408193))) (node (node (lf 121506572230805) (lf 819740901605031964) (lf 121506572230805) (lf 121506572230805)) (node (lf 7046995977) (lf 1044909887320743944) (lf 7046995977) (lf 7046995977)) (node (lf 111225898279995991999184944) (lf 828737101985349640) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3342701) (lf 1062964968028782640) (lf 3342701) (lf 3342701))) (node (node (lf 96218610196615) (lf 116559507619924) (lf 96218610196615) (lf 96218610196615)) (node (lf 134705007239381) (lf 12818350116) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980599003) (lf 891789696731480076) (lf 16980599003) (lf 16980599003)) (node (lf 107212853477404) (lf 8707773038774536716358) (lf 107212853477404) (lf 107212853477404)))))) (node (node (node (node (node (lf 155653) (lf 95668787241006) (lf 1098997069622706246) (lf 155653)) (node (lf 127005875364007) (lf 11275206752) (lf 127005875364007) (lf 127005875364007)) (node (lf 990910679573217428) (lf 111063492804644) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16846119099) (lf 1062926485121695756) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885804043) (lf 981901280086278228) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154990) (lf 138550008840304) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16980353181) (lf 891817741928415288) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1062968269248233492) (lf 3449251) (lf 3449251))) (node (node (lf 10182981044251920580612) (lf 100063611633688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581243) (lf 963875879816708160) (lf 1581243) (lf 1581243)) (node (lf 15503777959) (lf 122610312216668) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1062940778772856870) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 7822284264148849655836) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 666609717040283660) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1044909887320358920) (lf 7852679251) (lf 7852679251)) (node (lf 3482023) (lf 1044956066809086000) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 102266124656698) (lf 1044956074325377116) (lf 1335435)) (node (lf 1400875) (lf 1135002775152721966) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 105014501081126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527069) (lf 801722100888141844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 147336437276682) (lf 783712100156669976) (lf 147336437276682) (lf 147336437276682)) (node (lf 16443187379) (lf 95665565466670) (lf 16443187379) (lf 16443187379)) (node (lf 876647) (lf 115455096930372) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 115454224236580) (lf 3490073) (lf 3490073))) (node (node (lf 5838921751) (lf 7516831768) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671697289372) (lf 963886874932985940) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7449976939) (lf 1099005860212703327) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 909820588183814186) (lf 3162443) (lf 3162443))) (node (node (lf 1319063) (lf 9298140883638609985564) (lf 1319063) (lf 1319063)) (node (lf 1941725) (lf 118760074739724) (lf 1941725) (lf 1941725)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 1044936275599589432) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 864786796906020910) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 102266125090874) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003542139083) (lf 122606955561002) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 945837291111579668) (lf 2105567) (lf 2105567))) (node (node (lf 5301723143) (lf 116559507521560) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 954863183003811894) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 945864786217418822) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 1044936275599491108) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 138546787581976) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 138546787582048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930661) (lf 7305577260705321746440) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391829) (lf 8707908131370195288106) (lf 3391829) (lf 3391829))) (node (node (lf 4362346525) (lf 11544100976) (lf 4362346525) (lf 4362346525)) (node (lf 118211795902611) (lf 860288693830090772) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479)) (node (lf 13087604760) (lf 9003074058645175894072) (lf 13087604760) (lf 13087604760)))) (node (node (node (lf 13355835527) (lf 981891933633462330) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 981901278542774356) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057749) (lf 14497079344) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 945837291111743508) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570207763) (lf 11543707672) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897448) (lf 9298023806540972556346) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443613413) (lf 1062960575552520266) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 120960775323684) (lf 3359031) (lf 3359031))) (node (node (lf 14698111115) (lf 981879287236476956) (lf 14698111115) (lf 14698111115)) (node (lf 5839052807) (lf 105012487815176) (lf 5839052807) (lf 5839052807)) (node (lf 7449731119) (lf 972868788104249352) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 14496071728) (lf 3490145) (lf 3490145))) (node (node (lf 160535408844834) (lf 864793394311331898) (lf 160535408844834) (lf 160535408844834)) (node (lf 64327135158293) (lf 1044916484390510612) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 828739301008605196) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 94568469520412) (lf 129756868476996) (lf 94568469520412) (lf 94568469520412))))) (node (node (node (node (lf 155659) (lf 11275075619) (lf 9003074066341757288518) (lf 155659)) (node (lf 8486322021408760414342) (lf 138549740404848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 14497079332) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 8707754992490189996044) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10403029131) (lf 117660831383638) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 7822257252446690033710) (lf 63225878470707) (lf 63225878470707)) (node (lf 778327) (lf 990896933730746424) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 102261024309272) (lf 14295408787) (lf 14295408787)) (node (lf 1532061) (lf 981890279936835648) (lf 1532061) (lf 1532061)) (node (lf 66528037642341) (lf 134154915668084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 9003074048749571244070) (lf 3260741) (lf 3260741))) (node (node (lf 8117288054694580748428) (lf 864776898415689756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 860280996711710732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332435) (lf 7305739390291907379208) (lf 8255332435) (lf 8255332435)) (node (lf 3277173) (lf 1099008059235991600) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7158066364012550996100) (lf 107215270019136) (lf 1099005866923688040) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 954863188104085558) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564376788) (lf 945860936248999974) (lf 14564376788) (lf 14564376788)) (node (lf 9445872513900345131228) (lf 118757188206612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11610988683) (lf 954848888546885656) (lf 11610988683) (lf 11610988683)) (node (lf 1515669) (lf 7822257256844736544822) (lf 1515669) (lf 1515669)) (node (lf 1925349) (lf 120959097602116) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 129749620228132) (lf 3522845) (lf 3522845))) (node (node (lf 14429642887) (lf 116554675683352) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 116555749523540) (lf 516151) (lf 516151)) (node (lf 8255266891) (lf 630578717038575624) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 1062942977796112426) (lf 3342667) (lf 3342667))) (node (node (lf 1269911) (lf 85769960947740) (lf 1269911) (lf 1269911)) (node (lf 129757137682572) (lf 1044912086343999500) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867093) (lf 972892977360420872) (lf 68727597867093) (lf 68727597867093)) (node (lf 3383707) (lf 8117459206319666413624) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 107214061436974) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 963875884916981824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675210) (lf 118760074985514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 1062930883168043028) (lf 2056383) (lf 2056383))) (node (node (lf 1433743) (lf 11275272216) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925142) (lf 100063075106870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 990900776048754758) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 111055641018404) (lf 3195179) (lf 3195179))) (node (node (lf 6107144219) (lf 864783497901375516) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 105015709261880) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 9002677715489687502856) (lf 16980484331) (lf 16980484331)) (node (lf 3490135) (lf 1044932977064558640) (lf 3490135) (lf 3490135))) (node (node (lf 6510092321) (lf 837765199477293102) (lf 6510092321) (lf 6510092321)) (node (lf 120410953375891) (lf 891817739512496148) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575)) (node (lf 107214597963800) (lf 990900775847247940) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 7305658333200028598407) (lf 107215269249088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 1135023665873649748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12839492374438441861204) (lf 134148203995184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657838145) (lf 1098959680724041748) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013707411) (lf 954858784151683096) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 102262098362426) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047274567) (lf 118761350226002) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1044956066809085988) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 1135001674567352348) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200121538) (lf 909801897895477256) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856946225) (lf 765686708007419912) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260771) (lf 134148203774000) (lf 3260771) (lf 3260771))) (node (node (lf 56628540203047) (lf 954868685393788992) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327135043605) (lf 1099000914557960212) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 118756651433996) (lf 2056315) (lf 2056315)) (node (lf 878301993364799516) (lf 1098999263142838340) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1204357) (lf 11275206723) (lf 1098997069891141706) (lf 1204357)) (node (lf 128104447402121) (lf 864786797510000686) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804250415315) (lf 120952655151140) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619420) (lf 1044953870201847820) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11476885643) (lf 1135026965952036954) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 864786792409727022) (lf 12550856883) (lf 12550856883)) (node (lf 1585337444088922204) (lf 1062950674377728056) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178773) (lf 1062940778772611108) (lf 3178773) (lf 3178773))) (node (node (lf 14295408773) (lf 105558351282200) (lf 14295408773) (lf 14295408773)) (node (lf 16980074653) (lf 105561170247744) (lf 16980074653) (lf 16980074653)) (node (lf 13282196226605860044900) (lf 1044956066809110620) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 1044928579018031146) (lf 3211591) (lf 3211591))) (node (node (lf 221207) (lf 954848889352650780) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 76972189843468) (lf 14698504331) (lf 14698504331)) (node (lf 16443662547) (lf 891787497708224520) (lf 16443662547) (lf 16443662547)) (node (lf 3375481) (lf 1098976173398458418) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 11544060000) (lf 9003074085033454960744) (lf 2483101701)) (node (lf 129204361732267) (lf 100067101835318) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777876) (lf 1062954526560845862) (lf 1777876) (lf 1777876)) (node (lf 1007727) (lf 6789149498030877360148) (lf 1007727) (lf 1007727))) (node (node (lf 11610988677) (lf 85769960259608) (lf 11610988677) (lf 11610988677)) (node (lf 134152768077972) (lf 7822284278442500816950) (lf 134152768077972) (lf 134152768077972)) (node (lf 1925351) (lf 127550328922180) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1044932977064558628) (lf 3178789) (lf 3178789))) (node (node (lf 31337759301641) (lf 119853210615832) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 1135023662652391508) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 972854494452875272) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 8560181056392919564330) (lf 3457359) (lf 3457359))) (node (node (lf 1237135) (lf 100067102228534) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 1098955282677751820) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 1062968268442927112) (lf 16443662549) (lf 16443662549)) (node (lf 13086515224) (lf 972892980581646392) (lf 13086515224) (lf 13086515224)))) (node (node (node (lf 2617368583) (lf 1135014320159031342) (lf 2617368583) (lf 2617368583)) (node (lf 15906218125) (lf 105564659974208) (lf 15906218125) (lf 15906218125)) (node (lf 9224371956382669815962) (lf 1098983323848310826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 7453313349478921994260) (lf 1958079) (lf 1958079))) (node (node (lf 1171593) (lf 102266124582936) (lf 1171593) (lf 1171593)) (node (lf 35737953558553) (lf 1135007169977909302) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 129749620391972) (lf 3178801) (lf 3178801))) (node (node (lf 6107389979) (lf 92369446699036) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 630578720997998600) (lf 1630403) (lf 1630403)) (node (lf 16980484269) (lf 74771354386440) (lf 16980484269) (lf 16980484269)) (node (lf 3244381) (lf 945857082320945200) (lf 3244381) (lf 3244381))) (node (node (lf 303139) (lf 95668786823214) (lf 303139) (lf 303139)) (node (lf 8929206032956583854226) (lf 945860935041040404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 891789696731217932) (lf 16577781975) (lf 16577781975)) (node (lf 13087014936) (lf 990902974870536260) (lf 13087014936) (lf 13087014936)))) (node (node (node (lf 1188963496369373188) (lf 105559559266368) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 1135024765385277526) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103053766869) (lf 945860937054306354) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1135002771930857496) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 105559559356480) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040927463) (lf 1044950575089516626) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 7453250308979743342630) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875768844) (lf 7084369465202851627036) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7047012421) (lf 990896930509520904) (lf 7047012421) (lf 7047012421)) (node (lf 70926084186161) (lf 8117333079141820743688) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178861) (lf 945866977925742640) (lf 3178861) (lf 3178861))) (node (node (lf 10847144907794593103878) (lf 105564391538752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530389) (lf 105015306240036) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615675) (lf 828739301813977100) (lf 8389615675) (lf 8389615675)) (node (lf 954870333855924252) (lf 972888583474593862) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 1204359) (lf 95669054717987) (lf 990910679370924114) (lf 1204359)) (node (lf 127554691580040) (lf 981880387821846574) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116164807) (lf 129755190755364) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599005) (lf 9003056020057410568204) (lf 16980599005) (lf 16980599005))) (node (node (lf 1155085) (lf 13087211632) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 954858784957300782) (lf 16308920467) (lf 16308920467)) (node (lf 1585337444088922144) (lf 111063492804676) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293461) (lf 97859890708516) (lf 3293461) (lf 3293461))) (node (node (lf 1677910023) (lf 105560632983576) (lf 1677910023) (lf 1677910023)) (node (lf 16980123821) (lf 117654187327566) (lf 16980123821) (lf 16980123821)) (node (lf 128108541542568) (lf 1098999263142862940) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375433) (lf 7453313361573549899818) (lf 3375433) (lf 3375433))) (node (node (lf 778263) (lf 963856088607408156) (lf 778263) (lf 778263)) (node (lf 1663117) (lf 909832137485139980) (lf 1663117) (lf 1663117)) (node (lf 16846315731) (lf 1044909887320522760) (lf 16846315731) (lf 16846315731)) (node (lf 3539321) (lf 891813885987291192) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 13087637616) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 963872586382098490) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 9002776801278559600660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1417357) (lf 100066832859160) (lf 1417357) (lf 1417357)) (node (lf 65424633258023) (lf 864791192066850870) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 134148203995204) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 891813885987192868) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345598996) (lf 8053850136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 70922862534705) (lf 1135026961187209306) (lf 70922862534705) (lf 70922862534705)) (node (lf 16846250155) (lf 9002641686692668473352) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 8560199070791429079082) (lf 3227987) (lf 3227987))) (node (node (lf 1826959) (lf 116559776645204) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980628) (lf 9003056017858387312648) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 13087014947) (lf 1062968271664152632) (lf 13087014947) (lf 13087014947)))) (node (node (node (lf 10134560903) (lf 107214598438966) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 11543511118) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332555816989) (lf 12818350128) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 8560117993903508357140) (lf 8658067569) (lf 8658067569))) (node (node (lf 87970460827784) (lf 117659287601176) (lf 87970460827784) (lf 87970460827784)) (node (lf 12953526455) (lf 7896071256936496496698) (lf 12953526455) (lf 12953526455)) (node (lf 7852564517) (lf 118760813355082) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 1062958370958917668) (lf 3195187) (lf 3195187))) (node (node (lf 14698127515) (lf 837764099160358940) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 74773166325768) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1044909887320260616) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 1098979471933243440) (lf 3375457) (lf 3375457))) (node (node (lf 1368227) (lf 100066833203254) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 122610043224084) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393833) (lf 747674508521160716) (lf 66528440393833) (lf 66528440393833)) (node (lf 8053612568) (lf 1044950569250865220) (lf 8053612568) (lf 8053612568)))) (node (node (node (lf 1138699) (lf 1135014321366990912) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 11543642208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103053766813) (lf 1062954527366152242) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 8117513229723985657876) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 954863182198259736) (lf 1220629) (lf 1220629)) (node (lf 16845856939) (lf 954868680561950784) (lf 16845856939) (lf 16845856939)) (node (lf 16040911047) (lf 1098993765584724050) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 891803990382641190) (lf 3440961) (lf 3440961))) (node (node (lf 10537361549) (lf 819740902141902876) (lf 10537361549) (lf 10537361549)) (node (lf 180326886850628) (lf 1062924286098661384) (lf 180326886850628) (lf 180326886850628)) (node (lf 13577380161132323242032) (lf 74771354484744) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3285391) (lf 1098993765584617520) (lf 3285391) (lf 3285391))) (node (node (lf 127005338443943) (lf 116559507750996) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510599237781) (lf 6375899172) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846315739) (lf 909804095509397516) (lf 16846315739) (lf 16846315739)) (node (lf 107212853674012) (lf 972892981521170502) (lf 107212853674012) (lf 107212853674012)))))) (node (node (node (node (node (lf 286725) (lf 105564391891008) (lf 8707854103567829532742) (lf 286725)) (node (lf 6715398561535624495238) (lf 11275272288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098997070630109332) (lf 111057050353700) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9298289549712696230074) (lf 1098955282677530636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033287691) (lf 116561319559252) (lf 5033287691) (lf 5033287691)) (node (lf 167133284016174) (lf 138550008840312) (lf 167133284016174) (lf 167133284016174)) (node (lf 1135028616763703452) (lf 945860937456959544) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3383707) (lf 1098997066267262996) (lf 3383707) (lf 3383707))) (node (node (lf 10182981046450943836164) (lf 1135007169977434136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953542829) (lf 963875880890449984) (lf 12953542829) (lf 12953542829)) (node (lf 9076870068535266164902) (lf 127557845188703) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 1098969576328691750) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 7896071240443822080028) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 105012755988492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 1062924286098276360) (lf 7852679219) (lf 7852679219)) (node (lf 3506545) (lf 1098999263142838320) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597579) (lf 105564659515427) (lf 1062970472834891868) (lf 1597579)) (node (lf 32438747488267) (lf 837769597792239670) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061472918) (lf 91265841004582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549869) (lf 828743699055018004) (lf 16980549869) (lf 16980549869))) (node (node (lf 1206980094170578948) (lf 819740897712504856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466517) (lf 1135002771931267118) (lf 1466517) (lf 1466517)) (node (lf 942183) (lf 122609640030276) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 14495907876) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 8053702680) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 981901273442500692) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 1099008064269221996) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 118758664863786) (lf 3195211) (lf 3195211))) (node (node (lf 1319055) (lf 85769423945756) (lf 1319055) (lf 1319055)) (node (lf 1810573) (lf 118756651819020) (lf 1810573) (lf 1810573)) (node (lf 68727597867123) (lf 9002902895471056437256) (lf 68727597867123) (lf 68727597867123)) (node (lf 3416479) (lf 1062950674377506872) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 864786790463569966) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 1135009372222488634) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003407855819) (lf 891817740988891178) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 118757188304916) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 117659019165720) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 954863184614424630) (lf 135802102669479) (lf 135802102669479)) (node (lf 1597603) (lf 945864779774967878) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 1062950674377408548) (lf 3309863) (lf 3309863))) (node (node (lf 1946378259) (lf 94569275555868) (lf 1946378259) (lf 1946378259)) (node (lf 17248559289) (lf 138546787582064) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 9003074050948594499626) (lf 3359063) (lf 3359063))) (node (node (lf 6509830173) (lf 11544100984) (lf 6509830173) (lf 6509830173)) (node (lf 133605361361107) (lf 105013293121556) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 666609715228344332) (lf 8121147447) (lf 8121147447)) (node (lf 11544059928) (lf 909835981346619460) (lf 11544059928) (lf 11544059928)))) (node (node (node (lf 11208417415) (lf 107214866743354) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810447) (lf 116559776055380) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332555767837) (lf 120959097602096) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 118757188468756) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570453523) (lf 138550008840216) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 102261024473146) (lf 1531963) (lf 1531963)) (node (lf 134156258181349) (lf 1062960569982378058) (lf 134156258181349) (lf 134156258181349)) (node (lf 3424567) (lf 127557845188644) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 94568469757980) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 74773166587912) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 8117315064743311228936) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 120952453627952) (lf 3514795) (lf 3514795))) (node (node (lf 1315106069256880132) (lf 102265856589882) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045637) (lf 1062954525352886292) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 76970377740300) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 107213927710748) (lf 134154915053636) (lf 107213927710748) (lf 107213927710748))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11275624544) (lf 972892981789605962) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 138549740404856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 14496292900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 972892977628856332) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476770955) (lf 1135024766928781398) (lf 11476770955) (lf 11476770955)) (node (lf 11289668611578869858322) (lf 837765196256067630) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 778319) (lf 1044940129259290680) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 102262098051096) (lf 10537312389) (lf 10537312389)) (node (lf 2072763) (lf 105560633245760) (lf 2072763) (lf 2072763)) (node (lf 7584161893) (lf 134154915053663) (lf 7584161893) (lf 7584161893)) (node (lf 3293509) (lf 828755793683021866) (lf 3293509) (lf 3293509))) (node (node (lf 270359) (lf 9298023790048298139676) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 860285394758287372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 972878683709046792) (lf 7718199347) (lf 7718199347)) (node (lf 3309941) (lf 828760192534904882) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1089541) (lf 117660831809622) (lf 1099008065946943596) (lf 1089541)) (node (lf 10994736881380117200906) (lf 963870387358842934) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564376788) (lf 118760074952742) (lf 14564376788) (lf 14564376788)) (node (lf 1056887) (lf 1044916484390027284) (lf 1056887) (lf 1056887))) (node (node (lf 1155211) (lf 981870486713761816) (lf 1155211) (lf 1155211)) (node (lf 2007225) (lf 837769592691966006) (lf 2007225) (lf 2007225)) (node (lf 1990885) (lf 120952655151172) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 134148203610148) (lf 3359007) (lf 3359007))) (node (node (lf 14429905047) (lf 116555749425176) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 116556286394452) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 630578717843881992) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 7453376411968333201450) (lf 3359055) (lf 3359055))) (node (node (lf 1269903) (lf 1134992876326748188) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 1062954524816015372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316500) (lf 8117513223126915891208) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3408255) (lf 8560181064089500958776) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1006706695) (lf 95668451344430) (lf 1006706695) (lf 1006706695)) (node (lf 11611234445) (lf 981890283426496576) (lf 11611234445) (lf 11611234445)) (node (lf 8191345281055680184474) (lf 990896932791222314) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 1098959680723877908) (lf 2023663) (lf 2023663))) (node (node (lf 11745222795) (lf 138549740404760) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 100063611977782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 1044943978019749958) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 115454224400420) (lf 3309867) (lf 3309867))) (node (node (lf 3959644179) (lf 954855490448949276) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 12818571332) (lf 581699) (lf 581699)) (node (lf 15906726061) (lf 747672307484622856) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 101159633616944) (lf 3359067) (lf 3359067))) (node (node (lf 1319069) (lf 864786797241565230) (lf 1319069) (lf 1319069)) (node (lf 8929206034056162730178) (lf 891794096455729172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113038991888536552793096246) (lf 76969035464716) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 107214866432024) (lf 1062958370958917700) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 117659287683158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839366271999406669852) (lf 105015306387506) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050817) (lf 7748524305053594992660) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161191059) (lf 95663954444312) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 102262635233338) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047274535) (lf 122610043732050) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1062977062656868388) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 7822203199355556839452) (lf 51129237020685) (lf 51129237020685)) (node (lf 117661100425350) (lf 945860934235734024) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856913457) (lf 7305676339897124077576) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309923) (lf 118760543928368) (lf 3309923) (lf 3309923))) (node (node (lf 56628540137479) (lf 963875884648546368) (lf 56628540137479) (lf 56628540137479)) (node (lf 12544308438262509764628) (lf 105014500835364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615731) (lf 1044912086343614476) (lf 8389615731) (lf 8389615731)) (node (lf 878304192388087836) (lf 1062977062656868420) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1335429) (lf 11275624568) (lf 8560280153176907939914) (lf 1335429)) (node (lf 128105521160329) (lf 95669054980142) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441748119) (lf 122610311200804) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227553884) (lf 1062968268711362572) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13624369291) (lf 13087146080) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 864786793483468846) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348640) (lf 1098983324787834936) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195157) (lf 93461709930532) (lf 3195157) (lf 3195157))) (node (node (lf 954848892909928580) (lf 954868679756480536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581229) (lf 1135012667536048192) (lf 1581229) (lf 1581229)) (node (lf 15638249700) (lf 1062970471157170268) (lf 15638249700) (lf 15638249700)) (node (lf 3227975) (lf 7453286339975785627690) (lf 3227975) (lf 3227975))) (node (node (lf 221199) (lf 954848890426392604) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 122604942295052) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 909801896486141960) (lf 16443662515) (lf 16443662515)) (node (lf 3424633) (lf 8560235103986494619698) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 11543642147) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 1135007173199233078) (lf 102815948431499) (lf 102815948431499)) (node (lf 1794139) (lf 1098983323579875366) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 6789167512429386874900) (lf 1007711) (lf 1007711))) (node (node (lf 1155205) (lf 1134992876326060056) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 8043645207327418089526) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 129755190755396) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1062947375842476068) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 119854821228568) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 119854284406874) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 8117197971152999383048) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 8707755008982864412714) (lf 3490127) (lf 3490127))) (node (node (lf 1564823) (lf 102266125484090) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222141603906) (lf 105013292859412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 1098997065461956616) (lf 139104664461525) (lf 139104664461525)) (node (lf 107212852977692) (lf 9002956965054864048184) (lf 107212852977692) (lf 107212852977692)))) (node (node (node (lf 2617434119) (lf 878307492667850806) (lf 2617434119) (lf 2617434119)) (node (lf 129753983303820) (lf 1135012670757371968) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810525) (lf 1098971775352168490) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 7748461254658811691028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1155209) (lf 105564659515416) (lf 1155209) (lf 1155209)) (node (lf 66524816023607) (lf 1135007169977974838) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 1098987173548294214) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 134148203773988) (lf 3211569) (lf 3211569))) (node (node (lf 10537361555) (lf 1134999475544096796) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 891787497707962376) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3277149) (lf 118759604289584) (lf 3277149) (lf 3277149))) (node (node (lf 319523) (lf 95668786888750) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 945837291984273428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 118756651335692) (lf 16577781943) (lf 16577781943)) (node (lf 7516479512) (lf 1044946171204288580) (lf 7516479512) (lf 7516479512)))) (node (node (node (lf 11342520455) (lf 107215269396544) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 119858310938714) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733455517) (lf 118760075051058) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 972888580119150612) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 837769590141796376) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 105561169969216) (lf 12550824107) (lf 12550824107)) (node (lf 16577798375) (lf 1044950569250971730) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 891803990382477350) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 990866691188293640) (lf 4765294601) (lf 4765294601)) (node (lf 70926084153393) (lf 8560054936911655288840) (lf 70926084153393) (lf 70926084153393)) (node (lf 3244397) (lf 118760812396592) (lf 3244397) (lf 3244397))) (node (node (lf 10847144912192639614982) (lf 1135012670488936512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134705007206611) (lf 105015708942372) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332443) (lf 972878683977482252) (lf 8255332443) (lf 8255332443)) (node (lf 963877533110681628) (lf 8117477228414757322822) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 1335431) (lf 95669055676462) (lf 1098997070428012626) (lf 1335431)) (node (lf 1044936279962468488) (lf 95669055127598) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211661586583) (lf 134153237332004) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050869) (lf 9003074034455920082956) (lf 17249050869) (lf 17249050869))) (node (node (lf 1206980094170578948) (lf 138551552344184) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 954858786031042606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843877) (lf 111057050353732) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 101158828245028) (lf 3326229) (lf 3326229))) (node (node (lf 3691192343) (lf 105561169854488) (lf 3691192343) (lf 3691192343)) (node (lf 1417373) (lf 119853210615886) (lf 1417373) (lf 1417373)) (node (lf 15638249640) (lf 1062977068226936936) (lf 15638249640) (lf 15638249640)) (node (lf 3424585) (lf 972878685990748202) (lf 3424585) (lf 3424585))) (node (node (lf 516111) (lf 981870487116922908) (lf 516111) (lf 516111)) (node (lf 15906611403) (lf 909804096918732812) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 1062924286098440200) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 945857082321043512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 11544060024) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 981886984891613242) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 828743699055116308) (lf 2105595) (lf 2105595))) (node (node (lf 10537246853) (lf 102265856147480) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258007) (lf 9298023804341949300790) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 134155384815684) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 945857082320945188) (lf 3326245) (lf 3326245))) (node (node (lf 10330428896601853558792) (lf 138546787385368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238511067168) (lf 1135026961187274842) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772246187) (lf 666607514057605128) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 9002920928561263624234) (lf 3277139) (lf 3277139))) (node (node (lf 8191210140627507527822) (lf 117659288272982) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020456222074355730) (lf 105013292957716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543)) (node (lf 13087211555) (lf 1098997068683182136) (lf 13087211555) (lf 13087211555)))) (node (node (node (lf 11208302727) (lf 107214598504502) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 11543707726) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605909) (lf 6375899184) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 8707691946493453205524) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 119858310889496) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 864793389479493690) (lf 12416639145) (lf 12416639145)) (node (lf 6778560549) (lf 118760812568650) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 118760812396580) (lf 3277107) (lf 3277107))) (node (node (lf 12550627475) (lf 864785696924631068) (lf 12550627475) (lf 12550627475)) (node (lf 5839118407) (lf 747672311309844488) (lf 5839118407) (lf 5839118407)) (node (lf 7584210991) (lf 1062924286098178056) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 108856349327408) (lf 3408225) (lf 3408225))) (node (node (lf 1400995) (lf 100066833334326) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 990896931314827284) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393785) (lf 972868788372684812) (lf 66528440393785) (lf 66528440393785)) (node (lf 13087211544) (lf 1098993765584617540) (lf 13087211544) (lf 13087211544)))) (node (node (node (lf 1006739467) (lf 13087014990) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 11543707744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353237) (lf 1098983324385181746) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163))) (node (node (lf 15944596496403) (lf 981884780365135896) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 954868681635692608) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 909818389160558630) (lf 3473729) (lf 3473729))) (node (node (lf 14832345243) (lf 7084387479601361141788) (lf 14832345243) (lf 14832345243)) (node (lf 1477237857080344584) (lf 1098983321566609416) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 13577380161132323209264) (lf 891787497708060680) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3375473) (lf 127557845188656) (lf 3375473) (lf 3375473))) (node (node (lf 100616656707719) (lf 116559507816532) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704738771093) (lf 14965833764) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315707) (lf 945832893065232396) (lf 16846315707) (lf 16846315707)) (node (lf 1135014318951071772) (lf 990910678565617734) (lf 1135014318951071772) (lf 1135014318951071772)))))))
set_option maxRecDepth 524288 in
private def p27875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5e1ab839685970cd416542cf866a0b3a168c33505a10f3e1ac83ce86070ccc181420d83ba0832107c1dd041d092e0ef824a87af0d641eb43d186b20f42103c1dd040d10a62498428884f124c213442589261092164c33505910b3619a82cc853f078414f424d83be09321b9c35506e50dc61aa837086db0d541b6436f86aa0dba1eac35907a9108624984208847124c211445589221152228c49108a1113e248844e88a7124422950c186b2430285bc1df216d131e26390cea0c7124c83141e7866a079a828c1dd20a1428614890a1020d1aa624484990ebe1e9c354832b029641840b980c1013a0372879c13d21e31d84351c7990d4509f6103820d09fe09f23a6c7670e991b9e3cc86e6a1df1c3c3c750ed8d3a1e3a13bc65704ee06fa067c0d1019e00b2875c4890cda1262874c66d08ce040c86a909b21c9439e87383e507c2399a873ce7b07da3f621e9c35907a543960e290e3829605c27edc3e51fb5438633290df88ce435486ec1c721b71da40b886ad8e0a1ab2868c1cd21a11276244849ca1b33f8c74183e92049435e3b087978f321e5a86ac489038e119c24c48099012230416b88bc90130b6c16c89d88f8b1f1416d8808a04313ec28c4fed9d163fb41f1902087a716841e949e193c22332869c359080d3df67b68e4f07c63df21e9c0f907a54346244866d093242141a150cf8972008410650cd8a520204254822d0ee21b4637b86d093c327d416a89e0a19703bc1ea50c9a17e430a863cee107b63b42862c493085d430e02f820ca183124424983cea17f140c27f86568523076c14850bd86b203bc1e950bb86b20f4a345c75b0d1542e6023807a8d070d5427c83708413077427d820889e313c42c582bd095207dc3418770a16f14fc04c824a84ff0cdc13f50b584f642ce2b48567099142c68588fe306f23f2a858c37b06ee4002857c65d0c2942b601e8db8845f0764044822e9b73135c1ad470f8eb61c3a34ec75b0d391a261a6816f20d21a24388869f8dee1a7a6d7cdaf1b720f846cd50ab896a12dc30350438a0a410a854c6610681126e24486690935429e01a903aa14b136429481d9010241ac11690a38d961ad2850c6870d291b6e044822c8d0f1e7c36d468589121d1c3a486870d0a1d74399849b03220ec2160c32d05811c260f48708a0f30ca483c509f86aa01941b9509d892604a40168157037d1b4e3d686d2a1371d7c84cc7a70d51082e0ee820aa0870774821434986620d22846c14d087d421638087658ece1d9283cc1cd068941ce02480eb005941c62fc815505e13ed60668f9183a60372392c4a9211a152a344c3ed01c6041a33fc095097612e425a824d02be00b233ac6b703d31e84344409189963b047d081d5008607a483c8fbb09c63efc35e867f0e1e42647c885870d6a19d439286db1f4213847de90711bee0d34760804303aa132c25984b1095e12b41ad908501220f641f090731f6a3ec41ea8527086e0e44006808905263c7c173824f0495426683c8fbb1f42138c1a68fbf20d20a9c72c50978eee1ae2839c3ed07ce0f8472c8fb91f6a03bc839509586f63e82849c6110a9541ce25884af07b20f848395091896212ac1b8508f895242363ba879f0ed5422e2b98548a11318441f585b083cb07540f2506b83aa41aa843c5270a9142161a6906906b639641f080ef1f69420e2948548a1030dd47d0507f85f606fa83ec70b0eef1e4c3bb507b82d6045a83ccfa1096212ac1ba837b1f56363c0308370a0ef0e9c6fb467b8cf61e342d850719d8200ec7df81d5099607a41a684cb096212bc35a86bd0cea19fc392870f06b641a41ec83e707c239647dc8fb501de0f5421b84411f62020c293839083cf176409782cc812341c47d880910e1e19fc35e84cb03cd41c683c84cb20e21c3c33f86bd20ed41e601e803720f141c62558027003641c47df84e31f760dd41b88faaa0eb1ad481d5071869a132c1ad83d9095e009c01183e11f6a0f548388fab06ee41d483ccd8f01ae37da83bd03b1d8141d621b834d00fa0dd47dd84e11f7a149c051905d072102461a684cb095e009c01180911bee00f41ad83d920e23eac1ba8fbb09c63efc1f383e11f7241ce7da844107a941c6255906f804e006c1b8506d8e4a1e7c38341e7812237dc01e80991e3e07640f38ec0a0d700ec0f4506989b601041f6835aa0cf0f940728106a0cb13740f450638bb204bc2125061838e068424c86af0f5a1d7282fc6bb0d371df434d505d8e4a1e7c346505b82de02a282cc1210b8a415e0a085e920ab1a943b3879a834f069c0d2827f0c9e0b3a829c32d023e171c16185e90dca1eb43ca505189f6084c16280670419413e293854a81d703ac07481be8d930cdc13e46838d061b2238cc75b0e311dce31e857f0f561eb43bf47138f3e1c92003c6750e250006003800109de07d2365c79f0d951cfe33d873e8cef19dc3b946df8cf61b7a38ac6770e291b7639487930e791b0e36187a10db941363d086c284f30cdc13c504b8d861e8436650498cc61792823ce29055a3aea360c79f0d8104a6094812d0059411609581270059410e035820ca0831bb43d687a286870ca41a1503f80ee01e4016503d86ea0dec6d1503b83aa079a81cc06300ce06fa696cd2d207200c401a8dc0a07334b469f803b1a5534b60198039007e34b281bc1cd0681) (q (ReplayFast.packedGroup 6 0x22da8e1c5f3216947060e58140a37f17142f251bd823e048451751bb823e46ba8dcc0f701e606fa8dbc9e7141a452c4a951b5878210828d9c1d3019a3ed48d68349060a0c5c16e91b304fe017c86184b50496004c03d51b3819a09cc89f91b18026006c03d51af8cca04460e58110a35b1b2413c86430ad20d2417182dd218546ae18b8a7ea353118c1c8415b8666056c0df410b82ba0e4c22940bf890202fc085802ca32304948c851a7830203aa37dc6ef0df546960478535049144460e69110a34717e40aa918d8dda0bca290d18d02e5147e28f84ab0a414686068820304fd4196244812120ca12728cfd18d02e1467609382c8a3371cd43b1410b82ae042c0c6519988ca072c8545197825e109a854d0f52152185285ac65f21694656067827ea31f463c1e0864708a1464e1ac8357089d46462e682c0a31f0f042278425072a04a28a1d1430e651ce63578738a30b0b841a486410c8646128c6c6ab0de51ab63568614a31708cc364518986561bb434082f102320a2c1665187829a10f28c1c1f904f609e43279182a30b07e413f9183836a0b3a8c0c50500d60dca8bfc0a322fb1a4c38846cf8cfa1b3a8bdc06f03d6142411051798132092289dd13b068945de85490f4a2eb14041b95161838e040c8b090d4a2e71d243b051718ea21d7a8b7c34302e645b63558700a2d71d1c3ae849ca13b055c0ac903e8dbf02cc84e4679823a046c14886df0cf145a60ab81590059459e08f8140a2cb1d443985163893a45868788142a2bf1a4c3bd515d8e5e0eba2e8c5d10cad456e2b283ae8b37166c32b426d8aca09b28acc70122af1d9424e50758ce641d28aac14b02e5454e3308342a2a31d848a7c71f0701453632f90f4a297052c2fa82f2a29314d412351478f1a1bea8a2c49d07061c863908762a2871d2420850ffa1fe15f2088c49d21e2050205fc0bf022206328a0c06f03d6087289fc27904fe159c125513d868244ee87e8140a27341141675137818e0ec289ac60508a902d605a80ad00591ea61af85cd024a10422b1c5f502960cac234865f038e12243ae875f0dda42643c682f305e205c40b986170c2a202404085290b0e038c2a487750d961a1c3b5822d0522172c2b1876c8ab71a1c3b582910b96156c3b646ad8d5a1ea2899c1550bf20bca898c05f041544be0908140a25b1a8c0a1512b82ba114a894c14d08c617cc21f512789b244968679123a12e152a890d10f075d447e369826ca23b059c3028452a237040c0b85119838e43d288bc1c5222b19ac1a15113819a1b22888c66d0685443e1c283aca21b1544885c5b70c59442684d8172a20f43fc2bf510589c61472881c7830afd44062ae835f07611e263818788a1ff1e1c24e50fd8d4a1c0287dc35f07011e1e3b28786a1f3159413750f78a82095a866c73f0e1943262f9843ca16b43d430b90a98f1a1d7a849c0bb03191ac638786b0a11b1b4435950898eda1d72832c6810eb9016e02d805d037d14662708518a0c306843b8505b8efa12a2829c5f30f0940de32f8db988d243d24f0c3e11c81206617986f58dea1da2404c61509aa185a354c1c70d5109de19b82768f8b076486647b38912418213ec1dd04f913c60eb84f08f630cdc85a47af83ba43223d6d0e71fcd126633284988f5700e482d47a789aa42223d2c4d521251e8616c90528f3f1f1440c4799901227823c9c32921511e461a68db88d13010434446db8a5e1b6a3c2c48b2119069e0d481a68ecf00fc832475b89ba40ea3a9c4d320750a3e0ed828e83c707540f1434586520d12136c32f04d908ae0ec822a845b076411642c3865a0b0a0fbc1d703ed07ce0eb81f283eb075c0fa41f183ae07c2137c32f04dd0e3e1a8838e85df0cac1774271865e09c2135c32f04d50a4e0ed82928e0b0ca481b434186520d0219fc329067d0d6e1a6835a87770d4c1dd436b869e0daa1dbc353076d0efe1a983be87730d4c1dc443f891610fa1d7c48f075d1abe38286ae8e071c1438146f58e0a1bd2375c7050dd506863b381a08d571d9c35547378ece1cda37bc7670ea51a963b386a4801f1bdc00746bf8dee1afa349c6f70d251b8e37b86e28cfb1d6c33e46918eb61a423a0c75b0e811e0e3c287828e6b1e1439a47218f0a1c823a4c7990e911c7e3cc871e8f1b1e9c3d247518f4e1d423a2c7a70e891bbe3d386ee8edb1eb43b646818f5a1a023a7c7ad0e9d1d1e3d687468e5f1eb439746ed8f5a1bb2372c7ad0dc91df63be878c8eaf1df43ab47558f261d52394c7930e511b663c986d88d1f1e4c34745cf8f42173a36bc7a10dad1dae3cf876a8ce71e7c339473b8f3e1cea31ec7af0c791dc63d9863c8edf1ec431e476d8f5618f22e7c7910b9d12a63b684a88ed71dac25446b38ee212a2358c76f0951068635881a08d5f1acc0d046818d5e0682007c681001d19f633e800e8cf319e400746738ce6003a17ac32b05e90bb619582ec85e30cac17842f386560bca21ec48b0879103e246840e8823123420843b1891e0ec21c6c35107190e461a8839087170d441c543bd86a60ef287ac489093112562448494892f122424b50eb839a43aa861c1dd2185432e1ac90caa0f319b483c422f8a5e08ba834c34d20d1433e26c906aa12301848485071865641c213dc33704f509160ef82448493077c124424783be091a226c4910899) (ReplayFast.packedGroup 6 0x14bc1c74c31806a00cc5db4c2d891e031c0d04c25866a0cdc5f7c50500d6083a5ddc4b50036083a5c5c4d92076425c82743cf984a2e2c61883cf17762fbc1f38c2c97df2fbc61ac04309be30ae1ad87110d7e40ea5c5cbef074a0e9c1cc8c25186a2e2c61580431867433c617c083241930b61598c369853020c90f43cfa4520f3c61b83ed18490f3e91483cf2449308e209806106e50f3e617922b0d6a1c4c91483d906660cdc61283e3185a1654314921918660dd46148413079e42ec21b8441004600746158373096a09346119235811214bc1c8523387b210d2918c413085948be16d8ac6a45b18ac0c58324a457456c5f7522997de00fc61284df24521af481d522997de137c01f92278e1e0d6a912cc3107d23092911c16b0c120c92910c2d913191ba637486a50279487e35e8691014d487619a833105c9486e190832312bd48661ec84e307c630b490bc5950b7948561998335242703e42d0829ea4230ff421a520f83c6483634780a2a4172c5416c8abaa4130ccc19b91faa40f295451482d911ad481652a82d51469480e1998337229143b62c380e321da0a4437086870d3a1e2c08282db0b5d43b616b82d5020a43b42d75201837606a406e51ff899a422a8fec081014d1a3e34786b8a3f7023c12251f98d6e19dc35c877709a615cc2a484a50a2947de01f810520be40ea85ec413217947d620991f389f20dca8f8c58f01ce0eea8f7d03b0b5e47b63be86baa3d7161c2d751e9866a0cdc103c05f040d472e19585f50ed9167e37286f884f7077c0ee827a8b37167c2cd51ad8bea185a8d5c29d01f6165415a518b805a033c8c5515b807e078a854c6c904fe08d40fe84c8945f17142f1474d818e456a33ac675207518160b3860508a11aa632f90a88d0b0324065802c8a43052c2fa82f0898f175c16843c78b9a0494161424183a60cc4066831b048214843648279235a190c329864903ba0d2418c8305062e0b4c17182dd055e0ea413e84c700360074033851f037e0e9c1ce816909ce113485983b307960f1c8d586850d5219945178943126624bc2d6874c945f19940f591e714651aa64a089ad168e2b4c57884690cbe047c3544685a356074c06685210d92190c1a4831705c609e419882dd04fa006c1208319060a00743298067037e05a4324839d074e113426381dd06360ea428f82af09ce42cc1e586690d0a0c6c0e980cd0a421b2413c81eb0c860c6418b834905c60b74120833104fa006c28f83a7073a1924182801d0ca6019c0df8169089a0ecc26381dd07520abc27390b3079646ac5178669028a02740e591cb093a1d7c84c896b23bb11a40b94a2f8cd247740e591e7093a1d843a48a2f23c304842e2840ea3bb19a434251ab83a6033429086c90c860d2418b82e304f20b7453f91e11409148612080bd03a603341208521016e29f404791dd04e6077c18291ab049612fc8f082dd23420d2432091dea3c3198c0f591c6a3b71afc3594f739ee60ddc7b451d788d22802290c317060a0c6429082250636475a290c241017a1482884d0990ebe43d2290c241017644248ed81cb0482089404e8305148a25ac234914b02961482884d1db03a60334120808f23ba09cc88481df23d20d243208305062e092c25f91eb234247828f5c65f039607ac24e87610dce47444da51e9a3b6197c0668241011e47740f5910905ba479c05e89b4a3cf072c8f251e38ec21d8c3cb87830bd218e42bc51dba3c6476a8f2c49d23a21bae3758768a3c70c6c3348665168d476e0e980cd0482023c8ee827303d6077c8ed82dd23420d243208305062e092c25f91e1816e477e822802d052e0b328eec305062e44fa8edc241063602f48e551d987e610a28e5ca87039612743b086e723a228da839c08f03be41ca884c1d305c60d24120808f062e0334321827f03fa0c1412584ad2212145c11151b388c61184598510981ae090240cc1c7029a117488490f484830c6c06681d306623ed48d691b305c646141a486590c82190c3228319060a0c5c12047a985b246ea120c225048229fc4728a87148a25ac0e590370bea052c40c4241819a09fc0f5822500de09041258095037e04648e587a923af235445188e723ab052c0e39037200317d440c47a98396044424e82d90eba289c4ad918d146d0906066827f042a07f40f5807900ee077c25f8241207e46e43d4843302520dc421447a986e210848e590010d0b236446e88a311a6238c473855d06be1ea42348684a003072c24e87610dce400428991d39466474616c811f0b8e0b0a800c7a1200228ac1af8a2ea36746cc18b89c2a39f144c502518d829617d48c651cb94fe471e4708a7d1462144c3d051b39f6a46cc066864304fe074c8d691cb238d47367ff8fe106ea40923a6c5c5237e1e6c3b2874d093a063c20751cb8662074c3228319060a0c5c8e590b72372017c03d8013049612d425e8535041a0eb42398443217604bc0df51cba372017c03d8013049605a425a84bd037e083409783d6a38f3ed48d980cd03a60c6c8e3496592ca29ec22e896c92cb116c2348964a393144c50751c78c8609fc02f86410cb246b4112807b00260c641828317216e092c25a8535041a0dc41d68457238a122424a875d0dda46dc4e389c9136e26ec4df85c5065617d42ae876ca1033eec8408faaa38b04bc21448b788b6))) (q (q (ReplayFast.packedGroup 6 0xb4c10481eb066a0cc406b8c008547082404383530086485481d86bd0d16333c1518b4d07c6035c5b74b4d808630aa152c5a5242a0a2c199833506620b6416d8aab156a052c204845702e61a9c37682f10a42160c2d842a3808640ec35a873b242a2e8407283e3174a0aa45d9858507761034219408786a6010c15382a3242a2d345a48ba117062e4404382a517652d36021921519a6035c5a68b5720761af4671c70f20d12d5e1528043242a33ec1f18c2a969b010c10481eb191e2d346438b63010e325c1bb84e3190a13e45ab4cd385422f12651c21724390d4e15382a3242a2d3c5c98ca3178e00fc6718cd3010f40ec2c283e501ca0d4c10481d7064e1ad435e86bb0e761a743be83bb077a419c08285af0b62171409085f308c605340e1865b0bd241643cd80510dee06843398087087d334e01f8b9319a60822671c03f041232ec1528c8119a740ec35e868b199e035c5b24ccf80a24992665c333066e48f2600c2190f312d5e10c851c8b2f0f8464342a3a42a30040218597055603b42c082a30ea61aec3be8b5701ae0dec5b78b7f24720f842d74b5797422ecc5c883e116a717842d745979802165c5c180d706f62d5a2cbcc0100861d4c35e870f20d2082428481eb06660cd46658bb30b2e0dec14f8b53002a0074152821b00f5332e0218753242a332c06b837b16dd332e35e870f198b0f8c1ad4cc1a44e1af2600c1e517261adc33b83a9196e48fc10484ef0a2a3004630c2a91975311e6208c2584b63172600c5e1054232025bcc5290f492dd6041843907212da6011829e8c9b07941e7d0970a9108265bc8c010412134c81d8b7516f2300410484d3079e309419a83370d7a1ae4387877719820d6c5b4837500be318410784b70c9a334c8ff9237188d19361ec83cf184a19340d8839b074a114c66583db07d233148658bcc99831af4348926a96eb2de4600820909a6330462e903b0d721ddc1d48b7499832de4600820909a6333c81d8c010412134c1e78c250d721ddc1ba8c61073a33048454ccf84120f3c61283750752334a5ddc37518c12de65bc8c010076010c1d48b9296f30824600804309a6079462e8c0100861ae43bb8b75980208242698cb7211614a4293924a841330041048b751776338a5bac3cf066a0cdc5ba805f041e13a4600820916f2347c26c81d524a23094667834f03ca1ad43b58c7b242a33d42c282a91a45338e1048c0116f2347c26c925103ca1ae43bb854b0d7a1c3c3488cb306b649745d58ce324560e646288d1308d647f2671c209079e0cd419b8b7500be083c2748c0116f2347c26c81d524a23094667834f03ca1ad43b586b90eee152c2c7925d175631a42a4856d0aea17bc1938b510b161dc437b86bd0d221c4c67183ad01060e4422b9187014d497606b8b7496f32de460082091777010c6594b79841230040f18b7907522eaa5bcc20916f231440408c0100761ad435e87130d221c3c053839b074a1d2c6598ce31a260d6c297846107212de61e7825117752dd61048b7516f1495e906903a96eb2dd465952518a52149c628922b19c5491e1d08c0499af335c01b80311725335e5b2803d16a52e765c6922b17391de63bc8c318d2248ea600cbfb04120f3c6128c1906ea30025bac209079e30941bd8377199d08261e78c25066a0cdc104821524a20f3c5ba84dd09be13ec92d8cba96eb0cd41e783370412085466b8c3116ea40ea618c03f18622d5a5bad25d19ae0f3c19a833709f6083c00e82090426085435e870f248e2d5c01f8b74a4ab165485d4b7596ca2d5c1ad83d907d20f8c5ba925724a9491e35e868b19ae0f3c19a833709f6083c0268c251862491c934837724ca2f32934c3cf19ae1af43459247066a0cdc61884fb041e01345e39265827201d2923c335066e082410992471901497666b925d186240ec66b925d0d7a1c3c93283cf184a41a41bb8bcca4cb49a492eccd7079e0cd419b8209042a2d5c01f903b0d7a1c3c8348b6499af0cd41e78337041208540dd81a919ae499426e926d16ca497481d86bd0e1e0d6c1f38b75074e0372936ccd724ca137401a903b24ca00d466b84dd079e0cd419b84fb041e00740088c250d7a1c3c934837706b60f641f39243199549a635c87770d7a1a4401a84dd24d249ae5c9924d014549a61d4839d074e32dc64e8cad24cf18448275265879e0cd419b8209042a3094928cc0124a22fea931c2b31a19498619a833711a2497e16a8a1099af335c1598cba99af335c1e74cc18a4e330292ec043006e2d6a66bc335066e082410a8cd705662dfa66bcc2505660ddc66b525b89c6145a92cc3fb0869495e1998335242a0a7c2cb8cfaa4ab2dbc929c2b509c618a490b525186ee2d6a927c0e301ca2fd490a8c08a49b0204041924b988248ac64e524989c2145a923c335066e0824109821516c630941bb8c84a11b14bc846822ea48b0b6416d8a2896d30dd41bd8b6897770ccc19a8337048e2eec122474b8e96134c2688bfa8e9732cc26f8c188e6b1cd43a552438312045a076c333066a03b414f5241830e045a312c4e50c4a16f291ccb7f0bc22d8a623d2390a5248ac623523f8ae6317291ec08f049948ee04080a2a47330941ba8cc0a46f149c0218c2520761ae43bb854906ea15cc630522b86660cdc914c53f01320932912c0350ea5486635a81e4986f) (ReplayFast.packedGroup 6 0x31040eb83eb195a1d9c35a86cb0db60e8464e458184122e4c146c0b1188d098e5c98581008a31bc1048b9304c60ae464080b11882038c0eb8333066e0cc45468a93055e0a3465d867d04aa0c7c1908767196e25bc55186b5038a18443438bb68cfb0cdc50c4581816231046128208854700fc26e8bf52075098e0588c4104120cd419b8c25151108ae04280450412010c26f822b171e2e0c0718263171a0a8c5c882b920761ad436086870522129c2c0858f03ee2e84026805917322e94199833708260dcc85d84b500460932151cc3507da0abc5d9426381c62d2426f8043069a0a8c1318b91055e2dbc5d942638412075c1998327066a0cdc19882b9155a2a2455a8b5b20760ba412d8263044e0c7c19086bd0cfa25dc5648057038a454c34086f88547038c26f804307c60fb45d08ba517660a8c1578b908547082415c903b0d6a1b043438291094e07dc02680591732104c1b7422b841207ac1998337066202c461a822b178630f41f183e907da31d463c8c7f031618a419282af04aa494c63e8c5913aa31ea115cc3509be010c5de822b05460fa41f383db17c62fac5ea84e30b2a16f4304862717ce14a4315d12320750a8e61a8bbd045608241998335066e0cc415183e307da18ac68d8d1319e2138c2ca85bd06420abc1918c8d0572289c514895b146a284417481c50cce096c8b7462b87da038c5de84df00860d3410481d720761ad4343862b1a460ad46518b7f00a219cc04483a119d118ae1f1820903d60cd419b8629055e18ac12d86d1191e086c15c89ca8da30f8c071820909c6494c64385bd05721604148462b98d2494c63142a397be0a8c5f58bdb07c22f5410486d109d213cc5e6857188260db2151c18b09be010c1048333066218a419282af04aa40ec5e28be7177e1ad415c852904b61b2c36082a3045908ae10484ef0ae218ac5ef818b04562f1436882af17d51b4626f8043069a08240eb858720761ad43b5852f07422f42115c20909de137c02182b920761ad4360868703ee002c1488587045518ae10484ef09be010c1f38beb055e2f1415c903b0d6a1b0436881f28ae3137c02180e307d20fb481d86b50d8208ac0c58d1b055e08242778c8d05722d5c0f9422b8412137c021903b0d721ddc35a86870d821b2c35f834d06660cd4198822b064a182431582af0c52189c6468d17057214a42a38a271452256c2b9857105d207148b7462b86620ccc19286091a3618ac69385290a8e15cc635422b841213bc28481d704aa302460982af1a4e31ac294825b0d6608ac14681f29827142410481eb066e324c62d89d58436096c2b989d4981308240f5833506620b4c15c821b051e07cc4ec894b13be0ba412d81c50cd645ba5dec0b1041207ac199833506622ef41f183e907da312c6278c55031618a419282af24a6095461f8c5118a630ec10d82b90ae6277a5fac33306621af435d869d0efa041c91185b0976f0a4414982b905d205cc8b6879296df137c021820903ae33043b34b5b866a28b25a5c0e71695152626f854896af096c6334b4b8b1e0ef245ecc2d0ee11e3e03e824c8dbb152c30485bc8da3096c5df42a58e061e7214ec2930dc61aca12fc209064e097c1309060810b01145fd829d17ee2fd4152833306620ab41578bb7183e038c0208587010a1b443c7869d020e05ac36e83248da3136c0208333066216c4304832502d6093e083869b0e1a0d6a042c58709b601041a68b871696082412a824f183a2fc45f9852904b602143d386d10e220d6a368c0e304120c9c34f86d10dc6003c083810504560a440a581c3023e22f2042c041010922f634086a702e51b7660f858709b6010430485b1010b489c3c7400f83ae021402a800e854b0ab41578bb707da307a14ecb87054a0a72367c0ef022d0a96152804907b20acc60f83e107ce302460980ef24810eae25683a3897a16f2152c3d9176e0f8c1f683e91812307c60986290b2a2fd410482b905a607ac19a83370b7a494c2568ccb17e22fcc10d825b13950a765fa820905722e1c14e84a309ae136c60e8c1f06660cc43138255064a0acc0b58bb701c60104850429d97ea082415c833506620a9414e922f15690a765fa829d176e0a941d58c1f0d9e0e8c60446cf8b0e082415c83350662039c14886e10d0e1d043c583bd0b6216bc16d8c0d02260ff44ba846318250eae1ff8c0c87470fd460642a584120ae45c382d3041207ac19a80d7043222f214ecb8717ea082415c82d303d60cd406b8b5b043204e445e40ed83e6129c1484087a44e1b82022c087008a2d5a058c24f241101160438bfb16de2e1c02280ed176e01041998335053e037c90a8c0907c2161461585af20d21c4434f8107020a0a840e182a517ed011690a8c0907c2161425e8ccb17e2011460e80b107560e8c6098c05011214bc21c83bd0dba0e42022c0450163493c0584045808a02c61538bb6808b485460483e10b0a338c3c785b10c1212f46658bf1053a130c0f0820903d60ccc19b83310c22304c150818b17ee0c945f9825b01621b3c0228b5b043204e445d46cf8412332c5f8825b00820d340eb802d009a491c04486cf0db530ae671878e98031b040fa4b6f810e2dbc26d8bfa96df021c5abc2a9183d021e04384df09ba31822a4c04320750d4e1ad907d0a910a8e00481f0810f0a9c04382a31706)) (q (ReplayFast.packedGroup 6 0x1b0e08f811d05221b0c0f8469794aa28a43d48a50826f15d42bb82d3026e1a5c1a092650dfa1e5c94385e90b8e28c234bc13714aa28a42e38b8f14a107a676a8ef31c623adc6af8e9500820fb40718051251e041434b81e900e94a3e09b928f0cd649b2947ca55145248fe331923ea51b147c944528b80663552944c2af09cd1e763ca879d0dca1c0c161818f06814a1e52a926514fd4a1617d8095227d4a0e17d824aa34b0d7c4df45778a2615cc2bb82d3138e295416f8281146a2394511811f03920d0437e86a3234a01bc0a051a58a1208746af81fb19264692940c1c924c949fe16c89b4a4fb0b6c4dc527b839a2e3a93cd0f3093949de1af8410a4eb26e414089b2a4e7050408c811f059e28ca8e9c1eb03f2474a938c2cd02320502937c1cd24c949b62bc8789068149ae0da80dca4d30de41bd8fce8e0b43ac8428704a4cb19b48ac8704a4bb074c1a4525388fe18b25c7cb8f093924b625684ab01ba03342b540a5814a1272054c5c70bd102963b085c71259000e05480030149494607286728d631ac4834524f80c21a0a925c0cd248f073c05d80dca483138c777523f8b8e15e42f4923d8f2e1e0291cc0cd04f148de3b187830af148be4f98a0b05b6232a916c2db11c5489e1ba8ed4a44709cc2b5521d92b20a044af41a3834606bc06e521b824204428f6c06106e147762c380e305254716360855aa38742448d9c3751db946961bc8edca2db12b4255916ca33327148cbc513138d462e0e780dca2df038c61d516d84e6082c00d82488c9b1364326508d86a242328b5c27b231542a685990a8a2c7072c8b15065839641925a9c4cf16a533160208cc49397196c4e5515388b6470a8a3c1c723b9448e32f91988f5f47a43d74cad89ea32b262ac45d18a9443601f903aa20700f41ad50c189ae413a856c31b2435428e22e91b29a3711fc8864499891212620ffc2151a3504ae09581fe98cf176463342e980860ba2850c3f52179042e23d810aa11707148a95037838e40da83ec34d21591b6e0ec86da8ecf07543b347058cda1c1282fc2532349362626f83e91699349e04085290459347e2ec91969a37138c8104d1789ea13dc32b4d138d6a078a678c47719e10b062e382c099eb43d48cd83b099e30f04674c15d08a1338e25c84b10a2d334e034836e999714dc1cb4cad8a6213842644ca3890211ec1ea4c9389fa0dc2096c6550c9e124c0968427191b01940df41ff83fe0b3a643c1cf019606fa63fc3e707da3a2263ec4ef03e931e67e78fd10c223f3233ac67500e931ae0e4813c98cf471409783f3084d318e3aa873c98c307340e4893c98b7119c740408f811e092a62cc6430c9218b262ac14d18a1314e0e3817098a3071c0b94c4f838a4552625c0c30d1a028a623c2d705aa24f261ec665237d30ee2c38290985b19940e5916b23c130ae39d83ba95132a244ca4c258e8e1e5260fc1d50ece428c36d442b885632aa38cc7190d792fd682f8bf498270f942d74c09a3da40ea5fac03f02092f9e0478248967b0ffc86249af967a26ba5efc3f7169d2f56388869324752cf659e845d16852f460738292979b0d6c8be80a689470624248840109452f1e29a824a978b0fe41e84bc3839a19b41a2908521d52ca65948b2f08ba266239cc739075d2efe023821116b52ef603090b8976f0f6c8628caa976714d42ab4ba189a641aa5ccc5e30edf1e5c3b74b8fa1ae17a25c1c49308652cc6836879096070144339467b8cf61c324cdc49113362cac22e8b3092732c0c5998281154524de2488935813214fc1cb44a38c52121a062c041094641a2061c0c3018a19ca496c7970bd1184e8a38612915b1244456492b855e18b248cc2cd059e0a6410084c8916f22dc48c893508d224e248cc45d08c624fa456c92b125a117445648ff91fe246416b89368947128c388426d818e09b25b7cb6f06891e1e3c3857e96ff063c24e4b6fa2061bfa5adc05f00f52d5e12d81f487a3124c24883d0969f165486043d181de0f425a4c06106dd2b262e281210cce0b6c1a286fd0d461d243cb8141155b10441bc85e89513266c4c9c45b13250d4e26b835293ab077410d49cb891211942d6849921ae179245bc8af116e22c24bbc05903e916362c6858f05e11d0617b82931b111b863a086e0908f1afc86747a78bf61132368c249096a082a33ec257061609322c0c0830145156e277805103e90e3e0418527071d0a8e151903a89471a7c08243a18bb24712174c03b006a34c215ec1f5050e1b6436242bba19a0d6a151d04d0d6d098e02184df06b5097e12d8c648457021412f826304550a363338341054a1792142c25506660cc4916426387b230d212fc22b07b20214022820918de2e4c5e3826305720aec15e8c81051a0a8c65b867d007e011463780e3172602c4620903b0d7a1a74083810503861ae436c86bb0efa1ad43438529169e08240eb8327066e0cc42c382930b621e9c17482eb0c1e2edc0b98c5d04be211c353855b05090a8e0718255055e32ec2c382a2851b137433e4263807e038c104828d01d908ae0428045041208ac6378b93178e02c401f80e31882098c61280ec83e713742c3903b05221a1c35a40ed81da1ad481d84a3093e0a4436181f281db1b0434380ec84c702141318b93008a31bc10482b9190216041d0867d855e32ea1d0c2090162) (ReplayFast.packedGroup 6 0x26e406684cb0caa194c06d9091138616dc8b681af037e1a3c2bb9003085a0f6461a8fce8d1f04bc45c89b505aa4a022dbc9bb137219ac2ac8de3007640ec35e8691093a028c3ae807f010645722b1c15700de26e433580cd09961954329816b039e0f346f1916d138606bc0df8563023226d445c82d50221055e4dc80cd01ba22e44e1928102ae0b4c09b81a71369110e3609218840703340a3811b099619243298643044a48e44e282030f5e158c4a383670c92190c32987af137219ac0668655211e38342bb80db074204bc4e181bf10322704221844907590d9e01d83672475158e06684af09961954329816b039e42441e68e0d0aee0e8409791b9037e328c0ac815d19960eb21e6c03b00060d9e347903a840726e4335855901ba07044e1849d0ec61e0c8cb857882fb36d40bacfe506ee400a0adcf3706f23d120abc4ab22da1a5c6bc8f2d06ee3cda0a4c46913ed051e08d89c50c86056c92e89b90cd602744e181cd028e05244a3856304061d7c84c8c4f061e26da0a4d275019a12c425586550ca6073c05580b302ae05f418a81bf1c4244fa0a3c9bb138626e40e6866b100602740ea84b1099619242ac89c90176251c234903702ea1d743af803f0e5e426481d8c55228e1ad44e08197028a051c0a48cf5075e19cc1c2804d06ce11544df83cd015e442a0adc27702b5158e324864308ae119c3a34277895a12ac120856a840743d410184670b6e26f20adc9c524ea26e433582d309560abc0ad8947038a0d0438087651386080e87a903708ae31644e4415b819a073c055817d061a09dc89f41578caa194c822815b037e44fc0ab82030059050e2b19036827f050c0c7813ea3a706540b842778c92194c321864f1a9e09da0bac469206e426c0ba512d9b3e3c148968fcea27b0fb461a512d80a613cc0fa509f86e2034413c508f80d6324a828c43508660fc4214504b82be40fa81ec2f705693a463338dbc9c43019c1064dbd839244f202ec05d085136ce3328b8e9b4f01ac1054d4f80ce353a6ccc6490ca6190c327905104ed2fe677385731dd10a9615283408b3f199c0e4859e9077072441bc341054a17a22eecdb3207a36620d7c1af250a09e22a3cda71b7a0dd46d0412d825a151c32a865306e6427c00d904a8a8f1954329841b1926006c0688e908a1739ac63f8e8c84e3073c05d892c8237046c71089c5225a01bc321864f04e2294c1a48a7d034a238c54187a914660b3c16682150552139a138c9c5225a01bc3278a8304e20854471866703920b6c1a086fd0d4649ca138d12d138a2a0c037821b00be238c0f58667065220dc41d84cb0956156432781c905b60d047638bf91d8a1bf437c850b0d461b9c369814123a6066c510820f04e249c429482a91d9217743b6860b0b06423c2a3512d8956190c4e28219150644b4916925d14a544b634b8d529c43046c8968e2105c6294c541806f11c6199c16981c906821bf43518141023e4a3616f8a32a51346c412452878b8e047c830526594fa490694088e2a44f017c02e82d0a25b046c89691c385c627128d2c665229f072c24e512d8236294c71082d305be2a0c51988e30cce171c0e483410dfa1b9c3cb91d103d6087428485e8a21702dc0164e21823627126a9cebb1c42354a76eceef244e3b7283fc11f0221412e0348e91a27e41fc13c412d99260db400d80d1025a44fc17d82789abf412c0fa4d4f858a08323a3d10b13791b0e391870306820714001469780d60dc208dc6430236497408d864f0d86357c28486970e8e353c10a88e511ae1c7603782d711b2234c1678119025e23742e2871c9c63453c3994d4f82361b0c6af86970e8e353c712c8d7050223426a7c21903f2353c4724dd19ab23b441bb8ed88e8f3b1c75d8e25042a424474a8e911d7a096427980591d8207d436380d70e1e3744919907c8d2f357c284864f1c6244b403782150e8e469416d82d914520b3c848812f0d2e3b628d2c21500de142482347478c9e411c16d82d914520b3c09784328e3b0d7c87d84110e8e1c72823c5590c9e295475b904705aa48e41c08a3514be089438e82cb0dda1cbc1458295076229140cb82eca25b12b425582191aa20b6c16c8a2903f215aa823c64f14aa0b5451a8a5f059e0d7c0978a729d6f1c8452a4e3189c63aec712821521223a4475e84f300b238c474ac4ad095615aa718c06f1d8e15d4764825903ea1b1c362870f0db20a0c0e483410dfa41a4896459fa3a2167c1a04e259aa6086475d84ad095615ac0fd86831c430ddc75e4d5f8446139c2dd8d5f0ae610d47734d6194d60b6c5254d5fa482470c76a4d5194aa0a0416a8a2303f228d26a7c8d71a7f0b5c46947218502288a361c11b1172271c93e8ec70ae6147c762469794920d7c5264577a34a26ea0f4c721093904de16a89b882370abc08d82e30a3e139a08dc2a1055a0abc16985590aee4a24946821704260b7c0f485750236239446b88d30502171c4689239026e2e3c4704137895a07040e2892d11460c34047411b8ab20b4c15782ad054215dc0f48575026e411c7198e251a7e38842c38697050207241a086fd0d4631ac08d86c28d2f156452a8a2906ee171c08f85e90f36292435287370762064409e41378ab20b4c15782ad054215dc0f48575026e35846a88d4f01c6161c34b828103920d0437e86a30282)))) (q (q (q (ReplayFast.packedGroup 6 0x389447281f91a7d05d646b8a5114aa072c16c86690a2628a424e87610e3e1e5c1c0835d09ce16942dd8a2f086a347c526412d896604dc026864324ba046c03c82150a1201bc327812d02ea29fc47082db1d22046408f82cf146105d693782150a1201bc0ba904711c905d610a85090c9e0b6c38e412d83aa12cc25884cb1056235c5288a55039619a43d4849d14521d8416786a30e3e0464097904502760e04526807d007e44341b28c2d24a21ad2026c12d009a12cc09b8a8314fa05d410e81eb0cca0b8c52981cd093a1d8416f86e704e105d628482e314a607340ba42719466474447141758cca0b4c5c785c7251904b602684b3026e046c265864324ba08645298a831d2a09640fc828714661b5c16b86b7207600d40218d8a809b1eb425981370236132c0ba8e95025a24b40e7804d043a173c13985731aee0d9c69c404d819a096416984cb09561424271821305d248e481d86b50d7a1ae436086910e1e1b64141866b04e20d741b88011009a006c00e913f06fa34c4361837e86fb40ec35e870f06b60f6408b837d1a9641a46df437da0761af438784a706b61a441be83990b0236ac1f68d46894f34ac8348d3c86fb40ec35e870f06b60b9c35c87770d221ad434386c11ace07d425284a70a960df41e680a308d600343a0437d9a56362469b427184e20d6c627427187b210d41388da282eb1eb4259813702363a54096892d039e0704265803520761ae436c8259050619ac0d186bd0d160b4c255817506ba1a5c1b8821d0022013400e850909c601d43a3837d0e461c0c1a04747806a40ec35e870f0d220d6c1ec8435022e1d1c1e680a302063a1c1f38e8101060e6473b47479c3241a46e5417584b2132c01a903b0d721ddc35e870f0d221ad43608747043a138c0ba912d0f56028c03e80090b021e9463c85631dfd1e963248399199611443d285631e02206621a83c108651e9677e8fd11f9a07d425287a48f5737742b18dfa82eb0ddc1ad83d9086a05d46b48e09073216047fa474784b2132c01a903b0d7a1c3c34886b50d96084c13985cf0ae6132c2738d79056239ac70187ab0e8d1eb6259811b026e086426587ad05d240ec35e86910e1e206474a827316f20d6c698923b1ad92de61ec84351a6a48ec6b948198966046c265813704461eb4174903b0d721ddc36c86bd0e1e1a2c35a86cb125a069425582190d2e138c321925d0c9e3a5412c8273050635e440c8b790732414460f805300ea10947d04b799b2a014c03a84251f523c6c5bc8fa29b2b3f447918b791f9935e61bb835b07b210d40ba8f311a4e382263ccfc70b0237ea3d6c4ab0966046c09b82190d2e088c2718e9504b207ec13987ac983f3f1c36d8f228f5b0e7406c80d3096612c426586550ca6193c05780b7074e00b407591b9081210d421087ad18f2365c6b68da1183e350a63cc04320761af4387835b1b5e0f6c6d647ad881200d481d86bd0d721c3c3bb81751ad231e43d68a5906be298a6b4c3771ad21e426b5ca511acb0a0450f4d518bf21db22dbca1505b62342212c2db1aa1056e279836a825b046c09b815b042616dc2ba8425025909c62b18d64825b036427185090c92190c13883a70c5a04b46d08d9b0c222a044b681c7228904b612c84e3099612ac021903b0d6a1af4360870f0f22359c2b1812d1af1359e6b583e71acd109609b82130236132c01a903b0d6a1af435c86c10e1e1ddc2569239011e09641ce80d901a6138c26584ab074e10946ca8563025a31e26cacf071dfe499c7814c7998f2413c7e3442589c612bc25586550ca6193c1bb879107b210946bcc3d9086a35a680283e71ffd16de0ad82132472089412c80d9099612ac6b485b71b3e010c81d86b50d82158c0968da49ad312b491c808f04b2036406985090996156401a903b0d721b64141866b0af21e0438f84cb006a40ec35e870f0d6a1b0428483a71ad23c142b1837c9ad3138c25784cb09561954329864f06ee0d6c1ec8d69084b1a0c1b6801d00d206fc0b3843507aa10926b4d00707ce40326b1c2df14510a8e151856282b712b4255815b04b215aa3a3c4e71fd249647f1415b843a12b4255856b073a12ac34b84cb04e6056c2b98747006a40ec35a86cb1ac63cd41bb8f2a9ac71b6c7fc83771fad1d1e6bb8da90db61b2c35a903b008636720adc39d09961d1c01a903b0d6a1b2c6b186db02b5358e80c83791ff534ee332814120aa179268dc12f059d328e16b8a82989f36542b18d629803198c3d0497798021ad240ccf2d06ce38122e7c21d03d609cc0fd8c930b9e0d9c0ad85b68e8f36ec347cda506ea367a2e7ce1b1a760de470645b79af209cc6b445a99b763fbc1bb90088ac713cc4bb413784ee04da0abc7650e6e125424e8457032244820a3c1c50f2504de0a3811b040603340ab89c5137615cc2b1806f138616a44a385b711720b4c4dc81cd0cd204dc24e89b50ec21c7c87d8383137e30d40f390e9052a26da2d4c9c300de132c2ac85b7117226e40e68669091249f409b849d03ca1d843ae830d06461adc38f89b7139243ec1c08383239617d41b08c350b9e16a489145b793724a0445c45778b521daa2b1c9c313721924321864f01ba06940e788b9128e4a041698137136a0b3414a8325136e346c87489bc840749d44e241578406051c08d89c51372158c4a381c502ae) (ReplayFast.packedGroup 6 0x15646164be7824a080c16f84890386198c32485590c9e11a487a87610eba1a8c3768f4503ce0b347988119035a06940da85c50282472c0378efd01ba0c0c29c8be69e8b0a2c14a85211df93a5686b85e699d33164616c5410e8114de0e190f50ec21d7c3519099076b474c09e410b821609c429b81251ad6049479885671d6e198c32481cb093a30b43b083b3076a1e5c74a82db149e11ec6744537824a09c429b8d6a8f47472c2fa87a30c291a96352879b1e6f144c2f44537824a09c42b3921d0206070c75b810b1e6204843318edb21aa0b6c3b086a30e9204ec8f0806f07660ed4527882d1052049410182df0432013432a86490ca6190c85f84c90a6e43840a284549e63286c1408a4c9dff295c1408a2482170494138810b1ad53bf651c82811425156e3769071149d13d627a851684e3190c138410b824a013432a86490ca6190c2ac864f0cd2072c2ad82e11d6e159c77f921d093a1d743978efd1a36079c0ee90bf052e3cc416d8a15105a1324524913706ba0e8408583d49e6349bc4e590ad14ad3c6e14089589e0f144c2f34eff824a190c2ad82e10ace072c3348467020643543af90991dfa079c14a8eff0502438c51c4eff942643a450a4efd824a190c16f855a8acf28641408a4a85c30b8492e455b840609c616e925c824b013412c85cd04e20a1c36a86c114fa238c5418665107220f485981cb0ab629c477f8a3305b204922adc1cb150619942b3856904b2193c77e8a33023e0b642e381110ab6479a77ec5171df9156e2ad8b8e824b127409287609dff20e441e90b30c9e210a742d0f102753a0e16a8a369af33a142b98e8290870b7c77f41258f2e04942d291be84e31734026884304e229444708a7f0a2615a428b866b0ace193c0e482db1af23bf478d8a6f00de41626bcc2db039219ac51891c7023e20bc0f5879b0d4a35e40a04eff83f23c1a138c6690b9a159c2b4804d0c9e3bfc0e687a50ec21c7c3cb82711e6220bc4724f318a2e234c78d8efd11b2239403788dd1e5b144c87d427190863bfc1388f0324dd358e324864f078616d42d1482f8a2631e2138c04d0ad2159c77f88430a2e17343278f1b1dfa01bc08e82711ac5208e1ac8355105e0e844114eff9086235c026884314aa29242b4851704b217342b3864f039636943b087490f2e1eb45268efd1e063bfa77ec1f91e3604bc8f682d11dfa0e8278dc1f905be0882785c049022d3c1e14c82ca9e0749149024eff8cd20a0c51487230daa1ea48e280a89dfb07841ac85a10991210e32185cf0b99069e170918503f2069a3e4d1e70f5245ec05447c78f8e1f24264483f907e210c26445cd8482103e45c89c3138e04744dc41258b9a0494324864f0e921b9c2074edb8396040c87990d49d970d7468f4e95824230b48df83e524f1388676d83771da5386e26c903a9c1b0f0c21a462f8a2627122f5c1df03ba48e2207c40f23220ecc14585a28bcf17ac31785e698a3314424b4de3835a10a269bc0c7024a34da177c5f505dd37768bb91ac9a6f0d7c2e68d369b5f10cc6d784349b97092404980dc9b7f048432f81109b77047c7484db585ba26d26d7c3c10741272e0e589cb0b5a18cc8914dad823a28526d5c2df1b3d11f623e912a9b5317d48c44da58cca12726d0d0f3092d367e14a81e69b3b04bc1684d978c86497417188b89b2b29fc16c8a309af301bc10e4d69a1ba43d26b3c1f90435314684d8c509ac729fc53986692435352e14f82b484ef144c91f404d84ee01326a3c11f06f934f632f846521e934de8a183b095a70b6c16a8ad2809b0134665c17514a5307e1ba8e7482eb2a0c0ba88e2945f11a4382404d9996307c02685410ab2271c51789c29997307c4dc4137839604da63cc2d70151313e0fc82df0435307e026854109c2307c335855904e2313c53f88e10a2607249364c4f945e4a04472427185a609c410d4c1f8ab2294446b81cb180304dc2898a548f5b04843d64b79823e0b02517c513039a04da496c66523cd1eb61af87ab8b8a10423d2c66909391d1e82d85b08e83144c09b472394a2235c0e588d714a228a452a866923c9177685885dc8e3b144c60046c386f60de4765469791ae234414088e28b9f0b8c92e41af835e06fa14dc2b505360c922a5c0eb0261129e588923f1571109605b904486ff171c16c85e8826f19a491b849c823716ec273404d823612cc09b804d00de238c1bf82e314a62a0c33382d3084a28cc08f8dbc884b12cc09b82df06ff046c541811b11c6190c92e8a5302eb047453e412d81ea06fa08ec2db2501046e02684b3026e04b408d81750956193c8f6866b05020b4c08e88e511c2144c0e68b8f0b8e0b7c469411d8cd6084410b82d300de072408e8a7f0a260b7c51881f18b8e047c82b411d8cd60b4c265916306fa00fc08c811f023a40ec35a86c103e20dfc28982df14690dfe785843508664764273437d8cd204420bac4b3009a04b40ba82e3026d05d6259813700de235c52a8a510f52358a096c4b3026e046c096864324ba01340ba80d72122086c0f5806f06fa0a04335837f0a26288c4728a7f03f2044408f8a3486ff12b42658fc31bf241ac01d86b50d7a1b2c3488d270b023c847d9827322f10df646b8a550cc6144c3d08091145210d42198c6709cd05d62598137025a086c321925d009a01bc0ba8271884a)) (q (ReplayFast.packedGroup 6 0x9dc474411182160c7c32185cf160e063c7ff80a5203201dc037810b0c1a086c399832122121504085811105b6262c58b8b0f21620c2c5458ae082234424085864f02222c3c5a1905b0f260c2c74886f915da066c0ca819d1b51044632784a7059a0a540e584890ab2193c6d28111023a3bfc3ae819b032a2b8431991888c1b2c1c7ff818f014a01bc085855905a60b7c2aa910912f6047c895811f0b8e0cb424481cb238234ec35086a30eda1d8487a860d1d222c5a583c6430b9e063c4d68b41014a042c58a866d039615041858af115160c845a34a8b88d23772253c1190221063e085831f021602942aa80a5031e14c41c0418f9ffe190c2e78b07014a0b7c03785590a820b4c331810b0616448c0c7811f0a261d04253828115152c1e08583211ffe029432185cf04ea401c298806f07020b4c16f90d706fa047c55e412d8caa194c078812c814b190c2e7810b063e029211bc23701352b560b1904a952f19ac1a0433b859a084416840a582162b547ff825706420c2c86a80c9012a4004052912d21f61954329855901b606fc097833b22122c3c54b90b115c22c5c5838489093a0cbc2fa85c5211144b6052900115aa042c12b830b21aa0254064912d1ffd450e21a8090a25b44b4477926f123944b6884806f0caa194c06d81bf02320444895ce91161d029656a810b04ae14e486e900115aa042c12b830b21aa025406483210a723ffc331806f0caa194c2ac80db037e0e0408c82df014a448e8d78e9113122a545898adf15722bd40e1832f029617d42e3848f1179029647788e91266144c05250019ffe042c56a82570a7201bc11283210616400486ec2d307032a942b584ff043507a60f48380a00309d4499900711e6437433490d706fa2c64571819520021272890c043007e399a885c4bb098215aa823c66706813ffe7ff8531208d2b5605e810a95770a0454e4aa785022a9a4bdcabb15aa25ec5178acca1bb437458a51098cca199c58748378cce20da880c0cb00d943ee87088f321e7240c16b891ca1c32b4c905483b8cce20ea77fc489126649bc6d2866515c23bfc58b4fff821602f47ff50dd84ea401c5178b46a1af0a045178aa8926707344995059961e167c5664933838e072c455433b867624ca095c12b23bd3ffe82c810a92670cf416d88ef1266250c4878489093a171477f4db19fc236c41bb8ffe9e133d0412d8f08a1ab14e4126497192e2262227ac4e309e902e60e780b901b942c658781cb123942b627e836ca0e3069493548f391e62502474c8f9050223a2803d007131923ce48f828111e5416e0e281c911660a04452505984ae14e48234a8f85022a3a477c93b12360a0447750579236070c4c4504f83be095a823c56b154a13fc10e501989c213d2803c973050226b24b8c971134d2dfe5878513094d2a9632a86490ca6190c68b84f5095a15aa4b8c28112e1287625c8a1c8e67195432486530c86401a13acb4116220a04552408d8b8a0d7c1d887330e5e1d243ae8b7f24ed022e046808b037d06be32a865304e609d40d7406580ca0dc2804c095037d401e85f820ea0070dec69a4ffb8046045a7fcc473089914de081846b0cbe14da556c2db15593f3616d83b49b43119c6d04f4588ba05343d94effa3961d7276dc4692212451a712c01b01a244fa37ac5c715750bb60e3814b0f4a1bd417647c98f9210a2706c2d905b62aea6d6c10321c1049616c81249b2f1f4416c88569ad70d7c24e919b226d35460ee8218955b04842e281c90cce1e4c6de86fd0e921e5c5564271838609c41a043b582060724235879304e31bf438086a30d560ed2085c10b11c6042c541810b04e229f2674c4670a6d09c6138810b023a294a5f3ca2f12c109c66cb82710c86354492e4271821629f4321925d04e2156418d82e3060a26d44e481cb1b4a1d74332848919d11f267068426824b072c6d290d70cca1f22085c12502162f9c7124cf18b8a472a5f3c10b1b2d11d623a8a48943b12fc2b545ef86e20e82085c12502160b0625b84bd0ad507b650e8281149d042e0928cf11d6e042c7818f311ad604940f68eff05820c8c90e42c1824a198c08f8edb0ace07b477f85b903962f9a0f6c1cb0912171c08f832d0cc604942ac8da524f247943b0875d03ae1b9c3cb91cb0eda0b046d685e50bde17c4071828103da16ac415829c9e6328441408a2899e30c64321925d19e2354617189c699e3190c92e810b0ab2198c18d82e3060a270c4a389c90912072c23490f50eba26d4674c5c7239626da616c5310aad156e06387ad0e6a440223ac281142d042e23a812504e23adc085855b06463bfa2adc125061a3bf46b581cb0cc612743ae84890ab236b48e5855b0b8a3cc22adc281024a080c16f8d6b0396198c24e875d0dda192467881e7149e0a2c14a90711df911d60928271243a070c75b810b1ad611d416d882d0ab63bfc2dc81251ad62f9e3248643185a494a2adc64f024a080c16f8fb30912198c02686550c92194c321855908d243d43ae86ed1e8a079c16582cd1e6242fc0d685c50992472c29c83031df911d60e1812517ce3bfc2dc812504060b7c24486630ab20c3c77e832b0ab63cc42e28ce908ae11d487a87050eba35445274ce98ab233a27d9c1dd03c20b2a2adc6630c92190c0f3828b185a18b422b847521ea1c142ad875c985b) (ReplayFast.packedGroup 6 0x13fe29c84fe9cd3137c734418f8cca063a884c66322112de616c8b78a217159489b447d8bf611f268dc5d91a35369e2828da6989701fc6254739891e1ce214ec1db0539441e8c9918e8cf3047c33c4f519eb63d447a7405d80c201723c3c7870f493d461ba8f50a1ff10a42194e8583963a1200ac015003a01ea87ec02100f5435e00b801f00f53df686c8e2b986a3f8a6ffc06119252bee86b8f40930b2bf44c2845d15f50cfe0a090fd067d377602f8ddc8eab0d6c236870b8eaa1c2a224c097089205a26b1c3e51bfd2dfe5bf8d631c652dfe1f083ed1c5527865bf89e11ef943ee87d8e4f07ce390287dc3eb07d23db27b8cf851ee20dd47b3508f85420b4282bc0cd01b90676190819c92fb25f44f848bb9196230414088ba8afb15f485844ff89fe488a0cec31b033a156408589b9138a271c4e1866b0a260734883500b937222e416d89c6a00326d44e188b90f52271a7ffc11f1b43071c0818da08ad713f42b54fb78afa445269ccf5b1e9e0dec6bd4d339a660dd469c4f7786f60ddc8054ac983922b227b9c5b908693d7e08583808afb1e242be4c37811230da777c4db1de139f67288e6107c2395a734c4d709a23bba6f0c4d309b2137c7f74ddd89fe082a6c2c3f50d9d35fe36782b49afb35f41f683e31f6d35f67d483e51f3d358e1f18ee29a7f3e0c1f68e4696ff3df41f283ed1ec52c562c285b093a73b3c71483e51dad25f6502828113a5240e1d0843290873da461a8eaa87030e046c28d7f06ea35f21c0cf7306f20dec7af41e185ca0a846ce419d864225f408581e112060674108821521ba09cc29c8380833b0674190897d03c2042c32486431f0237b458a862d108613d410d4b158c120e6458a490383c20674190897d02161824481839916fd311e6c08f6506ee3dba5bfcf811bda2c567bb8f650a4e135c8928ea691f70b5c47d41e181ae06741d38902825b0784096497d833a25f421a49258b422492567c081241d2ace31482b492fb192432185b924a524ae7a78f5106ee35ea481c6490c8618b442184f5044516ce6ee85b290871924321892a8f0f19a43c3452d838e14b23e8d19b0e991f2616c8ab28cab3c0c69f88e48b07160c4be45b39266415a2c1c2db0b0515ee3d285130f0d09de289857e835f311c56782db1201067632185cf0aaa19540668b7f00de06bc2a0855902161f44013830f064644fc6ee81f904ee04460ce81108ad339f41f08e68835f192432183a50aa219542f590b30b661554191864f108615a45bf91ed01b60ea41cd85cf0a82156408590190af606bc0d684530f922c54802890308691f2680c8555021616cc3e48a1d120710cc20b8d63054e10223e4cddd0aaa042c2a08559086a240c7ff41af821615a48f6864f035e1f222bdc10b0c9e210c03786430b9e15641698211247206bc08c9001162a15ec8d78de0a003377419f86ff0f0615f4937900096ff195406683a9073617ac0d1907120322dfa844c2730431401e0a6845d18a53ffe7ff9007165a42244d38b3708c23d625bfc5510c9e0874139908f01362dfc8598359085210cc2ee4b7f861e155408585310c9e092c89f908f0f931f2421990dc8fa32c5443c85130fa221e409b88768cab0c8c32a4a1d9efe240e7b783751ec919562aa86430b9e14c42a086550c92194c1608a1d221615ac65690bf0436029416f890316fd43766f68f7f1d4e3c4c86bc4d306cd42c633583449b2f37bc2f08df0833b067416d8d969c8b038c0f9407380e605022bec66b0af927864f08e44a1132b3416a893a84ef09dc336905ba2b241e213bd001113209dc42d50059eae3dfc2f08f82a0032d04566893b2212047c89d4b7f8ab22c5416982df16fe24cc33290ff14a5382e1bb8e0a962b247c58a8b11039619a487f457b92362ae416c857a98b7040c62d457b961e2ae433185130af52dfe2ac8b7e9bc3247413b88f88af702a491e857a920737744818ddd1bc229fc380866d22ad240e2ac8667200a240c38091572001412e0e690078cda12748429110a00b199c1a150018ab229fc33383450dfe1e0c2be8a7c9fff19ac2bd8eff8f124452212c0af0849246616f8fb31231240e16d82d7120537866ee9111222a2d02481c9010e82240a056c233015a095a6eec933039207144584db9886a0f14219497d92fa0b5445a4acf988e2b3a558c91105aa2ac2088c1110fbd36a616a8ad69b4b0ddc7004d4b8b5a11943544d3b80b207da628c31f02152f46235911a971f196c6dc4b07891a1714830459f8b8e0b6441b8509023e0b6474891410b3d063e333818e92f7073424e412d825a00b2492c0f907a902360638665011923de1858d4a8bc71db430585e291e7171c16b883682b701640ad48f18cce49ea474c3772009229e23983d7080d1f6607784028faf377c12d8de08c1b161c5e8458391560b5c453452d82963142253c90905ae23da0cecd9705ae1f320c7c65b1625044643d82d510bd0296085831f022202942a0810b0c8615640c782e111de23cc49986650e8222cc185890f15160c844a1418f82220294298810b0ab215ac27490dd031e22cc4a087d911e21f5c481893b124a0cbc2e384890cca071c0638b8f093a14443b0875d0f2e1cbc3b685e5075e160c296876b0daa0674144418f822202942a086430ab2173c0c7419d945e15544a1418f91e6))) (q (q (ReplayFast.packedGroup 6 0x485467682a91a1a0f8461a405780ae0274116822a80af02c46268ba500ae3032058c0b1174a0cdc199922919ba027c606422da4c60ccc19b8c0d008608b46269229016233746198ba4845b303402185c907da2f6c1f08ced242a31dc26b82090a5240ec35a86cb0d0e172c61d800d04be08b22e5c209036e06ec0d481b105720ab464441ef8d0e075c2c380e30ed619cc0f78c3a8b9330d460643c989261742118c8e5064208c445a831f11c908c64a2893d07920334364823111c90f2649e85c90792247c18b88e48b9317240ce89448b9323344a089270216314445a8231247240dc3af878d21321d74334848f0ab209643ee81f9120a327437684690bea052c8a591cb235a20248a385c90b961f12118c2250462475448843c9927a250463091110e021d943d2416182c20f2422742f985f20a7a64ec30b1221326687089409903137c88140ef808e03ba3a2c6630dfa1bfc3cb878322ba17a2357c32d023e1aba1f7d0f507de1d143af42d18ba60a64168443fa1ea45c421f4c6f862e236a62ed13b0a3106460c8911f0efd3106122809320112fee6be8e7c8863079c2184b9381ce3c8a2a5c54b037d2da625d84b30a2d195632a920696cb135c26884db206927462688eee939f12d425685168e73347c6d38d1a8a570a5c164405789b20d9a000c05704560ab40008cb717f613642958057045601146378c410a523174682820919020ae40f286b505661b2c3438cbb045a003461d40578a56015c000809d04ad14ae0588b93066e0ccc9148c9d000232dc5fd809fa19e00ec61740578a56317402b8c8124c2027a295cc5d00ae320404f83350502127e6518a32813f08241998335066e0cc450a8a291a0a0ae4123824518de12f45b44057866631740008cb700ae027c2958281093d14ae62e8001196e015c90481bb03520cc44dc852b0ae632cc10b80dc8a57000465b80570666127e19b82470a4619345fd409f866e000402b9209066642dc1d68457066228541698705143d015e0008c5d188234141568cb717f64294115400198ba08241938c411a0a00045b2805100ae09545c98cd71abe2fea02bcc5d041200045b28051064e3414620805717f600d41568d5f0455015e19a833718ba0c9c6828a110662027c50a400198ba0c9c6828335066e0cc40008057136628545088217013f320416a88d080af0c9c6828c4104aa2e4c5fd8c990076327436d86cb1a250006659800104aa2e4c62e83271a0a31045fd8ba10d6a1b2c36d839b19390006000806f013e31741938d05066e0cc450a924d000208240f58bfb043600ec169849f00ae23447488a22813f08240f5822b055a086a000cc5d064e341419b8001172609544d9400198ba082465983271a0a310404f8c9d0db61b34365904d0d6a2fec0008752864f0944901409fa49a31741048cb306660c9c19b8331070a48ac6208d05139a273c5fd803b0ea6357c35a86bd00ae01543658691045a14ac04f81c502961ce44e84c99a4562fec01d924d0412317424f8059249e326224fcc410412127c682c20904b6310232ac3390ca932c62b28d36982f305c6828cb0a3cf1afc2a44d05986a0f6421a8d04a3cb096c6af4c0989ba302458a43e581ca0f942c283bc9abf020424fd1e50942127c6af822ca3cb40ec4bb86b5094a1b2c116497792ee40ea8f0c469038e1aa28c3c461230d06960d28348a3b30aa40f34ff988f22c7a0b2c1651ff1474e67c83e319711ab623586ad17a144d627185bc9ff30584016439387263fe20b3c1672269471623c844ca37f17f430084c8a35f123c2458489163d00a600b8029022d3fee0098ffaa3572e845fe4c23a14212dc611519f87ce340a8c7cba3231e2e6c5aa84b718462e9a8cbc6bf2449464600e8116871b123c245838ca31f2e8c5c28b9b21422e9a865c3f9219541ee2458489231d318e245848d0b0a0eda236c48b091a16141ee846d18c60eda236c48b091218441ee846c814f41ec0535185891612341f08585230a1e428c7c61108d9461686683b6a2e7123c245852707150e36041838ca07305bc7958c6308dd3cae245848d01ca0ee2077c0ef00593c8e2c782909c43137c81d44118f4a45cc2084d5780d6355a6b6d039041d35767918f2b06f235b26aace011c120dd470a46c39aaa1b0c7104d578a0a0dc26aacd5d1aaa0dd46ab517b8baa109a8bcc4dd23dd16760a5919f229516662ce85990cad410627d820c8b27196c2fa914b208218522c8c5930b22195a87cc2132041322e06390f89913322c64481be868b19b40e683450dfa1e5c79bc5c51e6d45de2e285e8a2db160482e838e8f5704843d5515d8c7215fa83cc2db20f10dce20f806906e545666c08f7f06f63d928abc5010cad451668b85169b6f451428f48e99fce23a46db50ada30242b413f40cf84f600b4067805f04fd09de3318276898b130c26291ab00590e8e27283a30aad451610c914189f6145a87dc4b70a2d34fe69f8f6480cb12dc0324f87881610142da83d69c9343ec7b38f8707da392289dc4ab096a155a6c1cf6706f6360a5ddcc5d177631a289bc5330aad15ee331857aa25b073482d512b81fa4392892c4df07c603948fb512389f2146a88dc52723fd25264a489530502253288ac2731bb9333e334865f162d2cde59b8b4308c6269a4ebc9d7050227d229cc033199d) (ReplayFast.packedGroup 6 0x21241599014814f123424583be811310e4015801906ae3f4c768808907b2094c1328e010076020c149903b0d7a1a4405342938986136426e8fe50c4a3f9a132c08904a610e41ec802b030f061c78542538872094c1d28fe484a702243928ed122420f641ab8fd3098612c426c852720761ae43bb86dc81130ef47f3886d1da210e4261826509b23f9404484010c4902260ea91211cce022435a915a81130d647ec80e70b1e0d5c7e983551f96009c25f834b0d0e1cec14983bb05ce0d94339808901063c9c7008253049509961ac8fd910da039c2c78ed103aa0d5c7e983551f960d2c132912120761ad439d8b4b07760d8c1b283890ed509961de8fe706b23f6443680e70b1e3b440ea83571fa60d547e584390ff2130c1a584010fea3e8422182651fc613b40f286b50ed6149c3128fe488873b4478084430f4d0ef61ac8fd910da039c76883571fa60d547e5834b09ba0ef473387f51f4207941ac8fd90b1e1fe435a86bb0d0e1df45c98b5305723f8c1328f008feb0d5c7e983551f961fe41a58bbf1e0201643fa80d71c011fd60ea87f490db0d2c1aa8fcb06ae3f4c1ac8fd91da23e4c1548fe7077a0a9c73347f58076020c83a43bd8b0a13740ea803f0ece039435a86bf0e760eec1de836306ca1acc1c4c3890ce51e9e02c84f303ee0ae41558f92887321bc3fc835706b210e47688edf1dc2431c06b8dd7007a020c051868d0d261c4c388886d220510e6437835706b221c47e98fd9087221dc3d38403056610123d3c8850f4e32dc3fa888890ef0d647ec83dd07be3f9c1598e6690e31fe400c802b06b2137c021903b0d7a1c3c1ad83d907b60fa473d811702d6035c1e68e0e90df1fe41ab8ee51fc2404402180d71c26020c05186910d7a1522436c4a116ea215c77248639d660aac775485789ae0e94774484986ae0d6480783e31ced20b601d8d5e879f13641e7903a8ff30d5467185dc8cdf0d5c1ac863f0cde113444a47f186ae0d647e983e1201d1eee2798d3a8e4b0d642fdd0e71fce3a1c1f1901e8bef0e84446443b90c20e844474315861212c41a584b906aa0d643dd8849065e215c43e88770912335c3f881c7105a1fe444385fb062a155405e886d10e221e422e86690f4a33d46b587b302ae1d741b0886f02321cbc21483af0b7e0e1c3b8851710f617dc21d87410a263f7426b8724862b215c43e85fb10e205340aa87f1062a218a42bc85719ae1fc242bc877110e21ec32d885706122124197835706b212240e3846921ea1d743b2877123963302443c3091092157c43c47f986122124063886c86130c2470c824110fa1fe443185f50fe2378405e887723aa318411290f68ff30904185882c8ca71fe444387fe8613386471585fb0612009c25f831d0496444c32980cd227e19bc92e81d3066e00ac25c835502d206fc6cc8d4f04223d7a715c3211059386618f8de1848220b26ddc3190fd93676163820c9a6f02748aa4d1386aa0d6408f81211a1b216c684c3a11115341668288990cd22272682c6630cca225a680c35902261012443c887113533b63f683a10fed221e22e88948f4f0d5c1ac87a68ff31fe4231846911211fe63fd845b0ff11fd63fa846b08d2221a3fac7f508ca1fea42bc35506b2171c2e28857074221ba66ec1130811335e18f882c8bf70d5c1ac85fb2389330643185f302ce21c265dd01d1fc20f848144cb782ba464a375c1cb171e1bac5bc48a7a016229a659c9891626452c56f4c9388fe102263bcc9304fd277632b844707a9275e7158ee691773b1461a8fa483d3355c0f480611926126a1eac59907a907a663b831713ba01bc1ae88bb13ae19940e581e9023a0e7a651c413081131de4ee806f06ba27144e388b9039631ba4eec9c31b4e01bc18b8b4918ee346c3cc8a0713e223246dd89dc993b38c48854c7785ca17640f0423782c608da637c6690a2607a2632c1c708ba35a24ebc9d71415318623481c72169314689d91ec989b14f417e824c986f111c2044805902620141408806981b11cc88345318a6214cc32b4ba5974a080a5edc11f05b247025d2c10b093527f62a9854f09911b2685984c90a6a1b224a0c99715fe2cb45178b32922f28144fe88cb18b6254a482c63f0b4522d629885352225229e4e189b9128e28bc4e447dd9bc239a476a84cd1da51f1670783e11c311b6e83e803d22fd1b5e23f840a809b09fc0268c2c8a5f14d429746cd9df6096c78f45d18b0e0a4a2e5c8a70815172663789168a5f2f1c123809304fd126e066827e835305340d44441a2a21e921cfc51313e50e462ec8d9c864f1b3436b828685d712dc142c4af0a2d0996023805f042a01ea117c44107a908b60fc827e83770b54140857c8353071c22e849b22e210f2058c2d522cd015e8128573204d015600081a900aa0acc1154055981a06a402a8d011b120acc5ed4055981a015c6848327189a137c021903b0d7a1c3c34886b50e261b2c04081a9016231dc1a6820903ae0acc5ed80e30ce6016402a81bb0a5e440c11786db186e33141c891fd05d609941d89165230d06a66068d0d035208b20ddc39f19b906a60588c771a1a010c26f80571a1208240db81bb035206c41938c4d20761ad43438c3507da2f6c1568c89057230ec632800b23c9097e1f39102845b303402184df00ae34245d282851a0215241f38cc08163)) (q (ReplayFast.packedGroup 6 0x3862b28d6a80e30d541ac85c50b8e3432027c04f00e21fec089889704a6226c44c865b06c60d541ac85130902340465b8409086622442d283a1091617cc5cc85c710b501c6027889b009e1f5444c80e1109a21fc063856500e1038632d81c31a261ef41a5835506ae0d64184887f05b6022424786fd0e021be435186ab0dee31ac07f8101112e094c038819701861a34070889102ce11cc22688672326191c8e581ad0852171444540e188c6414c2c0817281130b6c0a340718cb6070c689836306aa0d5c1ac8071112211cc8c9844d028a06b432385ed08522c1c44540718cb6070c689836306aa0d6424585f3029a0684943877110b61714684404f80e2061c027808901c2048c18a8151062e20c20a8c4690cbe071c87a875f21320d642398409232603f40a28170824711a432f81c721ea1d7c84c835706b228bc16d889302ce11cc434912b08110386234865f038e43d43af878d0eba1d3c1a585f3029a414c09180ff0202038418a8329145e3b6c30b82db0f7e0544625916c81c30c5c234865f038e43d42f9814d06720c243b2848902a6038441e415386720c24428832f02a2031c4404151838e43d43b4848906aa0d643d986af024217dc42f412388d2197c0e390f50ebe426480340e190420cbc2af87710b8a171c4114071830e013c234865f038e43d43af90990eba1d3c04483d901c21f4c2f9814d20a610f480387df0cbe071c76d8039010601c2070c35706b2059c23987cf0812052c07e817080e31ed4234865f038e43d43af878d02d60d2c072810506ca185c40486950d32169c293873b0ed619cc3bb83bb0b86048c1b48411210d013e0448359009e03843e0404f81120d6402780e10ff9013e02786a30ec24692027c18701120d541ac804f074201c407087f70242470403784330ff101c616d831506320c5c3f3404f809e0b646dd8110809f072c32f835900e2102422b90f50ec21e5c0278bdb09021fb2038c0fd022604f408f87ec809f072c32f848906960d64373804f00e2054408f85c716f20dfc8e8813d0bca076c07184cf09de014407e803320ce102434a84570d821a1c3b590f518fa09a43ae8561239505461ac87ed01c3044c240840880e316242d385e4809f1b9c0e5835506b2013c09e811f0fda044c73283771cdd013e0e5865f09120f641a5835901fa00cc204845721ea1d743b4804f01c2041c34a868702a20a940aa815304d21ee4038867284d3171c5bc85d10bc905461a5835706b2059c23b87ef0f6e1fb40a88b0323a1013e3a7845700660f641ab835921920a940b384770fde110c3f691cb0bd22de435791d104d213ac071804f03ea041c34e86c6854b0d541ac885906fe0de41bd8fc8830f0a940c3835706b20e240a6814b112a059c43543898fc2072c44f8665054a115c87a87610f2e1b9c351808907b20d541ac838901fa03fc8698433081a0e8443082d916f22f6c1bf8511077a161c1bc837b0b623f24615878a8713072c33284571ad10a963f082a5113e072c044835506b2100c20480fd234a1d84351813d05b2240c43042a586aa0d64090811f087502262d280890fc2227c15291a50ec21e5c1de82db06320c52152c089113e1f842d287ff071219941aa8359054a0c2418a8855065e0efc3cd83bd05b2206c43083a1111e048421c8f45018e220a21cc66f05c10efe3b291a4877b19941aa835907790a9633281cb06aa0d6416d82a5077b179461e85c7087502262d2865f077a0e240448309077e10e43e0844305b617943cd876512f510e61ab8359145e11a41b282db0bda17cc22687d2877f0d5c1ac87fd08d20d942f685f3089a224a044c3bd071216941ab83590872113432983bf062a24cc875875f0ed21e3438186a90112224a354c79301120b6c3e943bf8b4a0efa312c51310b918566cd8c351ab510e62d285ed0872464c329836488870d541ac85c50b8e33b221cc5ed0c8e197c244835506b205140d68429087211a43e087fd0fd61fdc3f981cb065e04842e28400887317b42d283648803159445e43bf86ae0d641b285ed0bea17cc226830510c90ef62d28481077a0c7c65b84c3096212fc25c87c71062072c2f986a8877b32dc22d831f10610e261fd801886cb478435481cb0f810d8e194832f0612213217bc35f22150a4e12b83070499099633582810afd094e2ae887e830f120423f87fe811317cc3308614805706cc32b40278f8a3802010c2651da1006621c80270042006483b87f906aa085c1d38d5480331fe400c90fc8043009c04487f9096212e41aa80211d82099410b851a8043022401e80270ff2008400c835700f60a4c10b8e21185e3ec2013c08908720d5412980271db2137c0218e210d7a1a44387802b0b023822015c35906aa3ff4015835b07b20f8c0c38e70804f009c1b18252804f1fe4010801901ae01ec14982150112009c25f8ded1bae377c26f80431c42016427986b512ee1b0412c87d70f76093415c82f71be50d8e3fc8019004201ec1498215011210e41ac803d0106028c34686930d221b0438886bd1c423b847498857198a1eec8818e2d05720f8443142938ff202241aa835704ca137c021903b0d7a1a441b183750526404a1b1c08906aa099402187f906ae3fd4149c0d70b023552132ced906ea3b9a129c08906ae3b7c26f804320761af4387835b0fe2) (ReplayFast.packedGroup 6 0x199462a8c5305e60bc42c68083020203fc0ed91f10f661d0c00786e323a22e4a1c9c3c10725019e270912280c7019c03181be8f3b16143ce45698ad21f7c73f83e71cc91f7e1ed83dd1cd915a62b48e8a8fb719941bf905517b51f5e04a81be8fab17d48f0412b85be04aa3e9c27321a91f3e6f78de706f60dd46978dff1bd11f3687d85bc835713640f24069835601a227ec1ab09f914c60d585308f9706ac4ee43d583560f522a5c1ab0a951f1e0d58c408f8b06ac8a2408b8356022a2ccc1ab0b3116460d585908f8306ac6b647bf8356321a3dec1ab1a2d166e0d5859a8f7306ac8d345f7835617da3dac1ab2371016e0d5805a8f5f06ac85f465783561eba075c1ab01d5192e0d58656837f06ac0df44a3835601a41b84005801a0014051434585b60d120d5cb83035510ae8be9068835710ac0d58c17094634443da864a894706ac60b87b909462f723dcc42b0356305c5ef8cef07c6192e6088c35085710ac5ff442fa12e421a215c64b172e00ec2158cbf09ba10bc92b476ba41a2e82322d0cf0076483228dc4b7095e146a249c4f30ed510ae2498645085510be0418081085d1ed61f083ed19de2f145ee467b829a3192325c1ab074e305a248c4e5092119160d58c1707f632aa316c2b9172506ae249843318222e0c65584df0355124629a862704a2155a217cca1126e31121e8c5870cf506ae0d583d9169906f6289895483731344020835a836702f47c841aba18a124431687b50c8a06ac1e88349130a0f440de81b9035606cc217864b05b63222217c62d0f6a124459443d187a2124c158842f19562f746c48c108f6f00448c8464b8c5a1ed4456462d976e0f445a78ca707d22f6459e8cee87a3191432584570f6e0f4431647b78f6a1edc3dc899a8f6f12441ac87b708b2117c4d547b789220d644d28465133d0f463de87c10f7e0f443e283eb0f6d1f165f683e9197d1f061ee83db197d1efe67f83e7194d1ef63da87b9133615544b087b50f72266c2aa84910f7a117453247bd8f6a1ee44cd855514cd1ee63da84910f72264c4ca47b9892211a42318b268f6f2fb41f38bca8f6b1edc3da87b908be0c7c1918a808f731ed4248831f14ed1ed63db8491063e0c8c3da47b789221edc18f8a648f6f1edc191831f14d91ede22d831f14cd1ed6232845914f51ec61408fb6888b111461b459f8392167a3d3c2af23b107c60e4866703e11e7e6d38d1e8f3b03941f183ba8cf7136c1f386110cf61e423c7c5a505691b7623d815d0db91e2e270855680d301a4646475b8cd24462392c1cf0176120437bc69d03191b7e04c853f04911b760e79092887f05340e3843e8d9300d46194327864e349a363d10100590c06354830102d10ef633383bd05ae171c3ce426989f609a227ec4fd22ad19ce3608c7d0ce609643c7401980321b22358c01913f91aae00c919481df006407746a9803246fa0b2c01902c9033e00c80ce8d4b006436f469d803245a234cc019227104b600c812c884b0064212469580322462342c01915a919e600c909c82570064095466f803232b2336c01922d5194e00c86848c4b006485446178032477a05fc019017d17de00c90728bdf006485940b5803202d22f6c0190f61179e00c90448253006409445e5803240fa016c0190059132600c84c88ba32c4c4c4859d15bd162613982570215160e2c391788acb17043b5429d81c6161c14e433f83920cfa015c1b1005512c60e384b0863b01dc18e42658abe09922b0c6631e6d10e61e184388a5719b44bd42f981ea0be2288c03b0eb5097e26d825e89e3137c4e84127824e14aa275c66d199d130e1969286897f383482c44b9838e35a2258c65f1515076e0ed8678890700ec56744778672160a230c1c317a1110e16d883a8877199c4174439896e17ba208c55d026d07660ec908c877f070c5c743bd8cce31e2114c2f105e608a427842c98bd60b221c4c5c70ee50b2640f832110a60c7c3f483bd059221140e287930e060e2442543bd859221143e582db109d0b2618b881e834b0b2c164864103490e260e384690ed245321b4c4fb042a430a1b2c41323010d8e8bb8c250f550d66230846b08ce2cea1abc9fb129e27b45178a0086ab04bc2ec90511a3d0d2e09c8d80868719ac5b7431d83f6440218ac3791f390c26336912c854b36341ba8d9284df0ddc1bd8fae84d3085428d422d8abe08b2129c37b1e6908b60f5826e839b15743a041678a263f5a088c5ab0b4e1ac2038c5c705ae1792027c48f0801006602784350031013e038889902ce2144184833924de1e7c038889902ce21441848339009e04440fc8173833a126a0b3c071009e130c25884bf097220fc18e831502ce0a0444e4167809e0c7418a866d12f61da438180710fbe072c1a141538e7647c2038c17302a60d541ac822d074201c419c811106aa0d641d0866512f61d843cb81670b4a102407e81cd0f9a20bc3ed41cd839a0d541ac83a10cca49e408c811f085218942df88f082cf17942f385c70c4901c6129804f06aa0d64038888b0742216c3ea82d91a0a225c0b387fb0d4a1f540e1835506b20e8442d811f009e04f407e85b91925094e206822d809e16e4027835908fe10cc201417382e6013a0c3d0f1093105ce18d831482cf120c1ac85b919b9054e23f804e82a30dd47204145819a08b2091c55f0af5))))) (q (q (q (ReplayFast.packedGroup 6 0x21e17282b7055e0a841568bd9058e021c0ce8bca97b32e944d2cea71f063d2c4d28e46810f19c419a82b70a62155c26584af010e042c42f82030dba444a043cea71f063d2c7238f651a7e00fc043916e97a3067441d46dd85fa1b725e5c335061e20ec1638ba50a5e43724fec3d913f91aae18b82e4887f117421f41f185b607c200cc5eb003106ee0e481ba80e3199c038427b84f61aaa312c5eb0c4917b62f585ec90d3198c43443938c020e4a3d7c1eb0f5d1ab60e186ac809f0cbc0274bc58cc6478a0ddc55f0375185e7d98616977f0fcc90b4b059fc23f9c1f58e66952b34fc59a42f985f20ad2087cb131622196c2d9891b160a2a545888adf15ea262458985c502420cbc0874bb787be21e47ef4b999e9e30d474f4b9793fe27b416d88c4972727c450382db119110e6219843908691a667d98698920f3e8c7d683771b2120be16b8906835f06bc41740f581ea06fa5c7c58122be421a5c1c30b245101ee064824c80bb46c400a807b0866016c02e881902d124de21983c90c8e24da193c25b064d043e2fa810e96f31a145a94b7595a2167c5a246138cc2184c3c94b6f80f2179409487b508512d8693784970ec21d7c351878d16c2050408f8abd157e2aac33291ac96c32484484865f23592d4e04a824c969f3fb443b8fdb0ad12d3620287b51f0d01b6094841300d90f563da83d49183230451788a096970a2c2904b3d91c229fc16d8a50801f11740074b3b81b603540df43c98792192a105c8e111ae239c51788a28167018c10540ab815602cc0164b359eca2cbe61a8ea6965310cc21a83f507412b0e4e5870515852c1e6cf8a3896070c2453f440186122382087c14b08010426084810f00591de63bc908295ab29549378a7e959f3e9c61a8ec68d3b00ec3b541638d3a058a3d7c2090f5d14ee669853a8f97287c5188a6f1962297229dcda7098e0db2222c64b0f961664222853a95872a044708a7f14ce3f344b3479f8f3e0e424e5ca5114aa235c52b89cb14952a2e0b2844e929f475c4a74a01835a026c2f349fd87a617ea44cc131037d1efe3df8898867f047c19f49dd81d6045a3fcc05b0ff1255e233846512ad1b7636e832493a301046e0486d90da2c022eac5d50a0d269601f8e448ceb00d433a445988b226924d7c0eb0f6a101a4d0c3550865221615388848feb2d6c3fa416382c60c922dec4ab096e16f21cbc09702ca0e5a3fad1b10bce21f229dc53b0c0d01a603487f5037d176e27b85da933700045b0837b18d126661238245096a41ba4caceab1d460dd475041519c9605447214993881210d2274c4e909de13b41b88ef68c1b18347b149859d3a3a943068eae92f70c3c5e346e9823e1ba48e845338a66181a4bbc095250524de8558819085103161f680c49267198c2f448698cca196c5a145ff89c618643e24303860617fc43449198c6a04da45ec4e3056916462c88599080d22b669a8da51c11227e27092492276188430d87c4913b04e4892489b852a0c9244cc0c9017d03ee15082ad01f5225e4d7846908b6268244ac5d90255224e27c917a8dc319440db8426821b0434016460d8c1a1b848f848919b7203ea447c651066606dc21483f524260fcc15a483d907a1f1a446d069219a1e72352c0ab0d49222629e8888882b10cc20a843482bf057c0df80f10605130626084b30aad04c600d81309117079c8c0488985fa091a443c5992175221618183248dbb1b74303408b9102022c0b44883839e063242fc10b0ce2192a30ec61d10bd220606c80d3037d21fe2e9864a90f721ec699837b1c1521f684782ce85f712dc85d417f85f642dc192817f0759083612c82c9066e192c13f85d30a060832438c8711ba521ee6fd8e0306f234c243cc3e90ad121de2b483ed1fd90f261e485d50991105620a840890e337541ba8dd8905f2ae44178b1090df107c0df486d93322cbc5178b3490d7444c321925c90d3180c2644867a16e0eb2432c3e307da3842431c7b5217521866e38dcd07c2372242fc6230c95217623f83ac90b7216c1f483eb1f51216e7d183ed1f8121661f38e5a90af2cbc59a8469133121564d884651351214e1f683eb1fc1214627e83708baf175c7358d4906ee39ca2ebc5d706f60dd46a245d79a860de473145d38bae174c26446a98d52213e0b28452909b3a148a7484b897e2d02424cebb1d8a0dd475e48459ab23b9c1bd8ed0907f14d42644131804604c23f4c0ef0fd120f617d81be9077186c310864a9063367c5e3482f85b2246a411c19d185919fe1b791ed083619fc0df48218bca194c04d481f8866328c21a481b86f635ca2d4c5a90d1f49a434742539aba206c1298d6e90370dd41bb8d76901336e487f47ff9c2a400c70047fd8a0636723e0c1eb041206fc2f387c08ff701846ab8c768ff304c40df47f7842244c23fac41b06dd1fce27c92488fe3234c46888d9196223723f7cbf522b51fb6199830f05fa19c43de445182ca11423f5cd1b08651fa690982b48fcf487c0f147e1a1c243cc64c47df95ee0b5456147d1842e147a211c12908451e1601d8580889748a430289348057112c01546e38ca600b41eb80af0bf305941ca809a8b1b28bc53f416382c6057c016443d8062028a179c7d1206d076e8d2908520f1003e2fc81c709321d743a7878506a2053421e875f21321bb43b086e70656) (q (ReplayFast.packedGroup 6 0x13e0e1804e8fd70c245294557897a155a3decfe9186a3bb23d4c51313ad1e7e8e78a068edb2dfc4e9476b846e00b237dc96702962902370c4dd20691b762fc84868da31bec899401581ae00522b7c16508a900a60c280288ad318643de44238f6a108a285c335233a03d607880f48a0f2d3c2b483eb176d111636c82828873101c20587b508e60f5a1eac5731fc900ae01583d48743155412b83132451049e28581270a0d0d16085911304050c06270902084fb279414089cc83c7010c180417f8ed627ca0b4c51313d1049e2858c7f07d240c2043c6e10791017619a887e805f152418081e2802b00bc18c83310ade01bc18b830500ba40040f48433002a46c46d7812f02d10176017808724ba190419881d30ade0c64182805d04820c5c8d88245008e10d41ec84330a3e01bc13e87a7200103be11a8bd8819f010c093402f8ade05fc0f48807019e1e648058087005e095c190830b066a00548d884350866268421c86711a360e8463385d9075a017c0778444819f00bc043856f02fe033c28f843507b22b3c2b988ba819f15bc0bf81e900de10cc21a834507ea0e840678a0a868b021c0bf81e90ade10d41ec89c506420c7c28f8345109230d47d28df51ca23e8c0b781bc868b07a44d09259056a0a2c1a28a0a82ff15bc043802f0a3e1b443cc8433086a346c09785d907b2017c6ab90b920a236bc633817f04f91b4628f8f4f1ea22ef471f8e9f0fd636241cc8f588adf1b4428f86dd03d20c6c017806f062e271c45c89c5138640044e48665091246941828d1f0eba26dc4df832b0bea17143b6856d0ade40aa36ec6d1005e46c41208317060a09146f68f811e2602043228ea68da3021c36881e90a3e00bc03788c10f322e4c8058d1f063e095c19085b306160894275849d0dba1d843ae871f0e921bb48db879f05b627bc3d689ea8f3f231c79688c28da3147c04380d51eae1e6450e80610ff61ce41b7453f91360ad2200c64b093631321cfc03d13a10c0601d803f1b8d0b1620088d6841b299c5f38a6c82ff24d41d640cf93be28143d488ca810f021c0bf81e9019e00bc10686ab0616095c914829993420eb2043c17f002a46c406782ad05420abc169802f00de083418b86ab063e0c8433e879f097a172c043420d82fe033c037820305ba40020bfc20d2362033c150802f02fe1aac33e84b50fee0e7a0bfc20d2362147c06782ad05420abc14c82dd02fe48cc13e429985ca46c428f8433086a17641c883d9244e1b4413e420da362147c06782ad05420abc69f827d101605fe17283050d560912067c2ad05420abc017851f2362005412082e5019e0044273830102fe0c7c185832104ae08d410681e905ca347c112851f05a601bc36e8299004235e42898fe3227a40b20bfc337174a042c3fe82c522262cec4bb817f0a7e18741d640cf802a46c42f580cf0c9e1fd2180c02f101d08362f585d3244e033419b84330ce20e440978205222a2cec180820c901f147c273880b0bd610cc21a8391040a355c4d083a1078617bc26491130a7e0eb2405c2b7134910ae30e867086af0f6c80f4087929225f41ab84eb010d09f6421842b1bce3c44040827c885730d46e78eaf1d2e388c01e842b2475201e2f588048fd737947ad8e9f1ea61f0e041869c8aaf12bc2ab402f8a8200bc18d8317060a0c643e18946837b06f44a9416982d22cea3e1c9c3139212c44db46dd92aa281c50791d513d10d164a98a0d140a277c37588ca8533280c5068a051b7e232a0a4c5ef04fd049e01e8dce805f00bc3cc8345053215040378251063e0c2c19081270b6648e436e897d12922d8493781488dbb37943e18e9e8caf46843364439a22a1faa017c345053200bc3f583210616355c36e4345853200bc1a28ba50406042c8f491130872430c2818bd1227510e68d8883108650d1614c802f068a1e646f28e9f08720674187861b0c42195c29787c389063c3a21cce9f007631747ad84d30ea61af43878f4f24660d6a1a2c335087215442a68bd10ba617643e18807101e205c4058345102510e662e829918a2402c7a8429985ca00bc150839f08720c84185829903d20b9436e802e8ed7144c4fa46dd8a9e07743388433086a36bc1d083c30c0e1ebc35845079fe20fac7f44453962e12c4570443985320b9419a8ba50406042c16388b52226042c156883b1766217c25786dc85330a8414c802f05ca0e7e1c8843285330ab415782e5066a00bc0ee82c7058a2f4414c85530616153c6ab839f0fee37743388936873f017c0ee820508721ac214ccc5d227647b417282c5058e0b4c8288e4910862b541cf851324c909f66f38e411d4200e43b5402f8a3e00ba103c03d17a9049e8f4805f040e033413e402f805e049c3cc88c0824f00bc2a088c116b6049c68d8b9703d22e942a9854f21ae46c434c85d3008e0b3c16581ad05320e941cd84c9063e141c48b864908a63e1a5cbcb4914392d6e01788c10a822f2c0f4900b16b6011c1d2831f122e102c2488bdc922f16cc5c98b97122e43642b78741037a316c4664bdd87b200846aa8483186a3c9a5ecc20509912f2e6ab8a1c91833d5c0f490808d33174c34c402f8a3e00ba043d1611182233a017c08704a20abc15082ad0a9e154c17282b721ae26940f483a50ba62f2c01787f4979700846aa839b1efa1dac24180831e75) (ReplayFast.packedGroup 6 0x177410e893720e2077421a811b08660f6469683ad20a20fc412a852302ce16a42a386c3005e45e42c191f90b0a3e5a0b3c5a90d8621ec61a83cf013e059a481c0d901a60e9c20584090f6a240a432c86512bd240e06980af005a01b4219459b882e218a17fc59b05fe192a242c485110522ee45d8b2c91f7042c5258a6909360a0450c48e9a08631da465c5c7156914c62988ed0918327f415a47ff9dce027c80947938f261ffa1a3c623068d1b867b38fe90ae63faa13ec27d13cd05fe370817e91772aec57e489b9aae0e02432cf1b12d11196432846708ca25b22b3c56714d122662e38a2890cb2a0423589668b2f165c64b484594ce412c52543bd9462294453f83bd102729f42898a7e8e13095421444cf89fe192a266cb65099a3fc426a8fee899b13342678ff287ab0f547f14075806e0d6c384807488931124204479f88e60e541d6479390260d9c42246018056095a226cad112f2118c565424b8c0a42dc125860108991d1628987448dc30c243cf41bda076386c370416982fe06f443281c50f261be437691b7229605a2447c9650ba521e64e48469138521de4e089c308b62722382d0f50e0a1d743a78a4f14ae44a44af486f94fa2a0c47191bb146520fe38289ca904315341e441c1838206342d94817949649bc5334805869a0d3c7e347eb91f624523f3c489091a123c58e47dfa4de24fa3e7c957113628223e6c7af041d1f260a582f4812709345a980931131194e32987de829317ac0a447c190ee115c43c47a989ba429a3a5c2df00291ac60ef883e8cff018433f467383ae19ca114c6330451178e32d85e280db0044036408b81b2022a34ac079104104461a681108bff187c2ff4689866a223a336c1dd0f81117e27187cc867f0b5419f44599512116422f45d3950229dc231896680d701ac10c445d88ba26a44d8845b134510562e98414859f20c4167465385b61f2220eca7f096229120dac1ad036a1072263c5d3098d191e10086a88baf00ec3f3453b8fd629f2278ca150612287a00cd13b0aae006222ec81708d2117459f44c790620b32241ca29061228c220ac8310d29095632088ba83c308cc4d241818cc615e20acc159013501960fd866c805701943e88065002a0abc015417987ea240a02dc18102f2016a015c02b082a0294156825104aa0f0c1d2839b1c9212dc29d87cf02de0f340f08ea0882b0944032821124710f0e48b84f11dae133c769402b8a9e0ab4171802b0aaa0e941d4839b04a20c2c2418433086a19c420a83d908121f641e186070c960004115874b03c1120e2418021186a049c5828375239a3624738402b855e00ac21a843308260e941568408896f3aa461a8f66805700ac6ff806480570abc01544839da238044378f2688330c2c303402b80ca005417182110936155416980db01aa0e9433882ad063e102c02a802b0bf621b43d4894080571ed401542d18c82191c8ba41e1807a0d6c38886930d7e028c91d8549118101961688065062e0e048ac84330832355c10e81e080cb0194168c5550a9e0e941cd825520e2480412884e121f22da428b84b709f213dc88082d1068e194c3e24347868e19c2168c4f91ba222b415682a1055e120c71d88e91e4e3d043448f1880cb0c5c128825500ca21ec361825305d20ab415785d70a8e1d9c61886bc80cb0954838825100ca232c40286ab1b4e0a8416884c70d61274e0328bee93a33f5480b83751fed232e6ab821c8fb310cc40c88ca8a77388c61a8e4087230e4429d43d788061f641eb40d1a15a03441b749cd9b063e12032c0651aae12ac84f49bf8a262f12449c4831c011dae44992488ca710d42198429103236e41fa86070096194c3b547d98fb2102a4d5c11f1e89255e4ab88c6902f205c5a249a583f600b242bca0f140e11a44aa485590ae2154233846b1689267e2da86b0926f24dc6d3498fa302418c5f7493f96ea24fa4a7caa7168517b6937846708ca263a032cd570bda019413c493785be2fba429ce8110a640a2443d23d126521be48b836690d3157c3b8456b90d2197c3348b468a633b841f08eea8307060c0bd81be883b026c094402b8056193c20e8886805714c42b58887005621ba48bc4f109ba134c7f848cb9bc6113a432d1c914190d5e65d835707ce21921abc3571fcd231e4a789fa91871904323457d8392157c2be445f9356117c4cf46478c8e193c1e4444981ee1122460c0831d3122ee323864f0ca20f22432c3dd1fb1151e2a38f771fa20de47f8486190c221946b18e06916b28548858a48913711ac4a845698ad244123ebc0930fad0c5650c8a6712c229641798a6c854b0b64555426f862a09bc152487f958e0b54580485f85b20b6c55a485b91ce3a0c52b473994ae0c2454042ff85fe1ce242cc8e12096235a424c85b1ca22164730447788ee25d491088aa862b3e9418a8d8a906306d4500481b9ac2236a40bc4631671204e7a1881b1e4d203e7d58d8f06ee3e8239cc53d0c0d14066ab85008c5f1ce4805862e8e73147c4e188b9138a271c24486690a26453c7dd875d24fe0c1418d8241136e27244d987390abe33c44df434b9eae0d2c72342cf8ba60b3a280cd1b06da334c28082ce90171204089840a900f174c16547ed860a1fb23fec0eb1e15043608a810c8fef0a2c0f3462f938e18bc3fac51f1f7511661ac846508b1))) (q (q (ReplayFast.packedGroup 6 0xa8e24386dd0fd215ba150c0db01aa005403b807900de0e141cc83971676046415083d906ae484c6bf42a1862a2cd40938403081626bc37180fd181a0a8450f8a7f04b6471a150c84d12ca3c24468408d96d20bac4e78d1b0a161a6416786e30bf20e64150845f06ae29645318a1914d629a4533855d011905265b489cf0ce21f1444481490caa201c20a82a705520e6437b853e82933ef47608fa11bee3c7c26b8366819f096424d81490216132c7b28ef91d4e3dbc06782a2860f3ef47608fa11bee135c89383670a4e3c7c36f8fb083630c1c0d89203113d06c600a8307249213dc1cd924f01ae2da40d8889e860f0e6c1d284e116d20bac2aa8307086a015418e831705d6273c33884190f890c7606d80d501ae005403b807902ca113c59d886304a206d2183d24909ee0e6c1d2801501aa493c06d80d716d201dc03c825103620c741c48317060d0e265b482eb054206d43b5431d8bf2058401643078aaa19c492484f707360e94270924f01b6035406b8b6905d6273c00a821708661f6434487c516de08dc30342fd9f4230d476042e59d8630d47d141b7862e19c20d8c1b1036e01544048694858f13cc02c844485432d3415983d685333db461a8eae840b1f3c463417f87b6098a0b4c5ad1d2a34f2093cf27186a3a6a07dc4130ba903de83880dd019a1f1a077c3c30f25013e07782d3005e0a8402782dd01ee03ec101830702fe3dfc4d082e481f741c40d182a105ba03342f5812723160b1c10284e701f60674187861d10ce444a07dc3250ce20c0c17e80fa81df0c84185831f05a600bc150804f05ba03dc12b822501de0c1c914829902d213c2077c2d3005e0a8402782dd01ee41c40d18257209e0c84338830b0466049c3e9804b09ce03ba093c49b0c9e21f207bc0bd015e02dc1d382e51002042c1019199084a46840938881137a00b407b840885cb05fc7558e4b1e9a3e247c58f691f0a00fc1e8404f805e0b9418d830504820c64355804f117103ee16384ce809f271c4db89b51392251c4d989c51376198c2e385f50296047c02740ef81de03ec32b43079b4e0e42173c6411209009e29883cd004d030e33280c2846341c40d181cf0f7e462a103c20720f900be156802e842714ec28983ce838314f4124418f94d2144c535416792e222c44d4898915922672061c669150501ee52a8265144500be171807b005e227c03d802f04260b4c06181a302ce063c36b8ccb102e34fc085849b036619a42428230831f00bc061807b034641c40b3804b16d2084c28482d3086a063c23f885d072a220c62c849b05be07042314167805e030c0d1807b04261424169816705ce115c183820d102e20fc0e78d3f20ae06ca183c2130a120b4c1ec848108e60b7c0e08b3485cf220c205820c82cf0b4c21a843307b210340b3848107e211cc19282df05420b9c0e08985186a3d243068f6c838316cc08585991996126c93785a90905059e21a82d3075a220c0e08409070a0b7c40c859902ce1172118c8fb0d2e21940818ce9036729446b28a7c831f10d4219847f08120f1420986c6818702ec06185b3016e01ec017821305a60e9c5b48c591206126c21a82df08c6166440b869718b621920a6c829050220e2061c0bb00f602dc017821305a62da4481820c80f700bc05e802b04ae030c0d98fb5060e273c03d40c380560c84017831f06160a844e78b69017a41c4109850905a6095c11280c30cfa48a400d83ad0d0601f40a688ad02fb05f43228dd0829b115c2d9843520a21e7c2df86d1031e20dc2f4879b0f2a1d9437684991965030e05e804b04ae089416f9071034634b416980ad029a126c2ac80bd1a5a2a5412c82310816030c42a885310d9030e2d980c3063a36cc93785ed11950c760c785b3063a2c4c4c4846b15f908c612c85b308ae030c11886d108e621b41c4926f163214dc4c6438993522c441da8b44818716cc0618db324de171c55f897523aa2aaa061c18f0b660c7448d8b1315ea21cc43a85d113122ae456f8283091e03fc19685c7023e17d40a586d50186418218ec7df068223cc37c8979231a2aba0a6c49b0c92156406682590b660b7c1698435086622441ec840d005a0c74036881f0732115422b91af0da216cc0a68389178636cc2bd86f48713063c3628b0f16262c2c55c85f3065a0e22368c6d124de2c6457191d513191b465888b4115de2ce43688a96829b16cc0a68db324de171c47c8ab712ea003c555414d831e16cc362891b16262bd44398b0b10ea17441418989157205342f980ff0daa030c26146c5a08e23cc37c8aaf23462b2a222cb5704b6111436245a9913236ca232c6391b65083656189cb08ca08322ccc813146229fc4798a508a8f188430d882088bb13ac382416788ba25945188a51102623ca017c02f05c6059a017c02b005d13c681587ff1c29120e57b8a9916222af448f8b0d131a031c19786691355118e27884831996157c1e7851304ee171c44343cf96062952017c2e3005e059a10ed26f109500be05e802e83c3289452b82811509046e53b8463150100be10e81eb05a60b7c08d802f043a07f40fd837103c10ef62b9828683c300bc12b82a120e2068c10e85dd03ba224402581e081f7166407d402f805e059e10e82df03d60b4c08dcccb077a49bc391402f8542095c1859229043a24dc1c0821d126e) (ReplayFast.packedGroup 6 0x40ec35e86910f0a21e44e842538406074c10b40b382160d1488981d3016504de28c9201034615040858ba50936074c10b88b9094621ec12986c3138a26ec4e183670aba134c09b4265863201ca10bc53520be372a106c31b1749082e18d840e836f16142c38f9883633a548d241ad821e0d6a0d5c59b037d0696385835a830f086c00a4169807630a4835414f829e01ca083c55d0abe2a6a077c4e1030e041c2a880ef030e05a427288a700aa00ba077c4e1030e09040e984e5095a0ea46e580ee831f157c50b41878aa213941d28187055a102c00a82e305a605a41064187874a005403b807901aa036c06b816909ca138425984af0956086c2a8839b2122061c6278d1f034a0c948a4925d1062190431f833b109e0a9c4fe83d7031e275a0d2c0790d0a0c1488e866d0a7e0f5c7fd4187841e090432a908082d30c641d484e1073605a40e784b3095a0c3402a8091020e03540ab8015037e01e432a8c4f048e20c20b4c3a9074a073c2598169055a06320b4c1a302af19e400a414f883a2a1a083c2230c5d01ce451894712ce06944b6865f12d2453c3b187830ebe1e343ae81cb09121f943f1807305a6061c120896b12b20c1428981250abe25742bc895b239617d42a185450b8a170c2e085df1a96258c35984a9215e25843d386bf0e7e259422d81ab076e0f04771407392ce06944b6865f229e1da4381815712ce06944b6865f12d2453c3b187830eba1bb43b087970d46072c3f287e305c609044b589590a2604942b08f07060a157c0b485e90af2256c4b185a70b56257431985c30a86079c359828b054e1a7c35f82f1035606540a78e2700e6041a0c3c967034a25b432f8186834b25ac4b3831b023a257a0c3d14f0ed21c0c0abc96b12be25a44b3851302ae41e20b3c73505ed055e4b4866302ae21944a3849b03d607e43d0895a82af25a44b5851302161564451815712be072416d834282af042c4b5855904ee1e043cb85130cc6228c1bf895b0c860b844a3413d85c6084403782d305be16cc085820b093606cc27590f50ec21a8c8e0811f142228a41408a328277072c0c3813c824f0cc419a8798821f078c1cf40f185023bfc13240e9850209943c49110819f127c140925e812f137426f8fa8811b114c4c54087857207ca03dc5670d2e040c432402796d2273c00a821500ee01e410b80d701b606c4013825700f60e641cb8099126a48ac59d802d0252179c07880f301d20234302809280f7005406b81b1004e095c11280db01aa2da417589cf042a01dc03c82170a1201bc1d6845700f610cc02a8087004608cc11b80950ff22cec08c809724ba033c07e81891ff616cc1ec885d08e60a9c59a82cb0b7e043c13a856b024d043e2d987e72212049c08781670886253c2ce890c824f12543b0875d0ebe1a8c37690990276049c89990e3115d049e454867b1215033e92e80cf117a201a067c257044a0a2c15489fd0642172c59a88bb127215ac24a875d0dda0bbc5468adb05022ba204bc623036d021e219805504ae2da417589cf005a142c04380f50bb60234552829308561002046c49b09ea0ad203dc01501ae06c40138257249e036c06a8b69139e085403b807900f600b4094808d1012193c328849b16f22cea046c0550845021e075921100a901ee00a8215042e346c0d880d7075a009c12b8079004608cc552807b248610d402a82eb16d2273c043861d08be23da043c25509c623da03dc023002a085410b8d1b05d6035c06a8027046e0a7c0d8825704662a9404a83ad249e2da44e7806f10ba1204239860700f6015459d8119011a23dc27183170ce2021a046c0fd21960c5c2108255012206bc3f084770cd2213433d88fe80f7496490882b4804f06c49278b69139e005410a82170a12009c2198d1b086a0f6406d80d501ae005403c806f00f60cc418d83490cb219043218b6f09361e7c8d7808d0232025c1828319048e06d41c280cf12ca12543ae872f0e9e049c0a487db11a21d3446c414994561d34508412794f22a1c894896a819f3654470409790de025c50f88e114ee28c453f8a81065e157c2f9837f0b8e1dba04bc37d11ca234446988d911be239c197855f0b8e055c2f98770811b035c59d9051012e0eb203dc65510de2e64085849b03661a5c334907f1e61009e92780d501ae0bac00a8215019e493c02a81b101b603545b482eb139e005410a82170a1201bc04684cb09c602440138247049220f408c830519962cf4334903d061a03f47fd884d07b21a5c59a402781b6035406b801500ee01e4037802706360d2432c86410c7e01ec1828319035a346c0d282a7118101ee19c82a2804f332c32a8d1b0a161b8c03d816b1016009c0a4407b8caa346c59e85b30f4a1d843b1871f0f060e0c03d812707b2045c4604127966a049c61a869705b60a82046caa500aa06c406d80d501ae2da41758015042a01dc03c82170a2e13dc0468609063618742ff8307075a195436f8d1b0a161b8c2018357029323ec422408d8a2e273c04687ed048d023606d8015042e01e403b821501ae06c4927805502920d2431f86590672145c27b80d516d20bac4e7808d060a0c640d6845f07b20a8e59a8127054230d444942a19db20b1c74941ad80aa036c06a80d7002a01dc03c806f05420eb415189af0d2a06b417c842701fa1fc48de884d0f95)) (q (ReplayFast.packedGroup 6 0x11410484ef000213440f58337066208ac5c68bf1187e2e840f786b50d721adc30086c10db219dc5d28697049e07dc13085150b3e0a22130c5130629093e02280090d3908ae02282090a1207ac12d81ef043648045c88bf703d220b402c8c8483df011419b860114420cdc2898a22824f0114284820903d6061c90040ed813a07ba022c0ed008a08ac04e8126808b03b40228127804e4802076c0ed041207ac156821b024e323a076c00117c63064130820903d60cc463480ed174a0abc10d40ed800230642a486b50d0e2f8c127803d063e0c840768261a27a348a076c20918d230645a881eb066a0cc42d282a9055e31ec10d8c8f01c60ae414780ed0522252c4ec89e304c2162c0b7833d0f45093e5d581ef808a08aa0d0c41324a905b61f68041069a161c07182d120fa0314127860f0c161c1c38681c302da1a1c3be916f23ba47ac08f914b0b8e1bc437986ef0dce068431e82c300fe14940f742d189aa16c4877907c84a30d3c249416782ce1eb2124c3d924622782036d1f7001619d2012c02500d9007e00d801e847b135c843415f8666057a10bc0450bed080e1a88804837f187c2b44179839e1a92036c01b0bf1007e00f806c82e70b64374413d8296197419787b304ba4752098c2df0a02347a08dc679034503be234805da06e12c48ea875f0a82089484c8d3704ad0136026825101de2ecc4bd819d0c42186c29a89772406077c2a3805d02622cea089c027030d01361289203009a077c0778bb31046186c310830f178e14bc00d87af05a249242ee40ef84a2013407740b3962e11a44c5404d809a1554026813d02360cdc29a81df021605e2026c5350922046c19b813d009a09443c582e901650136128811b002a009c0b980cd027a14d40268d6701b601dc03c8337022612440ef897716760904192823d207a04a42a5404d80560a8c0264173804e04f408d817304e60be408541738a6a077c0b9855104a905ce08d8337107504f609e8173023609cc19b853503be05e62a88255107505ce09e8173023504f6128811b0a6a1e2c09e83a5139a03343fd8f70827b115c89d85350f16046c0668337092204f406887fb1aae0dc420982e91c4a181443b413d88ae14d43c5811b019a0cdc24881df027a08f41c0801501b61a142f281bf01e603ac4c9413d8236044c12083248237044c29a834304a2480c3c5913b0492452436f801b012a0e9488e837102f20b4c101806f25122cec08c80871ee2046c45b837d0ba5021e03980870279080e29a878b240612441014179822614d4128824909220d0c8a4903d1ff6006c89d83710f16480c0bc8203842e0ba41c081d3040505e61b8818702f2083a1a2c3fd1ff50d0e2aa830f2291095612a8432822714d41288977074a02ec441811308690c760ef860524522a2a17cc02b030d0bae066862484230ad481e9212841b1d2c15a40679d0e38cc1088e791cda08346a6837b06ee3a3473a84f900ce37341d38c350ae2141a033c0671d1e08341ab4211841a353473682f91d1a0ddc73a84f906da0e642098210841b083406b8dcc841b083471980271d1a39b461a83750a0e39d4170c413169108361a180671d1e38cc7368043004e3a3426b8345171d019e7368e4f1c66083401580671d1a0dec1ba8d4d1cea3a1c0f482e10435019e0138d4d041a00ac7198e6d1d0e0ddc73a806704320b861b283a504231f0461a420d85c2009c27082111c9e0bac28b84fb04320832170c21105c2086c7368e8d1c66010c26f903b0d7a1c3c1ba8e751d0e0d9473f83a502fe3a2a170c2e11d1a393c73681e9183d0b861b18e8c8423393c108820b01650846727810b1cda38cc26f804317d640ec35e8691005e084424d80d71b9a38cc170878506390d8e17c8d4c85a315442a682d110750d5e3648d4c868b15cc7274343873239e219dc4d70ef10c7671e86df1cf10c561408a54860f211c39642f986f639b2178d0311c3a05bc746426f82521c2208dc897166d045e7998d7506ee3ca2043c965023502163cc826e808b0274042809d008a00042a486bd0e1e1ad4343818505e20124131820907b21b3c08b82ad0b2e037c04382750c5a33ea043c04304120f840438c7485e30c1c17882b105f2323c5b1837b00010bc61788126860f0bc400a42f98a3e0bc610481eb05e20ac4013821885e308240f582b104350bbe01e8bcc849f010412742eb89c244ec28b42e9805e088a170c03b24750b3e2c28c12858f230c2104105820a1e720a7c31b06320c140a742a19d320a8479242a384220052150c2a11e5e0ddc1ba8d71004e3cf2150c2a11aae3bd2150cf2505420ab471c913d055e3cfa150c2a1004e07ac0c342a183d635c416382a105463cfa165c4f924b50b1e6b882c705470a8c79e84e30a2e13e479783771e490b1e624802f058e0a8c6b842c78a3e3cf2082c58501ca1a6c3be8b15020a16bc32d813906c50a861508f3d05470dec79242a19e3a1ea435e868b1dea3cec29c8e390d6a1a1c0378f2506ee3cbc10c851b21423ce4153862d1e2d0a1627c828521410a7e26c842f0a910a4e0238d8482d3433c26c8527010605a435a91270e2646a213acf951d7230d41ec84351f35094e3bb911a826f085400a40b3a27614641d480152402068c1cd83a50aae04dc6ab80b30d62132c12980cd248e01cc43d86c305d2) (ReplayFast.packedGroup 6 0xcec68c83e7006e136c15d400b852604dc07e83b5006604e403684db050a0314005807480db0ed40198139026e0cec65c84d5052632bc1f5806d17f900ce1da806f05260cec0198cb9190600bc62f83bd06c632d21dec4890ae62812019c033026e03f414284db00de0cec245835b0e0e1cec1bb83e5077a3254017851f06f634821dec13709b60d6c386875720f633cc666839f1a050ed607e8293067604dc1b6828500820e3c06b8b7d05aa0e745b6438f826e136c12f833b17622ea40d2c1a520f50db612f8b9506b3035c5b342d5966245ca149c25f067604dc1d3839917622e545cf91730e5a1c4c35f870720d22e141b6825f026e0f845d18ba71712097c09b818905261ea45aa425f826e097c26a838f05aa00f48c2835b06b21c343ab907b076a336c1cc8cf2876b0e3c16a813704be13541ac848b091a12241de83c107322f4c1fc8cdf164e2c9423d83b4878300f426a835b0e1a1d5c83d87110d7e433c60a43bd826e097c1c782d5007a13541ad87110d7e1d9c386875720f60ef41cc8c14877b00f426a835b0e221afc3b38359180d0ede24784890fce0f0458d42d5876e327c1c7825f026e2ff41cc8caf05aa41ea1dbc3bd04bd0e468678bfc860f123c183438f826e0e441db838f233e32ba1c7c3b704be0e3c1e2c3bd0732327a1dec48f060e2ff21c7c48f0732337c1c7872d0d7e1524607415b891e12340ad43b7876e0ef4247848b09123fe459143bd876e0e4409b825f195e0a1401e918519e60ef45bb82930646122418f8a80877b0ddc1cf8ccc876f04dc2d6848f09122c821dac29308262db41bb8cc2872304dc1f383dd07d60ed41c88ca4876b0f9c654439184be04dc1c8839f19350e465e48bfd0c2200ec1c88b67219e1c64029439189161224149816b08e20b5616a90ce80a7123c246805306d612941ab425f867632e419d8d0b06760e4466a825f19f20e7e20987e684bf0cec09b84db07c20d646318ce70e7e0e64386825f1a310aee15d8c6287230cec1ba8d2106ee009c5be438987360e3464f4381996a0de45b3436d84c62e221b3c083071a417421e4359871a41b4881433b86b204dc19d839b193e0e341b3872c86770d6419d8137007a136c1cd835b0e0e1c4438986bf071a1444603435987520cec5ca8c3517110cee1d283a9026e0cec5ca8caf07d60f746548bc906b232921b3c6bf0a222ff21acc39b193e020c1c6872d0d2610f45b3829302d6175c5fe433b87ce0e945d4839b19c20e3439686bf0a22305216ac6bf0eb10a161f383ed17c104de61081371a520b545c08cbd073633ac1d48bb5071a1c4c383837b1a4a0ddc66c83a51a3a32040bf80ed19fa0a1468742d5826e34a465e82d518420cec67583a5075234745da838d0e261c1c640817f01da33f46118d0e867704dc1cd8d2885ab336409b8d29197a123c24683a907362ed4675838d0e4e0dd438a8d2509c209a40ad8c38826f308409b8cbd05aa0ddc66c42d585aa2ed4247833b19d60c1e183838e867704dc65e837b1a4a13e4687839906da34742098c3507b633f201ac0351c3504de65e8b81004e34946368573002a0b545da803b09b240ec35c86d9077a096406a80db00f204dc19d8cd918ae0a7c68742d5997a0b541ce8cea85ab123c24585270716479c3964137891e12341ba8d25026e30e402c84f306d6479c38d42a18102020c1504045808a0d644fd88c5023a27fa0bcc17923150116022836706b20ce440b81f9145a0b5446d404586420d641b3831f067216cc0fc804512822a5c37e87010f2e1d94436852b08762b121b3ca9d06ce2a8c1c08359145e25bc18f8a1887030d641c088ec86cf23b41ac836707030b6c550436786b22a7c33588ed03920ce4190856720b50d8e013802f0a3d0d661ac836304820c5c50c43638b922a4c57f86630a2627b40fc8ab506fe1e6c3b291a515f907e606681f905be313c24d8279004e42221accb0104822a821abc4d90c5506f63a981bc800300044ee4343800210e202dc00100b50cf600087d6858f0004163402f800200ba19bc0010ff903de00080f6809f00040274231800208c217fc00105fd024e0008092830700040c141bf800206fa19ac001135d03d600080f482f300040bc433380022dba198c00116750be600083c885d3000441e42d780021fe2034c00100d10b4600085908117000404542c380022142031c00100c50a7e000867e853b000427e429180021ee2147c0010f6903ae00080ea84f7000432541ab800206aa130c45921460d645958469164d093e23481c7206e426c8aa40ed87d203b2124c8e50a26238a047c08f10cd02c60e480b0845717bc88942099b0e04e472641f78af6144c232406580ca09ea09dd0370ec21e5c2af87650eba11a4244866305b21bac2e3811f125a0dfc8e5904900aa04ec277850d0be20a720f7c5130361049e16a861281db0f9c0334055865e21a2022c04510be23f416b85c8808b21fc498400d8ca61fac4934001808a0824000850903d6061c00680450a12266a000c00d008a14240008bf3186a0ab41578bbb04920152006c0ed066e0ccc0939229044a0114000804d03de15cc0068b87053e2e72006c0450ae60cdc199922904120004268834d007a2e3c60285490d3a193435a8009001a148c33941ef975e30743e18ce4824f07bc169812683df)))) (q (q (q (ReplayFast.packedGroup 6 0x14340401f803e20d41848828803f0534164400b83120d12003c00b0206070c00382d305be270c6d08467092e065486d400b800e0b740858697028a22e2003c2d3000e007c005846705a6368408f8a330cd2070c08184970ec21a8c09f806f005e16941f78a3506f606c2005c1030386042c51882e30366002c53f401f91c2234c23388e30eb61d843cb810b05c6235c34b88e5093601c415185a5005d002e24d81eb02e5001e45c89c31ffe26d2002c031000a0b2c0054005803e300c00f800500a6007c0188c9b008633240148cd50016001c663859500a20fcc89a8cc30c122e2a003c01f1936002c0bf87070e76001c01b8bcf055631ca018c01f0062326c00f803101563342018c031006601b4053803300ea00c4037800b091e00ec05c80c51a2a324467b889d07b62f941ff8d57043e27e2062c0ab006502e6019803106f6306a053c03300620dec1cf8d06806701d4018806f00161234654803b190632bc0198ca507e6104c0d0836507a6087c613919d18e20ae44ed4033996a00c45fe84d300ea320c0538cb500622ff491286b50e7600dc01940a7827203941ef91f680eb00c40058075195232d45fe803b056232bc5e4839f194a029c8cb874280eb00c4036800b00760ac40558d1517ca02e403a8cf68173306c003873f0e1a05fa055c37b006101d61f99230806301d400f800b00622dcc5b58b5d00762ddc2a486bd0e1e098c0bf83d907d22dc45ac8595217901d61ac800480db0dec68340639116274a029c3a71999007e031801f004e014a00fc01f06ee018c028806d00ea056c38b872922e6009c5b64075804e2d7a036c00b006b138c8a0401f8016018c0148cb9003e1cb439386bf0e2a056c61381ff16ce00d45fe4063800a035c1c0837506ee2dea029c053005232e2029c37700522df200fc00507520e7400f8cb880a30e74002403b874e0012019c00b17920aac638403181ae0012014c3a90009001e1f18f2a800b122c2448005091e2c7a002c48f091200142398b1b000a11e423983a5073200cc014800b000e2f4c5f4838d0a4e1c4c22f877517ca47fc5e04007806200141d28399000e00a48e983e319b60c1c605403180a2123c2448991076e00141d28399006600a4018848f0912040c491400580a2123c244899114ba248c01d8053000a0c845914005891e12240288991006600a4003803d0016169431b848b033218c424686ad076e41f430287070e222b9c39d86931642001491d8593077205bc5eb403b891e12240288991124629740198029000e00f400585a50c6e0664318839b009a15541508b2301461ab434683b70e260e3401d4053806600a45f4816f1a310146028848b0912123c58f815d0066002c2d2863b03260e640c6892303a22bd459082db051901462458489091e2c7c0ae87e70066002c2d28637032611f4591847b075a06342a0892303a21e9c57a8127158100ee245848919c22f4c81c8cda80632f4c5f48307177100261ec860908bd001e0048cb5005200c40288bfd073632e486786b5000e00ea028c031184e00a40318009196a327c1c68727075a1c540ad87f3193500c60148063001232d4036873f0016138c6578031193e0d9c1348b66806313ec00584e30a3a002c1cd8cb91aae326c10a8b6717fa00c41c88ca90d6a0144003845f0c12014a036c6bb0e560e441c48cb88077002c613815b0596326a004c0630052002401d8cb900da1cac1c4406d995e1cfc654805180160ffc1f98bc9014e329201dc00907b2018c65780290016122c244803b0eae11bc0b782b3179100ee01486bb072100260558c9f00da32e465480630052317c2b9800916ce0de464d8d57073e309c02884ef064e0af4621825908950026014807519362ff4276848f091a00ec5d086b50d7a001c348836b0012028a055c06300da443a053c3df1e5501d600591ed00ea186430f829c80eb002c2de91ec80db00a41cd8c9f071a1cb435f91aa80c7018c1e2802880c70e9465c40378b1e039c053402980522e14019c2b3001500a6005848f091600a41ec8b95008200cc5d8839b173e2e9c1f98ba31e561cf439f87290e1a0e2c250835a80672e54020802907b2002c3c887070e763cac5d183f3174d00a60058029175200cc5d6845f0c12189c5d88b95091612241f4804109ae1d52019c03317360dd45ca403380662d541bd8b9480672e9c0148ba9172a0fa40dc87070e763cac1708ba280532e54014800b07c62e8c5d38033175a18a422f403386ea48c45cd4029972a01041cc8b9f074a0b545d8401fa2e6327a005c2930016007c1b680290066097c19d8bb116aa009c5d6813708da0dd48c74033891e122405e8a5c8053097c5d480d716ed007e005829304be0cec09b806f00662e5465c8caf1792034c3088049003e00dc6528029195100de2368136805336141fa80b9064629b200fc293001600cc12f8b951792034c06c80eb067632e409b8caf0c2201bc24683d907ba00a419b8ca9194a05dc05c80ab0646018c00f8a748067097c09b803300da00dc1f383e1050a2ea46798049030a361201bc037026e0e3c16a8075073a338203ac4db034901b601b8137233e0e3c16a839d19bd00ce19d8be91a160cec12f8bb1026e34641f3804901a60364037848b091a00cc67c8d8507ea05dc05c81ab14ca0f2c5314033826e) (ReplayFast.packedGroup 6 0x8646ab8435101e03ec23b81af029613ac86f4085819a23a40429041013609fa068c1e703f210d428f80d10bb9037e08285168187045415680df027a011c0088223043213ec21a8071041e06cc020807101be030c0b680eb062a2a0a075c0710d2e453c3b08749027a0b6c0988a490f5a293206fc04701be03ac0858641009241c407c410b81be497207cc2a7059903ae0088047027a037c10c822309f601c410740df85c604f205bc1e31ba600e4714400988660022035ca8314aa01ac390408f80d606ca038c06b064601cc09e825900e2023c01785b9000e0112047c10b027a051405b806b063601c488980d90caa36dc4e7914308fe0c3c04740b781be01c60358323016e042c24d81eb027a0514037831b0b661954038811f02821a8437291d101f22a0a038c8e50492238446b85c711e101ae120813d022601ac01785a501d6042c0a28f03016e126c0fd81eb019a17ac0388a8714aa29fc2958a2f0ec201cc3738179078e29ca035c11301d6042c09e81451e0602dc24d81fb03d603342f58041086605e4039806b0e3a2a1c2c68a548227042c24d82a3027a03ac0a28f03016e07ac06c8259022601bc7818813018641fa089c02700de047c7e18ec509b2079435c86d9050e1c7407cc37d14fd03ae05b810b027a051447285c70492090432a88d711e2238206fc223027902e607582170bca037205bc13d0216051451a8241021604f40a288d31452072492290470e021d942958a30814f199c3318a5280e3474437287950e3a01c452940978c720602048c31700eb0b4c171813d138622e44e389c5039607da021c04d0e9601bc00a82a324720b8c015854105a601d4048804280eb239403a8a548087025c02188e114a207c4518404380862f14295409794fa238c3ed8a328123204c124804300ea144c4374075950628d40dd8a2280d729f45298a2f1509010e51488d71a8e294a020c0910082363c0218fa104d23eec1ba806a808701040898d8e8013010c1d28fa105fa00247dc40438082363c0538043042a355c8404043814e01046c7821b00ea029c10d8efb1d823e842a486b90eee0bf41ec80431f7a13640ea84f3012e3ec486080b70c12117c7df40979eae3b047d085490d6a1b0477d85630d9a029c10d80971705029e02080151b1d00261f483e700120acc7df40979df601046c782590ac601d69278faa80d7355c7d540419f4242547dd806f06ee01047d5806b0d0501066c78fa106f61fd201ac01d06d2002401a8ec91d82354c75d918123ea10344468ebe806b0da401a80750012025c0208c351f51010600e8369008213ec107825901be1fbc88686b90db207ac2848287050619ac0538c351f3e03e47c785830f4207ca03ac009003a037c2848e9f1eba35ec3b384dd0d6a1aec8fb873b06963d3c4958377017247d47aa4035806a002403a8d7c82ef15cc76a4041808200fc94541738396199424e87610e921eac35185c5225e0de46d9416f8fb242aa0b6c5b7144505a63338661168d0576084818c82b7073c37b414d8ad6127209fc949097225f2082c4e1044503ee0938104818b0cb4194832b155500267288009018a0e9472f40c5801203141d38dc4818b03ec0ad8e3f01f639741bd80c51a8103ee0138d41007a00241bb8e531cb213e41cc925b1caa04fc83e87110d261602062c1e906ea394a004c009018a3974728837b06ea350472c8e5302da03ec1d640c5818a05346a040c59c4e396c0ae8e51186a03141ec81bf08bd05769278e531c7e00246e28e5b02da397c71384d9042a41ac0b48e350d6a395402c84f30d8207d45ab8e5104b238dc61a80c50dbe0e841ec845e81f7389c61a8d5701f500261d48e5b1cbe38fc7138e510086002472e815d212e1d4a004ce5100860e7472a8527186a0314004835682bb15cc0ae414d829a389a0b6c3a51c4e396c7288c3507b20f6c4248e5709ca189c90b415d847a0e7472a415b9ca239741ba8e531aae086a07dcdff00c20e648f68e5b06de03ec1ed8e56829b394461a8e5906ee394c27c925b027f0f649188bfa827b27142e688b9027e103c0e983490c820c6c40189c7138626cc4e481cb06320c1403989b70276052c43c83bf0bea26d409e875d033600c209fc40f11720b4c4e389c3039646646d985c71b6903de8fd80f6826f297c46c82db149104b67c685e11f11049e25382db054904165588ae28207062c0c4886081b3013488940b78a4e0d4481d83570aee1ad2057cd57030d026e27a80270136147c0178218813706743248643004e077428f85cf020a2a94066827303f6026c05781a3110a077455280cd0a3e07ec04d80af2032040a057c0d9016e02bc075802c81372a9428f81fb019a009c27a802f056a026c06c80b7015e04b204dcaa50a3e07ec13980cd020a190c2e7802709ea00bc0ce81a320e2012c093809b072a0e6c1cc85890206392444784b6824f077401684c5053619bc0814105804e492c552410389fe095a076c0bb0461039e52880f1143d03967748c351fc9034e1a6834f1f9503160768c348173010c08240ab9ec630d475240a78ece1aec3be86b50e761374072858518120eec55682ce80eb03e415a40558436088c02f87cc800b001402a406d800a05b2029c0050bc501460028772807700143574037800a130a019c005239500c600291888053)) (q (ReplayFast.packedGroup 6 0x18c126826f04aa0c441898343090d018e0ef84bd05820b9c2d1824d04aa0c4418982d1090d011600a800d009a009c27381df00ee01e406a80db04b208d411982eb005a02e407a828f05ce018c2d1864f04aa0b440224063801a0354324827f00bf0a8c15a4057809a077c1d68057013224d42fe844704960c7427382ea80af0eb404c8935005a0a3c22840559bce010e70185731c0900667b58ea10c8a379a006c2af003200342dc843500aa010c19185b901ae0c8418d80270082050c039881b08ce2cf202ac01501b60c8c03c80d50b7200041548ab28087006400a80d70642036c03c80d505520c8c2dc800115660c3c43340198c4e01342728015004e275403b807901aa036c10d8019063e0c5c18582a900c6015402b85b5020a083c3998503074a0e6c338827b0a66010c0b28161236a0b5a02bc04d09ca005403b807901ae009c2de83a507361aa421a82610285015600a80d705520134272802713aa01e402a83ab0736131a02ac0150032009c10d820113aa267a00cc027002a086c02684e513aa01dc03c80d701aa00641d2913722760e8c1cd80af109e083c03a8c67086605d2006c055002a01dc03c80d7004e0abc15987dd015e086c05b8057012642046aa802103ca0f3435e816b0d22028c3c2807d00fe058c2d9805f001a06bc3f0855d075e466c0a6405f93aa313c1d5867d00bd058e120925d0b7a190430b820e8127009c15780af1439015e21a8055802a01dc03c8027055e0acc4ea872500ae0fec1fb8027055e061c00a89d5055216d42dd83d900aa12d428281fd058e024c59a8121004230d41ea4055804e061c00a89d500ee13240b1820f05d60904338805482c7148c013818707b20054627898f166a275c07285730c9a008202bc2af056616ec013801513aa0f6403c80d7075a02bc02b8bbf0866058c1c9839504dd058e06b8027126a095c090888f1ee21ef4370805b186a46ca02bc0d7075a0f6400a80d501b6009c202828f0bca1e7c04c82570242223c02b84b680ab005401389d500ee01e419281630606180c198823f0486179c02a4093896a005406b80db004e0c2c1578257030e08040494175911e050a0b7c6690abe15fc0c8878681e3250c07888f482d30b4c2d2813d00e20b8c08981b30362001c03585b914d5056e2ae86630afd01162fd804480cf048418b8121125e2bfc0e4815b132e019c599830b15d203bc596415b863e04820abc1cb0f0d010e6ab816f041d00ae01582af008600ba0a2c2af005d01d605d807700f2055c06a815b05221a52015c02b00e9050e8128ee515f6384a03ac14300ea01341698541247201a409e88b9137215f44d941438602005409e889a80d328140348a0d028a05a440a881102860c144f34169828a01a45068a0513e648bc517414582420c7c4a9406986422712033c32102410186528908b1501017e089816d01fe0a0444a8a551492156c526405b8ae603fa01fca55028205b200ecef301ae387c7f9801d205e009c81a801501aa036c03c8ba10d7a1a441ba900d007e47b425a84bb072e01a201fc1451c3d00767f9805b00ce00fc02f8f0d00c2403400e84df1b1240cc0b48fc5221a1ad435e86c10e261c3c3dd82b7057209d41ad806707b20f8c81189250b4208bc1088437203648d47a3416980c240343e883752069016e7f98c3507b2016a0a2c785203505062af87b0824305d452991c3024205142198040824305d45298141150a29f45418665028a29c42e288e302420b6451989c5060a069c5218a2106560c6403983bf08d2052c3ae87b30dda00cc133914a828305d40a0414591c605140b4831914a505a653e8a8301fe076a0a2ca83028a2a1403980ff02d2294c84587010eca0efc53e4169a38605145428a7d00e62a0c1df875d0dda1d843cb86e70d46197c0b48a3323a20dfc5ed81eb0a1201bc11089c482d305a40f3414594fa2a0c07f91a50ed21c0c83c81418636294a07fca7d150603fc03983190282294a07fc0711442238c0e3814506722a0c18d8289150a1b5481b84690d0e1d843ae875f0dce1bb484c83051486452c87187d50a42096c07f91d1187505165298145150505a614582950a42290a0a2c33924820b6c0894141a45a490209fc331082e10b2087cdc31be20fb46f3405b80b61eda082c5eb045500960eb82508027004c01240f381e6041205bc10f016d04563358168822701c434b4087810e04f2067c071019d042e6cb8de4820b107c17d83728203271c07cc317020203e406141018642271a07cc31f138d030e4fa8a0710ae4344505895513ea283c50388cd10ae01ac0618545206e28bc3ae875f0dda426418589e921d2148487287d5020243b2061ca0b12aa27d45078a07119a215c0e280c3123242d2061ca0b141e27d44aa8a0710ae4344035857309620c2c4f4408581224972024c55f04d5011e4d682db116500461568010802f3d847ba83e11ef1004602380850446005c0098011021a01240238011086a1a0c62340858092011c00b80130022043418b82a7056602147a7892b1a723d745cc83e123e601042098f54810b147c3cc843122b101261568011002e004c084810d0186011c02480fd054e0c841858317010a03ac4a4827d029608144be84eb027d03ae10c822309f64924068c9cf0cf90216190830b062e096402280d1010a) (ReplayFast.packedGroup 6 0x275400080d701aa287c52e8a81193a0d7c3a6835d14de1cc419987510632004c039912914ed007600b80ff00de036c00a800b010a196400c85130c820c6c038802713aa0004006807901ae035400e8833143e29745408c9d06be0d841ae8a6f036a0ccc18c8429084e004c0398d8520a2223c53b82f113a23fa474483870221007600a802700162754042863f004a005c07f806f01b6196400c85130c820c6c038800100f2035c06a801d11ce234446c88d50bea32741af835d11ba06d41998429002605641d988df035201ca00ec015004e002c4ea80850c7e009403780170cb2006407f8071003a0082012c001002a035c06a80db0d0a057c34a40218396144c3a08411031d007600b80ff00de021432c80190a26453c3b0871f0706072c637835d0fb6000406b8541075a115c18c8073003a28ec513835f06aa28f200ec14b0a5a36b415086da80330c6c0388a871446239453f914f03961d843ae875f029e0c64182871f0dda426402d8073148a452c1c184690faa093c11390e307da1b6a00bc1210002002c00b831b10d6021432c8019020e2a1c511884111ca29fc52f8157229e143c3ae8319060a1b4c376872f00e62914645910b029600cc02c82288033021431f831b0002003406b8027200a042c21a83d90242144c78a8f5b0102006409686db1ed10066013801513aa000403b8079074a0e6c7c28075109e223a00bc121004e035c000800b002e003400a807700f2036c4ea8655167a460c280866902da157c00c88e514be453c0e580c701c21d7453986d3045a346a00cd0050af6268459486f70b65005e1098f5a8017000400680d7004e0b4c015809104ae04841e1800b058a0f3c0018513038637bc1e68eaa8017035c0158001002a003412b809105a6007c09080d5054609e403b807900de044c0d9866906fa458c08c80fd0662046c342816500f6021c42e847f0891000e1e781f714a242c43a283ce80030134006801500ee01e406b80d501b6009c02b8399003a00040018f6101060062001c0010016009c02680ff07aa48cc21a802701b6035406b801500f201dc00680570732002c038801d009a13340ef83fd08660ba4094807d00cd000600e800b004e005403c800d009a13340ef803d000201c4001801706b61c4434980a300fa09143428331025210ca00bd2330007002c00080ff003a00f401380db01aa035c00a807900ee003402b8399009a1334001801700fa028c34886bd0a922fe200bc1df005a02e414785fa800701c401e81df06b61c4434980a3000601f40b5802d03820a3c19a856f090e0c6c2b3400180022cbc06d80d5002a01e400b87fb053d005e0138001186a2652000c01d004e036c06a80d7002a01e403b800d00ae01341ec8021002e00047c683e11ef5005e0ef801501aa036c147813f012a1792000c01507b210b41cc800d00f2035406d802713c2005c00081830106106c322899480430f6400e803d004e036c06a80d7002a01e403b800d00ae013426681df1a7e00040c1810902d601f405086910d7a40ec50e80f30a61007601380db01aa035c00a807900ee003402b801d004a00846f340258016013406b8027004a385c02d8e14804b48cc00e402187b2003400a807901ae035406d810f1be200040bd83e11bda04fc6f5401d8016013406b80270242011461a80548017009c06d80d501ae005403c8077001a015c1cc804d099a007403e8095004a010c005802110e2079461a86b90032380c6fe82531c090086006801500f2035c06a80db004e0f64000805f10c1002e06d80d7002a013400e802701aa01e403b800d00ae0254012807d0086133400583d9000202dc92b80628017013401380d7003a01f4005884300321a7436d8eac8017009c06d80d501ae005403c804d001a133400e807d00ee015c012839900ce002c010864501c9019e05b80a30d261a44388877b0d7a06b481d8ed31d9a446c76a4043801a009c26680d702d612040c48043079a018c03382ef003205dc7694063801a009c3b6813f0041010e00680d7004e010c081805f827e3552021c067008a30d40218018808b37646ed85731b9d00960ef801d047637fc00a800d009a009c2738b4901b6035406b807900ee015c1cc8237008a0a7c19e841f004a0be41a380ae804b005403b8371001a009c31f808506420c7c85580af08e60b4c15685fb01ca275c54a8573128100760228c4d01b6035400a807900ee00340ef802d01ea02e402f801d004e036c06a80d7002a01e403b800d00ae0d1c0c3401d808a007413d830b21a9007600a80770586021401380db01aa035c03c800d00ae0e640ef802d051e15bc05c80630a4612d411c807f07b2101c01380db01aa035c00a807900ee003402b83990406077c016828f01ea02e4022804d099a089410680b7056a083c06282d3086610340498025003a01b42b983530c9a3b5a036cff1186a3bc2012c0b7099a00940368c351fae380c04f8fee80db3b747698e2f1bb201b475a4025804a3b742b991ff06a61dd475881531d9d009626681bd186a1ad435c877723fe06dc78280251f9d024e14c8151132a02ac421876703aa161427491da80ff036c06a801500f201dc006802701ae015c18f8321090d018e006802701b6035406b801500f201dc02b804d09ce01140ef802d017203d414783990ade))) (q (q (ReplayFast.packedGroup 6 0x260008b0f002a269c007821903d62d0458781470df21bb449d84bf0012367c005400f92760b7c5a0859f1599002e0f38b4b15d90016002800b1385001600589c9000a002c09e801500e640dc3b4870321160c1400f40058016005403981210cd226dc19281d30009002e00a800b03a60b8c92e8241060a19640078019024201cc0e3801d000a284c0918a44800b40dc3af878d21321d74376876508d2071c000832b0962475412785f50296438c290809d010242bc01c80e301ba028c060868d00521b2c3438d2718760afc002401d838e04845128123150d0066007800b05c6497432c83050482005409080731482287c540855f0bea0cac53f881304ee01443bf85c50b8e1bb45378a310fee1482007c00b05c649743208659060a090400a800101fe01cc00786fb1482287c4708a8114fe17d42af81c314ba031c01b8a3100621a9c23080190a0226846d7888f02e2241c09c861480332974098816714dd003e00a807301fe002c17183050482071c3d287610e92003c00c88e7150e298409287ad146e04c453a4019802a01cc0e380ff0f4a1d7c84c875d0dda1d843a48469003223544128a13148a28ec09d87ad144e04c451e400f802a01cc0e380ff0016074c3d2875f21321d7439786ed0ec21e5c1718001060a090407b8433001e11a400e88d5104a284c5228a3b065e157c09d87410a260bcc8858a270a8a014c1ae836106aa17040ec8116803b11a40e38019a1c614843ea80fd05161e3a007c43507b210cc2068a25148e239c5438a61024a003c8858a3714f60d746d7400b803201c408980ff011e002c2a0801c80170064047800b002a01cc013807101fe11d4010809d0226000401d83ad005615cc0128169005d00ae3478410804b006407f807108ea1574047800b002a01cc013802b0002008404e9071206e1da438187610f2e1d742758573004a41442df8032807703fc0388475002a01cc81b875d0e5e0e143a68a1502da28ba015c019011e044c0388001002a01cc07f800b08ea157401380d300560d7c01d8a15149a347c514813b00d500ee03880ff050228bc0678131143500ae81b875f21321d7439784691b4622d41d88a2f032e04e46294027a06e1d74397807102260d7445a8a2f019e0b4c28040218032023c005801500e640dc3b487030ec21e5c3a484eb00e2044c07f824f08ea00842b98027005601aa016cdb1074e22b2015c37f01121eb45148dab1499009e51c80e91425009604784eb0226002c219806b06fe02245838a288043006403880ff011e044c00ec02100d5006609080250032295c47381db150d006600a8073004a00642d990370ed21c0c8458a150abe0072012c015003200940398a1f00c22974380873705ee0c946d58a6e804b048400a80190b6601cc50f806114a223845188a5d01ce1c0439b833f06f2442a00cc1f90032216c39c40198032007e00a81210b662944524855d003b15ec52a4019802a01cc09081f921161bf438087970eca40dc518843b14fd005618c8015063e0004157802f081d005605d80012316032c06481a3039e0c7c00a8323003200740ae845702120c3406680c1063203b423d801f004a009c21a834a804f007c090808f001615b42ba81cb092a1d743b481ed1dfa17d401985bf02aa00c401d80cf1451009600f80010412023c00581cb22a642d42fa8a3e803f044c42c401d9aa2200200cc31f039e00041d484c12316068c1d280c90196057200ac0bb0002462c06580c903460c7c18c81cf003e02fc21a8040802719ac0538a54801b144c080400b80e20782000c00d062e003400a802700162754000807700f2035c190831f061616cc12b821b074a0e6c2a9854f03d6004c20a801d00322c3c588871d1571007606b801500f20004013800b13aa003412b839b0aa6153c20a807706420c7c185821b074a004c0f58541015e16cc0378115004a050400e81af008236f421a8255023e0f643ec844d05c90096569821c803b003400a831f0b660c84275849d0ec21a8c037802700f201dc00589d501ae0c2c000825704360e941cd855300260064058811d24de009400e8477230625ca012cad723062aa200ec00d01ae000412b854f0aa60e6c1d285410016009c057801513aa454c23484b102862bac12a87d880331504046801716322b8c258898c802f15043a085590aba157c06c8a90802715042d980131236247c48e81cd1229004e2a085b3002624ec49e89230aba3edc28988ef11e6359c4804013a4de005c8a98013115e191c23b4017928625140e68928802712c46308911121e18d43a0400d802e03fc038800d08ea004c2898eb68027005c038800d036603fc3348113039612743b0871f00de0e0c220835d0eba1cbc005800101ae009c208835f0a82004c0b68a2322c607bc6fc8f2107da081a009c2810e9a295452683850fb60eb41aa8a28801b005c07f8071002a009c00589d50002003403c80d701aa01bc18d80850cb2190400c801d070a0e6c26680250026239c46888d905e60992009c51306721f6c8a781cb00421d843ae8c6f0ada1e5c39781490056298450b832f00a60c64095863300e6004c21f8a5a80570d3c397856d0a260d843a683af103a2894141819f0a86014c2b286d4804b00741c2801701fe01bc06d80150016021432c80190a26190418d8071004e) (ReplayFast.packedGroup 5 0x4c03981130502295451c814b001a004412e802920ca04d45268ecb18dd00460008d731e4e0ddc45a400d802a01cc004812102da0a0451c814b14aa16cc006805b02262cf432a82d30866079c145829705da10d41ec8433025e1e943b0871f0eba0cbc000825d044e00a4099813518de0e0c1ae86db165236bc0458d2a801f002400a85b3000a0674889800d0242004c03986090002000c08981b300b6453c3b0875d0ed21e5c3768703001e0a044138a5510563c1c0b985e90152169426a8a4d0c6617042e18a29005e0c3c0f3804114720a2c21a814b05ea0f642948746801f004c1a08a14801b0484009800d0006044c0d9914f001e26fc511400f8abe0a04600400d967a05b42af8741007d002e88b8a5480130c6c002c015000a0c5c2d9800b00120034185800f0022000400b814501de088c28480e924de11dc0fc8973023a229200bc5b301f2047407788a08017003c00480050016005c467400b801e0034004800500020514111850901d20064554894503f236a40054019800a00040a282230a12003c00a83170b66002408e80f103f220bc005401180320044579811d1225006645f8017823a03e2008c011130228bc23480fb21a207e45474011823a22a45178469024e43440fc828111d5003e00283170ce200542d9830b00120034334800f12fe2b944f2890915c640dc3b087630e921e5c3c180bd15b2144c1bf80170f5a056c555825715ba0b7c0fc85010bb204c40f380a51b5e0bfa007c005062e0044490801500122c648d287610f2e1d244fb85b30616003433480bd15f2144c1bf80170f5a2afc12b800f1611004600a8005062e16cc1858009001a19a4077894d131a22ac8d280bd0ec2260c3a487970a260dfc00b87ad12ea095c4c3800f85be07e4280922906aa0eb2006c009000a005418b800f061616cc0068047002203bc487811d15e100464a1811d168d003e0048005062e00542d98b17131602cc02e8ae106160012006d2811166250c517891c8013001418b800f1192003c4f880150012003c5048b9312a2203406181470dfa1bfc3cb87830a3e00347838933012e051c37e87971266170c2d2865d000218442a0854304e203f4088804f1f49003e002800f0022006401180bd000203aa00cc005001e004400c830b0002086411184fb1aa202d406f82572452083c4e7867d00fa0eb46ab8457134205f401640198002086411184fb003602f406f80d0802300040a2400f800a00040fc81af028a002e000821903f6088c27d81f90bd6037c0568db70136496c8a1800b021a00d2005c00100ca02d4008804a801300145a1893b161e01a400482db1681)) (q (ReplayFast.packedGroup 3 0x16cc001800711ae29543d287610f2e1d7437680130a260dfc514800f03f228540b78001048e00344e789990bb9003e16f851302e624cc52686331b56079c51c828b0f91000e0908b3d000601c40d940078242002c1128009000a0004295875d0da6001c7b98433005e49bc32a81f91b56346c0b6800d03d60122003c01500e6048400485b3000a00040078041000600bc00380710b72159a007c12100160894004865503f205b4140826d026d002e002819d2226005400485b3024201cc0078b3d02da1e942af87690e0600442bd800a8023005400485b3001e2cf409087a50eba1cbc002819d222605b41978655061e) (ReplayFast.packedGroup 0 0x80050642082a000c00506420014187800900160894090801500e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27875 : (runProg 6 (evenMask 217) (s27875,get4 s27875 0) p27875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h36 h44 h72 h76 h82 h88 h90 h94 h98 h100 h102 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u72 Z2060 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2072 72) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4190 u20 20) u22 22),(R Z7788 u44 44),(R u1 Z3 1)⟩,⟨Z952,(R Z5297 u20 20),Z952,Z952⟩,⟨Z2181,(R Z6198 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R (R Z6996 u44 44) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4644 u103 103) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R (R Z5414 u22 22) u112 112),Z1191,Z1191⟩,⟨(R u102 Z2392 102),(R Z6454 u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3327,(R Z7163 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z470,(R (R Z4987 u76 76) u112 112),Z470,Z470⟩,⟨Z1493,(R Z5736 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z6674 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R (R Z7357 u44 44) u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u94 Z709 94),(R Z5136 u124 124),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6027,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2912,(R (R Z6801 u44 44) u88 88),Z2912,Z2912⟩,⟨Z3828,(R (R Z7559 u44 44) u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4256 u22 22),Z7839,(R u65 Z27 65)⟩,⟨(R Z1021 u88 88),(R (R Z5324 u22 22) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2236,(R Z6231 u82 82),Z2236,Z2236⟩,⟨(R u94 Z3218 94),(R Z7037 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4904 u20 20) u76 76),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5492 u124 124),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2510 49),(R Z6540 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z519 15),(R Z5011 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R (R Z5833 u103 103) u112 112) u124 124),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),Z6703,(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,⟨Z3656,Z7431,Z3656,Z3656⟩⟩,⟨⟨(R u15 Z741 15),(R Z5184 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1959 102),Z6078,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),(R Z6847 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,(R (R Z7647 u44 44) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4307 u22 22) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z5359 u22 22) u112 112),Z1065,Z1065⟩,⟨Z2326,(R Z6310 u98 98),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z300,(R (R Z4926 u20 20) u76 76),Z300,Z300⟩,⟨Z1364,(R (R Z5628 u103 103) u112 112),Z1364,Z1364⟩,⟨(R u113 Z2536 113),Z6570,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R (R Z7233 u44 44) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5054 u76 76) u120 120) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1629 u30 30),(R (R (R Z5869 u112 112) u120 120) u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2753,Z6736,Z2753,Z2753⟩,⟨Z3704,(R Z7479 u44 44),Z3704,Z3704⟩⟩,⟨⟨Z758,(R (R Z5203 u20 20) u22 22),Z758,Z758⟩,⟨Z2110,(R Z6115 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3019 63),(R Z6884 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4052 u76 76),Z7684,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4468,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,(R (R Z5396 u22 22) u103 103),Z1136,Z1136⟩,⟨Z2355,(R Z6366 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z7117,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1425,(R Z5660 u120 120),Z1425,Z1425⟩,⟨(R u113 Z2568 113),Z6615,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3560,(R (R Z7278 u44 44) u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z657 79),(R Z5081 u22 22),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1771 36),(R Z5974 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z2821 63),(R Z6763 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3760,(R (R Z7523 u88 88) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5245 u20 20) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z6155,Z2144,Z2144⟩,⟨Z3086,(R Z6941 u44 44),Z3086,Z3086⟩,⟨(R Z4120 u76 76),(R (R Z7759 u44 44) u98 98),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4212 u20 20),Z7794,(R u1 Z8 1)⟩,⟨Z965,(R (R Z5309 u20 20) u112 112),Z965,Z965⟩,⟨(R Z2187 u98 98),(R Z6210 u82 82),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3177,(R Z7004 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z213 1),Z4672,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u22 22),Z5436,(R (R (R Z1208 u8 8) u20 20) u22 22),(R (R (R Z1208 u8 8) u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6474 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩,⟨⟨(R u90 Z491 90),(R Z4991 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u94 Z1530 94),Z5742,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2647,(R Z6682 u44 44),Z2647,Z2647⟩,⟨Z3633,(R Z7388 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u94 Z716 94),(R Z5144 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1891,(R Z6035 u82 82),Z1891,Z1891⟩,⟨(R u49 Z2926 49),Z6814,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3832,(R Z7564 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4270 u22 22),(R Z7845 u44 44),(R u65 Z31 65)⟩,⟨Z1038,(R Z5341 u22 22),Z1038,Z1038⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u94 Z3222 94),(R (R Z7043 u82 82) u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R Z4909 u76 76),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5508 u124 124),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2524 49),(R (R Z6551 u44 44) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7211 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5035 u76 76) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5845 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z6711,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R Z7449 u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5188 u112 112) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6087,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2971,Z6860,Z2971,Z2971⟩,⟨Z3879,(R Z7651 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5365 u22 22) u103 103),Z1072,Z1072⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7091 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1388,Z5637,Z1388,Z1388⟩,⟨(R u113 Z2540 113),(R Z6583 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z7237 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z620 15),(R Z5058 u20 20),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1657 u88 88),Z5879,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6745,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3719,(R (R Z7491 u88 88) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5207 u20 20) u22 22),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2116,(R Z6131 u98 98),Z2116,Z2116⟩,⟨(R u63 Z3031 63),Z6895,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R (R Z4060 u22 22) u76 76),(R Z7735 u98 98),(R (R Z4060 u22 22) u76 76),(R (R Z4060 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4508 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5400 u22 22) u120 120),Z1148,Z1148⟩,⟨Z2364,(R Z6390 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7133 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4953 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R Z5690 u120 120),Z1464,Z1464⟩,⟨Z2594,Z6626,Z2594,Z2594⟩,⟨Z3578,(R (R Z7285 u44 44) u82 82),Z3578,Z3578⟩⟩,⟨⟨Z669,(R (R Z5085 u22 22) u120 120),Z669,Z669⟩,⟨Z1785,Z5994,Z1785,Z1785⟩,⟨(R u127 Z2850 127),Z6777,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R (R Z7528 u88 88) u98 98),Z3764,Z3764⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5256 u20 20) u124 124),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2154,Z6163,Z2154,Z2154⟩,⟨(R Z3096 u44 44),(R Z6950 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4130,(R Z7763 u98 98),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4241 u20 20) u120 120),(R Z7808 u44 44),(R u65 Z19 65)⟩,⟨Z1004,(R Z5314 u22 22),Z1004,Z1004⟩,⟨(R Z2214 u44 44),(R (R Z6216 u44 44) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,Z7026,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z227 65),(R Z4696 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),(R Z5456 u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6483,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z503,(R (R Z5000 u76 76) u124 124),Z503,Z503⟩,⟨(R u94 Z1534 94),(R (R Z5748 u112 112) u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u36 Z2661 36),(R Z6688 u44 44),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3641,(R (R Z7401 u88 88) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5168 u103 103) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z6054,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),Z6825,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3852,(R Z7573 u44 44),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4296 u22 22),Z7850,(R u1 Z36 1)⟩,⟨Z1051,(R (R Z5348 u22 22) u112 112),Z1051,Z1051⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6278,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3235 63),(R Z7051 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4917 u76 76) u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1330 90),(R Z5596 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2528 113),(R Z6556 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R (R Z7217 u82 82) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5040 u76 76) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5849 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6721 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3682,(R Z7456 u44 44),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z749 79),(R Z5192 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),Z6095,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u26 26),(R Z6874 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3883,(R Z7662 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4364 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1111 94),(R (R Z5369 u22 22) u112 112),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2344,Z6338,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R Z7108 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4937 u22 22) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z5649 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2544 49),Z6591,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R (R (R Z7252 u44 44) u82 82) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5069 u20 20) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5943,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2796 102),(R Z6751 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3735,(R Z7503 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5214 u20 20) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2131,Z6138,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z6905 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4080 u76 76),(R Z7740 u98 98),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4536,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1155,(R (R Z5405 u22 22) u120 120),Z1155,Z1155⟩,⟨(R Z2372 u38 38),(R Z6411 u98 98),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z7140 u44 44),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4963 u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),(R (R Z5705 u120 120) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2609 49),Z6658,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3593,(R Z7291 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R Z694 u30 30),(R Z5098 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6007,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2870,Z6785,Z2870,Z2870⟩,⟨Z3774,(R Z7535 u88 88),Z3774,Z3774⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5264 u20 20) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2163,(R Z6174 u82 82),Z2163,Z2163⟩,⟨(R u63 Z3126 63),(R Z6958 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z4148,(R Z7767 u98 98),Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4248 u20 20) u124 124),Z7815,(R u65 Z23 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5320 u22 22),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2223,(R Z6222 u82 82),Z2223,Z2223⟩,⟨(R u94 Z3210 94),(R Z7030 u44 44),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4716 u112 112) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),(R Z5462 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2477 u44 44),(R Z6534 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3415,(R Z7194 u82 82),Z3415,Z3415⟩⟩,⟨⟨Z512,(R Z5007 u76 76),Z512,Z512⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5752 u124 124),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R (R Z2695 u120 120) u124 124),Z6695,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3649,(R Z7418 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z734 15),(R Z5176 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6066,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z6843 u44 44) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3861,Z7621,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4302 u22 22) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z5352 u22 22),Z1058,Z1058⟩,⟨Z2300,Z6291,Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7074,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u72 Z287 72),(R (R (R Z4921 u20 20) u22 22) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1343,(R Z5604 u112 112),Z1343,Z1343⟩,⟨(R u113 Z2532 113),(R Z6563 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z7226 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z579,(R Z5050 u76 76),Z579,Z579⟩,⟨Z1606,(R (R Z5864 u112 112) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6728,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7462,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5197 u20 20) u22 22),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2105,(R Z6103 u82 82),Z2105,Z2105⟩,⟨(R u90 Z3010 90),Z6880,(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3922,(R Z7678 u44 44),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R (R Z5390 u22 22) u103 103),Z1129,Z1129⟩,⟨Z2349,(R Z6350 u88 88),Z2349,Z2349⟩,⟨Z3264,(R Z7113 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R (R Z4944 u22 22) u76 76) u103 103),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1404,(R Z5655 u103 103),Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z6599,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R (R Z7260 u44 44) u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z646 79),(R Z5073 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5959,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R (R Z6759 u44 44) u82 82),Z2806,Z2806⟩,⟨Z3749,(R Z7508 u88 88),Z3749,Z3749⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5236 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R Z6914 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4111 u76 76) u120 120),(R (R Z7754 u44 44) u98 98),(R (R Z4111 u76 76) u120 120),(R (R Z4111 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4544 u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1176 u88 88),(R (R Z5410 u22 22) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2382 102),Z6434,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3323,Z7151,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z452 65),(R Z4980 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1479 94),(R Z5731 u103 103),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2623 113),Z6667,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,(R (R Z7315 u44 44) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u94 Z703 94),(R Z5123 u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u36 Z1828 36),Z6018,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2880 u40 40),Z6791,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3816,(R Z7545 u88 88),Z3816,Z3816⟩⟩,⟨⟨Z948,(R (R Z5285 u20 20) u103 103),Z948,Z948⟩,⟨Z2169,(R Z6187 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4172,Z7773,Z4172,Z4172⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4191 u20 20) u22 22),(R Z7789 u44 44),(R u1 Z4 1)⟩,⟨Z960,(R (R Z5300 u20 20) u120 120),Z960,Z960⟩,⟨(R Z2183 u98 98),(R Z6199 u82 82),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u127 Z3165 127),(R Z6998 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4648 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R (R Z5415 u22 22) u120 120) u124 124),(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R (R Z1203 u8 8) u20 20) u22 22)⟩,⟨Z2393,(R Z6455 u98 98),Z2393,Z2393⟩,⟨Z3328,(R Z7164 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z472,(R (R Z4988 u76 76) u120 120),Z472,Z472⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z6675 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R Z7358 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z710,(R Z5140 u103 103),Z710,Z710⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6030,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u49 Z2917 49),(R Z6802 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3829,(R (R Z7560 u44 44) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4264 u22 22),Z7842,(R u65 Z28 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5325 u22 22) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2237,Z6234,Z2237,Z2237⟩,⟨(R u94 Z3219 94),(R (R Z7039 u82 82) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4905 u22 22) u76 76),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u90 Z1317 90),Z5493,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2511 49),(R Z6546 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R Z7206 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5834 u103 103) u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2700,Z6706,Z2700,Z2700⟩,⟨Z3660,(R Z7444 u98 98),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z742 79),(R Z5185 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),Z6079,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,(R Z6851 u44 44),Z2961,Z2961⟩,⟨Z3873,(R Z7648 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4308 u22 22) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1069,(R (R Z5360 u22 22) u120 120),Z1069,Z1069⟩,⟨Z2328,(R Z6311 u98 98),Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R Z7086 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4929 u20 20) u76 76) u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R (R Z5630 u103 103) u124 124),Z1366,Z1366⟩,⟨(R u113 Z2537 113),Z6571,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7234 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5055 u76 76) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u30 30),(R (R Z5870 u112 112) u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2755,(R Z6738 u98 98),Z2755,Z2755⟩,⟨Z3706,(R Z7480 u44 44),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5204 u20 20) u22 22) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R Z6887 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R (R Z4054 u20 20) u76 76),Z7685,(R (R Z4054 u20 20) u76 76),(R (R Z4054 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R Z5397 u22 22),Z1141,Z1141⟩,⟨Z2358,(R Z6378 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7128 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4949 u22 22) u76 76) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1431 90),(R Z5661 u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2569 113),Z6618,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3561,(R Z7282 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z658 79),(R Z5082 u22 22),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1773 36),Z5982,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2824 63),(R Z6769 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3761,(R (R Z7525 u88 88) u98 98),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5246 u20 20),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2145,Z6158,Z2145,Z2145⟩,⟨(R Z3092 u44 44),Z6944,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4125 u22 22),(R (R Z7760 u44 44) u98 98),(R Z4125 u22 22),(R Z4125 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4230 u20 20),Z7795,(R u1 Z9 1)⟩,⟨Z966,(R (R (R Z5310 u20 20) u120 120) u124 124),Z966,Z966⟩,⟨(R Z2188 u98 98),(R Z6211 u82 82),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3182,Z7006,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z221 65),(R Z4680 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z5439 u112 112),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6476 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z7169,Z3357,Z3357⟩⟩,⟨⟨Z492,(R Z4997 u76 76),Z492,Z492⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5743 u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u36 Z2655 36),(R Z6683 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3635,(R Z7389 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u94 Z717 94),(R Z5145 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1892 u38 38),Z6038,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6819 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3842,(R Z7565 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4271 u22 22),(R Z7846 u44 44),(R u65 Z32 65)⟩,⟨(R Z1045 u22 22),(R (R Z5344 u22 22) u103 103),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6262,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u94 Z3223 94),(R Z7047 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4910 u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u90 Z1324 90),Z5587,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2525 113),(R (R Z6552 u44 44) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R Z7212 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z555 79),(R Z5037 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5846,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2713 49),Z6713,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3666,(R Z7450 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z746 79),(R Z5189 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1970 102),Z6090,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2976,Z6862,Z2976,Z2976⟩,⟨Z3880,(R Z7655 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4354 u112 112),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1074,(R Z5366 u22 22),Z1074,Z1074⟩,⟨Z2340,Z6326,Z2340,Z2340⟩,⟨(R u127 Z3255 127),(R Z7092 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R (R Z4934 u20 20) u76 76) u120 120),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1389,(R Z5643 u112 112),Z1389,Z1389⟩,⟨Z2541,Z6586,Z2541,Z2541⟩,⟨Z3517,(R (R Z7248 u82 82) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z621 15),(R Z5060 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5887 u82 82),Z1659,Z1659⟩,⟨(R (R Z2778 u22 22) u38 38),Z6746,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3721,(R (R Z7496 u44 44) u88 88),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z765 15),(R Z5209 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,(R Z6132 u98 98),Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z6896 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4062 u76 76),(R (R Z7736 u44 44) u98 98),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,(R (R Z5401 u22 22) u124 124),Z1151,Z1151⟩,⟨Z2367,(R Z6398 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z7134 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4954 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R Z5700 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2595 49),Z6627,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R (R Z7286 u44 44) u82 82),Z3579,Z3579⟩⟩,⟨⟨Z671,(R (R Z5086 u22 22) u124 124),Z671,Z671⟩,⟨Z1791,Z5995,Z1791,Z1791⟩,⟨(R (R Z2855 u103 103) u120 120),Z6778,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3765,(R (R Z7529 u88 88) u98 98),Z3765,Z3765⟩⟩,⟨⟨Z917,(R (R Z5260 u20 20) u103 103),Z917,Z917⟩,⟨Z2155,Z6166,Z2155,Z2155⟩,⟨(R Z3097 u44 44),(R Z6953 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4132,(R Z7764 u98 98),Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4242 u20 20) u120 120),(R Z7809 u44 44),(R u65 Z20 65)⟩,⟨Z1005,(R Z5315 u22 22),Z1005,Z1005⟩,⟨Z2217,(R Z6218 u82 82),Z2217,Z2217⟩,⟨(R Z3199 u30 30),(R Z7027 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4704 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),Z5457,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6486,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R (R Z7183 u44 44) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z504 90),(R Z5001 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 Z1535 94),(R Z5749 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u36 Z2664 36),Z6690,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3642,(R (R Z7406 u44 44) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z730 15),Z5173,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R Z6062 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2943 113),Z6826,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3854,(R (R Z7592 u44 44) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4297 u22 22) u112 112),Z7851,(R u1 Z37 1)⟩,⟨Z1052,(R (R Z5349 u22 22) u120 120),Z1052,Z1052⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z6282,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3237 63),(R Z7052 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4918 u76 76) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5600 u103 103),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2529 113),(R Z6558 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R (R Z7222 u44 44) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z568,(R (R Z5044 u76 76) u120 120),Z568,Z568⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5851 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6722,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3683,Z7457,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5193 u20 20) u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u90 Z2998 90),(R Z6875 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3885,Z7664,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4366,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R (R Z5370 u22 22) u120 120),Z1112,Z1112⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨(R u127 Z3260 127),Z7109,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z4939 u22 22) u76 76),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1394,(R (R Z5650 u120 120) u124 124),Z1394,Z1394⟩,⟨(R u49 Z2545 49),Z6594,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z7254 u82 82) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5070 u20 20) u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2798 102),(R Z6752 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3739,(R Z7504 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R Z5218 u20 20) u112 112),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z2133,Z6139,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R Z6907 u82 82) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4104 u76 76),(R (R Z7743 u44 44) u98 98),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4537 u112 112),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1168,(R (R Z5406 u22 22) u124 124),Z1168,Z1168⟩,⟨(R u102 Z2379 102),Z6415,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4964 u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),(R Z5707 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2610 49),Z6659,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7292 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R Z695 u30 30),(R Z5100 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1817 u103 103),(R Z6011 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2872,(R Z6788 u44 44),Z2872,Z2872⟩,⟨Z3794,(R Z7536 u88 88),Z3794,Z3794⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z5265 u20 20) u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2165,(R (R Z6178 u82 82) u88 88),Z2165,Z2165⟩,⟨(R u63 Z3127 63),(R Z6966 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4160 u103 103),(R Z7768 u98 98),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4252 u20 20),Z7817,(R u65 Z24 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5321 u22 22),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2224,(R Z6223 u82 82),Z2224,Z2224⟩,⟨(R u94 Z3212 94),Z7034,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z244,(R Z4720 u112 112),Z244,Z244⟩,⟨(R u90 Z1267 90),(R (R Z5486 u103 103) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2478 u40 40),(R Z6535 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3417,(R (R Z7197 u44 44) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5008 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5819 u103 103) u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6698,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3651,(R Z7424 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z735 15),Z5177,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6067,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6844 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3863,(R Z7626 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4303 u22 22) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1059,(R (R Z5355 u22 22) u103 103),Z1059,Z1059⟩,⟨Z2312,(R Z6294 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3242 63),(R Z7077 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z4922 u20 20) u76 76),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1355,(R Z5605 u120 120),Z1355,Z1355⟩,⟨(R u113 Z2533 113),(R Z6566 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R (R Z7228 u82 82) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5051 u76 76) u112 112) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1623,(R Z5865 u112 112),Z1623,Z1623⟩,⟨(R u113 Z2743 113),Z6729,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7463 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5200 u20 20) u22 22) u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2107,Z6106,Z2107,Z2107⟩,⟨(R u90 Z3011 90),Z6881,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3930,(R Z7679 u44 44),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4456 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R Z5392 u22 22) u103 103),Z1130,Z1130⟩,⟨Z2351,(R Z6354 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7114,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z4945 u22 22) u76 76),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1413,Z5656,Z1413,Z1413⟩,⟨(R u49 Z2549 49),Z6607,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R Z7262 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z647 79),(R Z5075 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),(R Z5962 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6760 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3756,(R Z7509 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5241 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,(R Z6150 u44 44),Z2141,Z2141⟩,⟨(R Z3068 u124 124),(R Z6915 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R (R Z4112 u76 76) u120 120),(R Z7755 u98 98),(R (R Z4112 u76 76) u120 120),(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4548 u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z5411 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2383 102),Z6438,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3324,(R Z7158 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z455,(R (R Z4983 u76 76) u103 103),Z455,Z455⟩,⟨(R u94 Z1481 94),Z5733,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2624 113),Z6670,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,(R Z7338 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z704,(R Z5124 u120 120),Z704,Z704⟩,⟨(R u36 Z1834 36),Z6019,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2881,(R Z6794 u88 88),Z2881,Z2881⟩,⟨Z3817,(R Z7555 u88 88),Z3817,Z3817⟩⟩,⟨⟨Z949,(R (R Z5294 u20 20) u112 112),Z949,Z949⟩,⟨Z2174,(R (R Z6194 u82 82) u98 98),Z2174,Z2174⟩,⟨(R u127 Z3153 127),(R Z6992 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4176 u112 112),Z7774,(R Z4176 u112 112),(R Z4176 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4194 u20 20),(R Z7790 u44 44),(R u1 Z5 1)⟩,⟨Z961,(R (R (R Z5307 u20 20) u112 112) u120 120),Z961,Z961⟩,⟨(R Z2184 u98 98),(R Z6202 u82 82),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u127 Z3166 127),(R Z6999 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5416 u22 22) u120 120),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u102 Z2394 102),Z6458,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3333,(R Z7165 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4989 u76 76) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5739 u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2636 113),(R Z6676 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7360 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u94 Z714 94),Z5141,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6803 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3830,(R Z7561 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4267 u22 22),(R Z7843 u44 44),(R u65 Z29 65)⟩,⟨Z1023,(R Z5326 u22 22),Z1023,Z1023⟩,⟨Z2238,(R Z6254 u98 98),Z2238,Z2238⟩,⟨Z3220,(R Z7040 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z4906 u76 76),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u90 Z1318 90),(R (R Z5504 u112 112) u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2514 49),(R Z6547 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7209 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1550 94),(R Z5839 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2701 49),Z6707,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3661,(R Z7445 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z743 79),Z5186,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6082 u44 44),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2965,Z6854,Z2965,Z2965⟩,⟨Z3874,(R Z7649 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5361 u22 22) u124 124),Z1070,Z1070⟩,⟨Z2329,(R Z6312 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3251 127),(R Z7089 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4930 u20 20) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,(R Z5634 u112 112),Z1375,Z1375⟩,⟨(R u113 Z2538 113),Z6578,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R Z7235 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z5056 u76 76) u124 124),Z618,Z618⟩,⟨Z1631,(R (R Z5871 u112 112) u124 124),Z1631,Z1631⟩,⟨Z2764,Z6739,Z2764,Z2764⟩,⟨Z3708,Z7486,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5205 u20 20) u22 22) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2113,Z6122,Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4056 u20 20) u76 76),Z7687,(R (R Z4056 u20 20) u76 76),(R (R Z4056 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z5398 u22 22),Z1142,Z1142⟩,⟨Z2360,(R (R Z6382 u44 44) u88 88),Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z7131 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5662,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2572 113),Z6622,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,(R (R Z7283 u44 44) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z659 79),(R Z5083 u22 22),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1774 36),(R Z5990 u98 98),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2826 63),(R Z6774 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,(R (R (R Z7526 u44 44) u88 88) u98 98),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5247 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2146,Z6159,Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R Z6947 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4127 u22 22),(R (R Z7761 u44 44) u98 98),(R Z4127 u22 22),(R Z4127 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4237 u20 20) u112 112),Z7796,(R u1 Z12 1)⟩,⟨Z967,(R (R Z5311 u20 20) u120 120),Z967,Z967⟩,⟨Z2189,(R (R Z6214 u44 44) u82 82),Z2189,Z2189⟩,⟨Z3183,Z7007,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z225 65),(R Z4688 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,Z5447,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6478,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4998 u76 76) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5745 u124 124),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2658,(R Z6686 u44 44),Z2658,Z2658⟩,⟨Z3637,Z7397,Z3637,Z3637⟩⟩,⟨⟨Z719,(R Z5146 u124 124),Z719,Z719⟩,⟨(R Z1893 u38 38),Z6042,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2929 49),Z6820,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3847,(R Z7566 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4272 u22 22),(R Z7847 u44 44),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R Z5345 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6270,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3224,(R (R Z7048 u44 44) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u72 Z276 72),(R Z4914 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5591,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2526 113),(R Z6554 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R (R Z7213 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5038 u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5847 u112 112) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2717 49),(R Z6714 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3670,(R Z7451 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5190 u120 120) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6091,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2977,(R Z6869 u44 44),Z2977,Z2977⟩,⟨Z3881,Z7656,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4356 u112 112),Z88,Z88⟩,⟨Z1075,(R Z5367 u22 22),Z1075,Z1075⟩,⟨Z2342,(R Z6330 u44 44),Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z7093 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1390,(R (R Z5647 u112 112) u120 120),Z1390,Z1390⟩,⟨(R u49 Z2542 49),Z6587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R Z7249 u82 82) u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z622 15),(R Z5062 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5907,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2787 102),Z6747,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3722,(R Z7498 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z768 15),(R Z5210 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2122,Z6134,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4072 u76 76),(R Z7737 u98 98),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨Z139,(R Z4524 u103 103),Z139,Z139⟩,⟨Z1153,(R Z5402 u22 22),Z1153,Z1153⟩,⟨(R Z2369 u38 38),(R Z6399 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3274 63),(R Z7136 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4959 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1468 u30 30),(R (R Z5702 u112 112) u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2597 49),(R Z6654 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R Z7287 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z676,(R Z5087 u22 22),Z676,Z676⟩,⟨(R (R Z1812 u100 100) u103 103),Z5999,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2863,(R Z6783 u98 98),Z2863,Z2863⟩,⟨Z3771,(R (R Z7530 u88 88) u98 98),Z3771,Z3771⟩⟩,⟨⟨Z935,(R Z5261 u20 20),Z935,Z935⟩,⟨Z2156,Z6168,Z2156,Z2156⟩,⟨Z3124,(R (R Z6954 u44 44) u88 88),Z3124,Z3124⟩,⟨Z4140,(R Z7765 u98 98),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4243 u20 20) u120 120),(R Z7811 u44 44),(R u65 Z21 65)⟩,⟨Z1006,(R Z5316 u22 22),Z1006,Z1006⟩,⟨Z2218,(R Z6219 u82 82),Z2218,Z2218⟩,⟨(R Z3200 u30 30),(R Z7028 u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R Z5460 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6487,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3412,(R Z7186 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5004 u76 76) u103 103),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 Z1536 94),(R (R Z5750 u120 120) u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2669 u20 20),Z6691,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3644,(R Z7408 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z731 15),(R Z5174 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z6063 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2946 113),(R Z6839 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3858,(R Z7596 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4298 u22 22) u112 112),Z7852,(R u1 Z38 1)⟩,⟨Z1053,(R (R Z5350 u22 22) u124 124),Z1053,Z1053⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z6286,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3238 63),Z7056,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4919 u76 76) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5601,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2530 113),(R Z6559 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7224 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z573,(R (R Z5047 u76 76) u112 112),Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5852 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6726 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,Z7458,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5195 u20 20) u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,Z6099,Z2084,Z2084⟩,⟨(R u90 Z3001 90),(R Z6876 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨(R Z3898 u76 76),(R Z7673 u44 44),(R Z3898 u76 76),(R Z3898 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4368,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1122 94),(R (R Z5371 u22 22) u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2347,Z6346,Z2347,Z2347⟩,⟨(R u127 Z3261 127),Z7110,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4940 u22 22) u76 76),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1400,(R Z5651 u120 120),Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3545,(R (R Z7255 u82 82) u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5071 u20 20) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5955,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2799 102),(R (R Z6754 u82 82) u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3745,(R Z7506 u88 88),Z3745,Z3745⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5219 u20 20) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2134,Z6146,Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R Z6908 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4108 u76 76) u112 112),(R Z7744 u98 98),(R (R Z4108 u76 76) u112 112),(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4539 u112 112),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1171,(R Z5407 u22 22),Z1171,Z1171⟩,⟨Z2380,Z6426,Z2380,Z2380⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z449 65),(R Z4965 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1473,(R (R Z5728 u103 103) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2621 113),Z6662,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩,⟨⟨(R Z697 u30 30),Z5116,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u36 Z1821 36),Z6014,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2874,Z6789,Z2874,Z2874⟩,⟨Z3810,(R Z7540 u88 88),Z3810,Z3810⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5266 u20 20) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2166,(R Z6182 u82 82),Z2166,Z2166⟩,⟨(R u63 Z3128 63),(R Z6972 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4164,(R Z7771 u44 44),Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4253 u22 22),(R Z7833 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5322 u22 22),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2229,(R Z6226 u82 82),Z2229,Z2229⟩,⟨(R u94 Z3213 94),Z7035,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z247,(R (R Z4724 u120 120) u124 124),Z247,Z247⟩,⟨(R u90 Z1271 90),(R Z5490 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6538 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3418,(R (R Z7202 u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5009 u76 76) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1541 94),(R (R Z5824 u103 103) u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6699,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3652,Z7426,Z3652,Z3652⟩⟩,⟨⟨(R u15 Z737 15),(R Z5179 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6070,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6845 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3864,(R Z7643 u98 98),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4304 u22 22) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5357 u22 22),Z1063,Z1063⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z7081,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R (R Z4924 u20 20) u76 76),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1356,(R Z5606 u124 124),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R Z6567 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7229 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1624,(R Z5867 u120 120),Z1624,Z1624⟩,⟨(R u113 Z2744 113),Z6730,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,Z7465,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5201 u20 20) u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨(R Z3012 u124 124),Z6882,(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨(R Z3958 u112 112),(R Z7680 u44 44),(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4460 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R (R Z5393 u22 22) u103 103) u112 112),Z1132,Z1132⟩,⟨Z2352,(R (R Z6362 u88 88) u98 98),Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7115,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z4946 u22 22) u76 76),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1421 90),Z5657,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2550 49),(R Z6610 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,(R Z7263 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z648 79),(R Z5076 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R Z5963 u82 82),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6761 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,(R Z7511 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5243 u20 20) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,(R Z6152 u44 44),Z2142,Z2142⟩,⟨Z3073,(R Z6922 u98 98),Z3073,Z3073⟩,⟨(R (R Z4115 u76 76) u124 124),(R Z7756 u98 98),(R (R Z4115 u76 76) u124 124),(R (R Z4115 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨Z194,Z4552,Z194,Z194⟩,⟨(R Z1179 u88 88),(R (R (R Z5412 u22 22) u112 112) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2384,Z6442,Z2384,Z2384⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4984 u76 76),Z459,Z459⟩,⟨(R u94 Z1482 94),(R Z5734 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2632 113),Z6671,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R Z7353 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u94 Z705 94),(R Z5125 u124 124),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z6023,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R Z2883 u40 40),(R (R Z6796 u88 88) u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3823,(R Z7556 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z950,(R (R Z5295 u20 20) u120 120),Z950,Z950⟩,⟨Z2175,(R (R Z6195 u82 82) u98 98),Z2175,Z2175⟩,⟨(R u127 Z3162 127),(R Z6993 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4184 u124 124),(R Z7782 u44 44),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4210 u20 20),Z7792,(R u1 Z6 1)⟩,⟨Z964,(R (R (R Z5308 u20 20) u112 112) u124 124),Z964,Z964⟩,⟨(R Z2186 u98 98),(R Z6203 u82 82),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3175,(R Z7000 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z207 1),(R Z4660 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R Z5417 u22 22) u124 124),(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R (R Z1205 u8 8) u20 20) u22 22)⟩,⟨(R Z2397 u112 112),Z6470,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3341,(R Z7166 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z484 u26 26),(R Z4990 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1528 94),(R Z5740 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2645,(R Z6679 u44 44),Z2645,Z2645⟩,⟨Z3632,(R Z7361 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z715,Z5142,Z715,Z715⟩,⟨Z1885,(R Z6034 u82 82),Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R Z6804 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3831,(R Z7563 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4269 u22 22),(R Z7844 u44 44),(R u65 Z30 65)⟩,⟨Z1037,(R Z5340 u22 22),Z1037,Z1037⟩,⟨Z2240,(R Z6255 u98 98),Z2240,Z2240⟩,⟨(R u94 Z3221 94),(R Z7041 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4908 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5505 u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2515 49),(R Z6548 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5034 u76 76) u103 103) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5843 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2706 49),Z6710,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R (R Z7448 u44 44) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5187 u112 112) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6083 u44 44),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2966,Z6855,Z2966,Z2966⟩,⟨Z3875,(R Z7650 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1071,(R Z5362 u22 22),Z1071,Z1071⟩,⟨Z2338,Z6314,Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4931 u20 20) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R Z5636 u124 124),Z1376,Z1376⟩,⟨(R u113 Z2539 113),Z6579,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3505,(R Z7236 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5057 u20 20) u22 22),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1645 94),(R (R Z5872 u120 120) u124 124),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2775 u22 22),Z6740,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3716,Z7488,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5206 u20 20) u22 22) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2115,(R Z6130 u98 98),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z6891 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z4058 u22 22) u76 76),(R Z7733 u98 98),(R (R Z4058 u22 22) u76 76),(R (R Z4058 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4500 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R (R Z5399 u22 22) u112 112),Z1145,Z1145⟩,⟨Z2361,(R Z6386 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R (R Z7132 u44 44) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4951 u22 22) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z5683 u103 103) u112 112),Z1447,Z1447⟩,⟨(R (R Z2593 u82 82) u98 98),Z6623,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3575,(R (R Z7284 u44 44) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5084 u22 22) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R Z5991 u98 98),Z1783,Z1783⟩,⟨(R u127 Z2847 127),Z6775,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R (R Z7527 u88 88) u98 98),Z3763,Z3763⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5255 u20 20) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2153,Z6162,Z2153,Z2153⟩,⟨(R Z3095 u44 44),(R (R Z6949 u88 88) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4128 u22 22),(R (R Z7762 u44 44) u98 98),(R Z4128 u22 22),(R Z4128 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4238 u20 20) u112 112),(R Z7803 u44 44),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5312 u20 20) u124 124),Z969,Z969⟩,⟨(R Z2212 u44 44),(R (R Z6215 u44 44) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,(R Z7022 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z226 65),Z4692,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1256 u26 26),(R Z5452 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6482,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4999 u76 76) u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5747 u112 112) u120 120),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u36 Z2659 36),(R Z6687 u44 44),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3639,(R Z7399 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z727 15),Z5147,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z6050,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6824 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3848,(R Z7568 u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z35,(R Z4292 u22 22),(R Z7848 u44 44),Z35⟩,⟨(R Z1048 u22 22),(R Z5346 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z6274 u44 44),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3233 63),(R Z7050 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z4916 u76 76),(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5594 u112 112),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6555 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R (R Z7214 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5039 u76 76) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5848 u112 112) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6717 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,Z7453,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z748 79),(R Z5191 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z6094,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u26 26),Z6870,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3882,Z7657,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4362 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1110 94),(R Z5368 u22 22),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2343,Z6334,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R Z7094 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4936 u20 20) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R (R Z5648 u112 112) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2543 49),Z6590,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R (R Z7251 u82 82) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z630 15),(R Z5066 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5915 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2789 102),(R Z6748 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3733,(R (R Z7502 u88 88) u98 98),Z3733,Z3733⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5211 u20 20),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z2130,Z6135,Z2130,Z2130⟩,⟨Z3042,(R (R Z6903 u82 82) u88 88),Z3042,Z3042⟩,⟨(R Z4076 u76 76),(R Z7739 u98 98),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z1154,(R (R Z5404 u22 22) u112 112),Z1154,Z1154⟩,⟨(R Z2370 u38 38),(R Z6410 u98 98),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3294 127),Z7139,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4962 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1469 u30 30),(R (R Z5703 u112 112) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6656 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R Z7290 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z689,Z5095,Z689,Z689⟩,⟨(R (R Z1813 u100 100) u103 103),Z6006,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2866,Z6784,Z2866,Z2866⟩,⟨Z3773,(R (R Z7534 u44 44) u88 88),Z3773,Z3773⟩⟩,⟨⟨Z937,(R Z5262 u20 20),Z937,Z937⟩,⟨(R Z2162 u44 44),(R Z6170 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3125 63),(R Z6956 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4144,(R Z7766 u98 98),Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4246 u20 20) u124 124),Z7812,(R u65 Z22 65)⟩,⟨Z1016,(R (R Z5319 u22 22) u103 103),Z1016,Z1016⟩,⟨Z2219,(R Z6220 u82 82),Z2219,Z2219⟩,⟨(R Z3201 u30 30),(R Z7029 u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4712 u112 112) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),(R Z5461 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6490,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3413,(R (R Z7188 u82 82) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z507 u76 76),(R Z5005 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5751 u120 120),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),Z6694,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,⟨Z3645,Z7415,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z732 15),(R Z5175 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u103 103),(R Z6064 u98 98),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2947 113),(R Z6840 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3860,Z7620,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4301 u22 22) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1057,(R Z5351 u22 22),Z1057,Z1057⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨(R u63 Z3239 63),Z7070,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4920 u76 76),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1341,Z5603,Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z6562 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7225 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z576,(R (R Z5049 u76 76) u124 124),Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5863 u112 112) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6727,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7459,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5196 u20 20) u22 22),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2104,(R Z6102 u82 82),Z2104,Z2104⟩,⟨Z3008,(R Z6877 u44 44),Z3008,Z3008⟩,⟨Z3902,Z7677,Z3902,Z3902⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4428,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5372 u22 22),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2348,Z6347,Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7112,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z4941 u22 22) u76 76),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1401,(R Z5652 u124 124),Z1401,Z1401⟩,⟨(R u49 Z2547 49),Z6598,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R (R Z7256 u82 82) u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z645 79),(R Z5072 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2801 u120 120),(R Z6755 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3746,(R (R Z7507 u44 44) u88 88),Z3746,Z3746⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5220 u20 20) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,Z6147,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4109 u76 76) u120 120),(R Z7745 u98 98),(R (R Z4109 u76 76) u120 120),(R (R Z4109 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4540 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1174,(R (R Z5408 u22 22) u112 112),Z1174,Z1174⟩,⟨Z2381,(R Z6430 u44 44),Z2381,Z2381⟩,⟨Z3320,(R Z7147 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),(R Z4979 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1478 94),(R (R Z5730 u103 103) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2622 113),Z6663,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R Z7311 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z702,Z5120,Z702,Z702⟩,⟨(R u36 Z1822 36),Z6015,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2877,Z6790,Z2877,Z2877⟩,⟨Z3813,(R (R Z7541 u44 44) u88 88),Z3813,Z3813⟩⟩,⟨⟨(R Z941 u20 20),(R Z5267 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2168,(R Z6186 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3136 63),(R Z6977 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4168,Z7772,Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4254 u22 22),(R Z7836 u44 44),(R u65 Z26 65)⟩,⟨(R Z1020 u82 82),(R (R Z5323 u22 22) u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2230,(R Z6230 u82 82),Z2230,Z2230⟩,⟨(R u94 Z3216 94),Z7036,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4732 u124 124),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1287,(R Z5491 u120 120),Z1287,Z1287⟩,⟨(R u49 Z2509 49),(R Z6539 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7203 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5010 u76 76) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5828 u103 103) u112 112),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),Z6702,(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨Z3654,(R Z7429 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z738 15),(R Z5183 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1958 102),Z6071,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),(R Z6846 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R Z7646 u98 98),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4306 u22 22) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5358 u22 22),Z1064,Z1064⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z7083 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4925 u20 20) u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1357,Z5607,Z1357,Z1357⟩,⟨(R u113 Z2535 113),(R Z6568 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7232 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5053 u76 76) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1627 u30 30),(R Z5868 u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2745 113),(R Z6731 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7467,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5202 u20 20) u22 22),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2109,(R Z6114 u88 88),Z2109,Z2109⟩,⟨Z3018,Z6883,Z3018,Z3018⟩,⟨(R Z3966 u124 124),(R Z7681 u44 44),(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4464 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R (R (R Z5395 u22 22) u103 103) u124 124),Z1135,Z1135⟩,⟨Z2354,(R (R Z6363 u88 88) u98 98),Z2354,Z2354⟩,⟨(R u63 Z3267 63),Z7116,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,(R (R Z4947 u22 22) u76 76),Z406,Z406⟩,⟨(R u90 Z1422 90),(R Z5659 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2551 49),(R Z6611 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R (R Z7267 u44 44) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z656 79),(R Z5077 u22 22),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1770 36),Z5967,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2815 63),(R Z6762 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,(R (R Z7522 u88 88) u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5244 u20 20) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,Z6154,Z2143,Z2143⟩,⟨Z3075,(R Z6927 u44 44),Z3075,Z3075⟩,⟨(R (R Z4116 u76 76) u124 124),(R Z7758 u98 98),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4636 u103 103) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z5413 u22 22) u112 112) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2391 102),Z6446,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3326,Z7162,Z3326,Z3326⟩⟩,⟨⟨Z460,(R Z4986 u76 76),Z460,Z460⟩,⟨Z1491,(R Z5735 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7354 u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u94 Z707 94),Z5127,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u36 Z1841 36) u40 40),Z6026,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2884 u40 40),(R Z6797 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3826,(R (R Z7558 u44 44) u88 88),Z3826,Z3826⟩⟩,⟨⟨Z951,(R (R Z5296 u20 20) u124 124),Z951,Z951⟩,⟨Z2178,(R (R Z6196 u82 82) u98 98),Z2178,Z2178⟩,⟨(R u127 Z3163 127),(R Z6995 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4188,(R Z7787 u44 44),Z4188,Z4188⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27875 ok27875)
