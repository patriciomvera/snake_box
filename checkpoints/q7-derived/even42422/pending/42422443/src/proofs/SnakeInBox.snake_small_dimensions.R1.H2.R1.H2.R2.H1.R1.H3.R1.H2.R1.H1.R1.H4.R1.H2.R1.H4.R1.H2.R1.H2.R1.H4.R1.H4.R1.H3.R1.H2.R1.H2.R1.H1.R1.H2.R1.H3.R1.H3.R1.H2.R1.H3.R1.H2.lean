import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s11659 : Store4 := (node (node (node (node (node (lf 155659) (lf 16644776148) (lf 3490145) (lf 103358119706632)) (node (lf 10551816850932691550222) (lf 1639371844329750628) (lf 100065222246440) (lf 891816085010481172)) (node (lf 64325524299797) (lf 2040053) (lf 783712100156768284) (lf 1098981670956597308)) (node (lf 5839118407) (lf 17249050817) (lf 864793387331960884) (lf 5839118407))) (node (node (lf 13892722831) (lf 8389369885) (lf 3252619) (lf 14495907848)) (node (lf 270361) (lf 13577380161132323242064) (lf 105562780467252) (lf 14496399380)) (node (lf 1531963) (lf 9298289549712696230074) (lf 7084387479601361141788) (lf 990907372917112900)) (node (lf 1802442) (lf 3326229) (lf 9298113878533520130106) (lf 1802442))) (node (node (lf 10182981059645553156114) (lf 876645) (lf 9664102435) (lf 118761215098888)) (node (lf 162730942472200) (lf 68727597867123) (lf 1135039057157390448) (lf 909830483788398640)) (node (lf 68723839311925) (lf 1153060609606975676) (lf 1116988373152940072) (lf 990910679370924114)) (node (lf 133605361361107) (lf 3375413) (lf 122606955347988) (lf 133605361361107))) (node (node (lf 18143888187405) (lf 16040911015) (lf 136349106503704) (lf 103361341259788)) (node (lf 1071961176664227982) (lf 7986667575) (lf 954858784151683096) (lf 118761215098928)) (node (lf 1564859) (lf 2056383) (lf 1135023662652096552) (lf 1564859)) (node (lf 12544308438262509879316) (lf 3227973) (lf 122609640030276) (lf 12544308438262509879316)))) (node (node (node (lf 4764803079) (lf 138003542139091) (lf 3309923) (lf 7247921160)) (node (lf 1826977) (lf 7449927727) (lf 116557896908840) (lf 14496071700)) (node (lf 11437260579116744491030) (lf 2056315) (lf 954848888546983964) (lf 118759873151036)) (node (lf 15436726471) (lf 1157563659344281792) (lf 927847081589604404) (lf 15436726471))) (node (node (lf 13959831694) (lf 14832853149) (lf 3187075) (lf 97863783038984)) (node (lf 12953329809) (lf 140753663541456) (lf 138548129792052) (lf 91266713419814)) (node (lf 138001260109995) (lf 114852675792889672658288700) (lf 7822284264148849655836) (lf 134154915053636)) (node (lf 131405532717255) (lf 3522845) (lf 9298113881832055013440) (lf 131405532717255))) (node (node (lf 14362787991) (lf 1990887) (lf 95661001654307) (lf 14496399368)) (node (lf 10994736881380117200906) (lf 68727597867061) (lf 864776894657298456) (lf 114354578554928)) (node (lf 139101174472891) (lf 1056891) (lf 131948911951912) (lf 1098999269853921372)) (node (lf 133055538446547) (lf 3522871) (lf 122608834625556) (lf 133055538446547))) (node (node (lf 85837127663781805736280084) (lf 1966310) (lf 85771571068956) (lf 108858899480588)) (node (lf 62126769446953) (lf 16577880247) (lf 131948911951896) (lf 134148204101680)) (node (lf 11806492703664705601568) (lf 1958111) (lf 837765192095268910) (lf 11806492703664705601568)) (node (lf 120960776315090) (lf 3162443) (lf 122610043633734) (lf 120960776315090)))) (node (node (node (lf 5033271307) (lf 9224371956382669815962) (lf 3309933) (lf 93463052107784)) (node (lf 1564823) (lf 16175194319) (lf 95667175718958) (lf 936857579513495572)) (node (lf 16577388723) (lf 16980599019) (lf 7084333436405832597532) (lf 936857579513495620)) (node (lf 4765294601) (lf 3178765) (lf 1080969471201902644) (lf 4765294601))) (node (node (lf 5570207763) (lf 1135028616763703452) (lf 3416479) (lf 108856349327368)) (node (lf 1368103) (lf 16846332147) (lf 954868683783176256) (lf 909820588183814186)) (node (lf 1548349) (lf 139105067245789) (lf 9298023790048298139676) (lf 972891882009526342)) (node (lf 925777) (lf 3424553) (lf 9298239993616737894484) (lf 925777))) (node (node (lf 1261025489527668744) (lf 7315693637) (lf 85771570872344) (lf 3221389324)) (node (lf 1548459) (lf 139104933028083) (lf 3489988632) (lf 134148203774000)) (node (lf 16980123837) (lf 974959) (lf 954865381221548072) (lf 16980123837)) (node (lf 51132995624981) (lf 3506491) (lf 14967046192) (lf 51132995624981))) (node (node (lf 103364831715482) (lf 7315742795) (lf 927827294809604124) (lf 108856349163540)) (node (lf 92487031319405306755432466) (lf 2039929) (lf 954868679756480536) (lf 97863783186482)) (node (lf 17248559293) (lf 8658067569) (lf 1135002771930906670) (lf 17248559293)) (node (lf 119311441748167) (lf 3391829) (lf 14496399423) (lf 119311441748167)))) (node (node (node (lf 147336437276682) (lf 6241869853) (lf 3482023) (lf 4563795976)) (node (lf 2214830105) (lf 16040714415) (lf 1080959577745129518) (lf 118761349333012)) (node (lf 1573046) (lf 16846315707) (lf 864776894657495068) (lf 118761215098948)) (node (lf 12175328519691862294538) (lf 3326221) (lf 1135039055815114804) (lf 12175328519691862294538))) (node (node (lf 46731190542357) (lf 193522637176912) (lf 3359103) (lf 134148203773960)) (node (lf 15436464295) (lf 16577880243) (lf 1135020365459718222) (lf 7674737340853250474026)) (node (lf 33539064504349) (lf 141304224719037) (lf 9298140883638609985564) (lf 1098997069622706246)) (node (lf 131955422773392) (lf 3457327) (lf 122610311200776) (lf 131955422773392))) (node (node (lf 6107144219) (lf 2023655) (lf 102264245534744) (lf 108856349163532)) (node (lf 61026184060971) (lf 8121147495) (lf 131948911853592) (lf 1098987168514752560)) (node (lf 516155) (lf 2105583) (lf 1116998268757737512) (lf 516155)) (node (lf 64327672045637) (lf 3473729) (lf 122608163520572) (lf 64327672045637))) (node (node (lf 270363) (lf 16846250187) (lf 1116978479159509020) (lf 7248150548)) (node (lf 16241868979) (lf 206716776947830) (lf 954876376337989656) (lf 1098997068280528946)) (node (lf 614467) (lf 8657969217) (lf 7822347324439237607470) (lf 614467)) (node (lf 9076798002144061472918) (lf 3375457) (lf 111055640559624) (lf 9076798002144061472918))))) (node (node (node (node (lf 9518817198302440800262) (lf 1794139) (lf 3514795) (lf 108856348934152)) (node (lf 1319067) (lf 1639378441399517284) (lf 102264245534760) (lf 118759872757780)) (node (lf 1387141674136125460) (lf 16712114393) (lf 85765396955164) (lf 972886383780216892)) (node (lf 5302181895) (lf 17249018097) (lf 954865381221548084) (lf 5302181895))) (node (node (lf 13892968591) (lf 68725718556701) (lf 3408249) (lf 120952453464072)) (node (lf 532513) (lf 13577380161132323012656) (lf 116557896908852) (lf 134154915053588)) (node (lf 94905178124558541550665754) (lf 2072701) (lf 8855274910680699322396) (lf 1098993765584617540)) (node (lf 1802448) (lf 3424537) (lf 9298239979323086733370) (lf 1802448))) (node (node (lf 3691192343) (lf 942187) (lf 9664225332) (lf 114356457701384)) (node (lf 1400875) (lf 68727329415221) (lf 1135043455203901560) (lf 1098981670956531760)) (node (lf 68723839311901) (lf 1153060609606779068) (lf 102258474123304) (lf 1098997070428012626)) (node (lf 1089990970954121427) (lf 3424565) (lf 14965669908) (lf 1089990970954121427))) (node (node (lf 33537050976269) (lf 15503777959) (lf 138548129792024) (lf 114354578554892)) (node (lf 35737416622121) (lf 16712130775) (lf 1080959575597105176) (lf 1098993765584617520)) (node (lf 1564855) (lf 2023663) (lf 1117024657037197352) (lf 1564855)) (node (lf 121510599237843) (lf 3260741) (lf 14967046212) (lf 121510599237843)))) (node (node (node (lf 4765048839) (lf 138003407855819) (lf 3342691) (lf 134148203380744)) (node (lf 1269903) (lf 7449731119) (lf 131951059927080) (lf 120952453627924)) (node (lf 11437512784544503578662) (lf 8389615707) (lf 1080949679992406044) (lf 1098997068951617596)) (node (lf 15436792007) (lf 3162371) (lf 954868679756480564) (lf 15436792007))) (node (node (lf 114359947894926) (lf 16980353237) (lf 3219847) (lf 118759872757768)) (node (lf 319523) (lf 7852679251) (lf 864793392700719162) (lf 891803992932794406)) (node (lf 9224227824150620029082) (lf 114852675792889672121417788) (lf 7896071240443822080028) (lf 120953527566404)) (node (lf 1712209) (lf 3490079) (lf 9298239982621621616704) (lf 1712209))) (node (node (lf 13745439023113) (lf 1990891) (lf 95662008336430) (lf 134154915053576)) (node (lf 12550791339) (lf 68727329169461) (lf 954848888546885656) (lf 115454224400432)) (node (lf 12685107357) (lf 1056887) (lf 138546787024936) (lf 134154915053676)) (node (lf 1744981) (lf 3359035) (lf 134155384815636) (lf 1744981))) (node (node (lf 85837127663781805736280076) (lf 2031846) (lf 819740903752515612) (lf 14496399372)) (node (lf 1466419) (lf 16577781975) (lf 138546787024920) (lf 972880885550907442)) (node (lf 96718788228421268288176160) (lf 1958079) (lf 864786790262145070) (lf 96718788228421268288176160)) (node (lf 134154915848402) (lf 3359055) (lf 1004423676470984774) (lf 134154915848402)))) (node (node (node (lf 5033385995) (lf 1810525) (lf 3342701) (lf 909820588183601160)) (node (lf 1826967) (lf 16175194287) (lf 864786795630952494) (lf 118760543928340)) (node (lf 12282290327) (lf 16980599003) (lf 8855220867485170778140) (lf 118760543928388)) (node (lf 5436399625) (lf 3244301) (lf 1135012667535654964) (lf 5436399625))) (node (node (lf 15944596496403) (lf 1827035) (lf 3441021) (lf 114354578554888)) (node (lf 30239724216359) (lf 16443662547) (lf 1080969473349779520) (lf 936842186350690346)) (node (lf 35738222026805) (lf 139105067245757) (lf 8043735265026314502172) (lf 936857581392625734)) (node (lf 16174948559) (lf 3162411) (lf 14965440520) (lf 16174948559))) (node (node (lf 1946378259) (lf 7852564549) (lf 9664004120) (lf 14495678476)) (node (lf 1540266) (lf 138555110105330) (lf 102258474024984) (lf 936857579513495600)) (node (lf 16980091037) (lf 14093889000144529899582) (lf 1116994970222805032) (lf 16980091037)) (node (lf 64327135158341) (lf 3522875) (lf 122607492431922) (lf 64327135158341))) (node (node (lf 120957017759898) (lf 7315742763) (lf 954848892573876252) (lf 111055640854548)) (node (lf 133603213631667) (lf 1693423836756623476) (lf 981890277923356696) (lf 972886383109128242)) (node (lf 1153027620231151776) (lf 1056893) (lf 7822239238048180518958) (lf 1153027620231151776)) (node (lf 135804250415315) (lf 3424597) (lf 1342275592) (lf 135804250415315)))) (node (node (node (lf 17985404941) (lf 68725718605853) (lf 3506545) (lf 108856349163528)) (node (lf 4362346525) (lf 8855513644349823500462) (lf 1116988374764159022) (lf 990907372917112852)) (node (lf 16644571318) (lf 16846250203) (lf 954848888547082268) (lf 114356457701444)) (node (lf 128657491869899) (lf 3178773) (lf 7822284280641524072506) (lf 128657491869899))) (node (node (lf 46732801155093) (lf 193522637176864) (lf 3383707) (lf 118760543928328)) (node (lf 15436529831) (lf 16846315731) (lf 1080980468466057300) (lf 118758665191466)) (node (lf 68723570860085) (lf 141304224522429) (lf 9298239962830412316700) (lf 990900776921169990)) (node (lf 1728595) (lf 3162419) (lf 12818677768) (lf 1728595))) (node (node (lf 12550643867) (lf 1892551) (lf 105562780467224) (lf 14495907852)) (node (lf 91277957943849737030778894) (lf 8121147479) (lf 136347495235608) (lf 118760812396592)) (node (lf 516151) (lf 2105567) (lf 1135012667535654952) (lf 516151)) (node (lf 51132995510293) (lf 3506497) (lf 1004411581171810364) (lf 51132995510293))) (node (node (lf 270359) (lf 16846250155) (lf 1134992877669023772) (lf 134148203610132)) (node (lf 33538661834773) (lf 206716776947828) (lf 1080980466318344216) (lf 936852081955340348)) (node (lf 680003) (lf 1056833) (lf 7896161322331974303790) (lf 680003)) (node (lf 9076798001593970114710) (lf 3408225) (lf 7247855624) (lf 9076798001593970114710))))) (node (node (node (node (lf 1006706695) (lf 12765696388745191374922) (lf 3539297) (lf 114354578161672)) (node (lf 1319063) (lf 7584211023) (lf 105562780467240) (lf 114354578554900)) (node (lf 1387172460931489842) (lf 2105593) (lf 837755296490520604) (lf 891816087560699964)) (node (lf 126458200178887) (lf 17249018049) (lf 1080966172666970164) (lf 126458200178887))) (node (node (lf 113261375783055) (lf 14832853205) (lf 3424633) (lf 7248150536)) (node (lf 10805813393) (lf 16175194321) (lf 131951059927092) (lf 1098999263142838292)) (node (lf 94905178124558541550600218) (lf 68727329366077) (lf 9297996768450533867548) (lf 120960775323716)) (node (lf 12322920481182758518798) (lf 3391773) (lf 7822347334334842257472) (lf 12322920481182758518798))) (node (node (lf 5838921751) (lf 106994141370981130044981282) (lf 116553869975576) (lf 1098992666072973320)) (node (lf 58827831894059) (lf 68727597867109) (lf 85764591550488) (lf 108856349327408)) (node (lf 68723570810909) (lf 1139548161054572732) (lf 105557411659816) (lf 9003002015344788996178)) (node (lf 133055269994707) (lf 3359031) (lf 122608163454996) (lf 133055269994707))) (node (node (lf 51129237020685) (lf 16712081639) (lf 85771570970652) (lf 115454224400396)) (node (lf 62125695688745) (lf 16712130743) (lf 105557411659800) (lf 14496399408)) (node (lf 1564847) (lf 2023647) (lf 1135039055815114792) (lf 1564847)) (node (lf 134704738771155) (lf 3293509) (lf 122610311200836) (lf 134704738771155)))) (node (node (node (lf 2751668233) (lf 9224371956933029675162) (lf 3178861) (lf 91264028819464)) (node (lf 1826971) (lf 16175194347) (lf 136349106503720) (lf 7248314388)) (node (lf 11437512784544503578646) (lf 8389615675) (lf 1116978477548240924) (lf 990895279363031100)) (node (lf 126458200178887) (lf 3227907) (lf 963875879145439284) (lf 126458200178887))) (node (node (lf 13959954577) (lf 14832803997) (lf 3375485) (lf 103361341259784)) (node (lf 352291) (lf 7852679219) (lf 954865385248292922) (lf 118758396756006)) (node (lf 9224227824150619963546) (lf 114852565098911132447113276) (lf 8043645193033766928412) (lf 1098999263142838340)) (node (lf 663631) (lf 3162407) (lf 8855392031758801862734) (lf 663631))) (node (node (lf 1261025489527685140) (lf 16242262246) (lf 954868679756480547) (lf 120953527566344)) (node (lf 15772016811) (lf 112434528969722038816768052) (lf 1080949679992307736) (lf 14496071728)) (node (lf 16980091067) (lf 1007735) (lf 954863182198259752) (lf 16980091067)) (node (lf 51132995625029) (lf 3440955) (lf 122610043371558) (lf 51132995625029))) (node (node (lf 85837127663780156267462668) (lf 2031856) (lf 837755302262030364) (lf 120953527566348)) (node (lf 32439284441139) (lf 16577781943) (lf 954863182198259736) (lf 936846584397201458)) (node (lf 11806492703664705503264) (lf 9445859000902036996286) (lf 954858784151732270) (lf 11806492703664705503264)) (node (lf 134155184283858) (lf 3457359) (lf 1099000917913403462) (lf 134155184283858)))) (node (node (node (lf 147336437276682) (lf 6241869909) (lf 3285391) (lf 936842186350477320)) (node (lf 1826959) (lf 16040943791) (lf 927837190414254126) (lf 108858899480596)) (node (lf 9076653868811560468630) (lf 16980598971) (lf 9297942725255005323292) (lf 108858899480644)) (node (lf 5436383241) (lf 3260685) (lf 1080980466318344244) (lf 5436383241))) (node (node (lf 29139004465171) (lf 1827031) (lf 3506557) (lf 14496071688)) (node (lf 88859811084653856798556166) (lf 16443662515) (lf 1116998270368809024) (lf 93465736675370)) (node (lf 35738222026781) (lf 139105067049149) (lf 8855392004271011168284) (lf 9002947965552190685254)) (node (lf 14027448465) (lf 3195179) (lf 122608163454984) (lf 14027448465))) (node (node (lf 1946378251) (lf 6912794663) (lf 9664102424) (lf 91266713174028)) (node (lf 1433647) (lf 136355885498580) (lf 105557411561496) (lf 118760543928368)) (node (lf 1135012671898730652) (lf 2105595) (lf 954868679756480552) (lf 1135012671898730652)) (node (lf 46734814781461) (lf 3350935) (lf 122610043469874) (lf 46734814781461))) (node (node (lf 120958896808090) (lf 16040943819) (lf 963856091828633628) (lf 115454224236564)) (node (lf 12483739827) (lf 1693423836756623476) (lf 1080969471201902616) (lf 891810590002561074)) (node (lf 565315) (lf 1056889) (lf 7822257252446690033710) (lf 565315)) (node (lf 9076798002144061571270) (lf 3359067) (lf 3221323784) (lf 9076798002144061571270)))) (node (node (node (lf 5301985295) (lf 8389369941) (lf 3277173) (lf 111055640854536)) (node (lf 270365) (lf 1974385) (lf 1135002773273673774) (lf 1098993765584617492)) (node (lf 2031798) (lf 16846250171) (lf 1080949679992504348) (lf 1098992666072973380)) (node (lf 14832771275) (lf 3277077) (lf 8855301948771138011194) (lf 14832771275))) (node (node (lf 46732801187861) (lf 1585337443753263136) (lf 3441023) (lf 108858899480584)) (node (lf 26940786663433) (lf 16846315699) (lf 1135023663994601556) (lf 990889780730806320)) (node (lf 68723570860061) (lf 139104664395965) (lf 95661001654312) (lf 1098987168515063878)) (node (lf 102158438002440724053245970) (lf 3309875) (lf 134155384815624) (lf 102158438002440724053245970))) (node (node (lf 14698373275) (lf 1892519) (lf 116557896908824) (lf 7248150540)) (node (lf 1071961176664260774) (lf 8121147447) (lf 138546786926616) (lf 111057922768944)) (node (lf 516143) (lf 2056431) (lf 1080980466318344232) (lf 516143)) (node (lf 64327672045589) (lf 3547567) (lf 122610043551804) (lf 64327672045589))) (node (node (lf 221207) (lf 15772246187) (lf 95667175669800) (lf 118759201587220)) (node (lf 64325524299827) (lf 2040055) (lf 1117009263874179096) (lf 118759872823356)) (node (lf 1459221260487139394) (lf 17249050873) (lf 8855392014166615818286) (lf 1459221260487139394)) (node (lf 14564376788) (lf 3440993) (lf 93461307097096) (lf 14564376788))))) (node (node (node (node (lf 2617319431) (lf 12765696388745191374874) (lf 3162467) (lf 14495678472)) (node (lf 1319055) (lf 7584210991) (lf 113259361976360) (lf 115454224400404)) (node (lf 1499191) (lf 2040025) (lf 864776894657396764) (lf 9002902924058358759484)) (node (lf 14362984647) (lf 17248952513) (lf 1135009369000722484) (lf 14362984647))) (node (node (lf 10738606222) (lf 16980353243) (lf 3449251) (lf 118759201587208)) (node (lf 12953329821) (lf 17248952529) (lf 136349106503732) (lf 936839987327434790)) (node (lf 138001394393267) (lf 68727329235005) (lf 7600923335263932383260) (lf 14496399428)) (node (lf 131405666967751) (lf 3490077) (lf 8855392024062220468288) (lf 131405666967751))) (node (node (lf 14429905047) (lf 1925351) (lf 116553870237720) (lf 115455969345544)) (node (lf 10994736874783047434250) (lf 68727597867093) (lf 85765396856856) (lf 111055641018416)) (node (lf 12953559227) (lf 1153060609204125884) (lf 116553870114856) (lf 120960775454812)) (node (lf 133055538430163) (lf 3424567) (lf 14965833748) (lf 133055538430163))) (node (node (lf 51131384569877) (lf 16644964582) (lf 783712106733486108) (lf 7248314380)) (node (lf 62126769446959) (lf 16577880279) (lf 116553870114840) (lf 1098999263142838320)) (node (lf 1581121) (lf 2023615) (lf 1135043453861691432) (lf 1581121)) (node (lf 134705007239381) (lf 3342661) (lf 134155384815684) (lf 134705007239381)))) (node (node (node (lf 2885787659) (lf 9224371956933029609626) (lf 3244397) (lf 91266713174024)) (node (lf 1237135) (lf 16175194343) (lf 138548129792040) (lf 134148203773972)) (node (lf 12282388647) (lf 16980599027) (lf 783712100559470620) (lf 909835981346619460)) (node (lf 5436399685) (lf 3293443) (lf 981890277923356724) (lf 5436399685))) (node (node (lf 3422724115) (lf 16980353181) (lf 3391869) (lf 1098981670956531720)) (node (lf 417827) (lf 16577896691) (lf 927847086018904128) (lf 93463052156970)) (node (lf 9224227823600260169882) (lf 114852675792886373586534460) (lf 8855301932278463594524) (lf 134148204101700)) (node (lf 7583965263) (lf 3211559) (lf 9298140914424935563348) (lf 7583965263))) (node (node (lf 1261021641035644936) (lf 7852630117) (lf 954868679756505152) (lf 134148204101640)) (node (lf 128655344124075) (lf 112434676543674628493180980) (lf 95660598951960) (lf 7248314416)) (node (lf 12953559197) (lf 1007727) (lf 864793387331960872) (lf 12953559197)) (node (lf 64327672045651) (lf 3473723) (lf 122610043404330) (lf 64327672045651))) (node (node (lf 85837127663781805736230924) (lf 1925227) (lf 864776900026302492) (lf 4563795988)) (node (lf 92487031301390908245950482) (lf 16577650871) (lf 954865381221548056) (lf 118759201734706)) (node (lf 12953559201) (lf 8658067577) (lf 1080959575597154350) (lf 12953559201)) (node (lf 134155184308437) (lf 3293523) (lf 1099000918718709842) (lf 134155184308437)))) (node (node (node (lf 17985282058) (lf 8389369947) (lf 3457393) (lf 93465736462344)) (node (lf 8191210140627507527822) (lf 16040911023) (lf 954858788178526254) (lf 1098987168514752532)) (node (lf 16711688375) (lf 16846315739) (lf 837755296490618908) (lf 1098987168514752580)) (node (lf 12175328513094792527882) (lf 3293453) (lf 1135023662652096564) (lf 12175328513094792527882))) (node (node (lf 29139004497941) (lf 1827023) (lf 3539325) (lf 7248314376)) (node (lf 88859811120682653817520134) (lf 16577880275) (lf 1135012668878323776) (lf 7453376411968333201450)) (node (lf 68723839311931) (lf 141304224719069) (lf 9298113862040845713436) (lf 118760544239686)) (node (lf 16174948497) (lf 3326251) (lf 14967046152) (lf 16174948497))) (node (node (lf 3959660571) (lf 1958119) (lf 100065222246424) (lf 4563795980)) (node (lf 26941189349415) (lf 138555110105300) (lf 116553870016536) (lf 108858899480624)) (node (lf 532543) (lf 2105591) (lf 1080969471201902632) (lf 532543)) (node (lf 64327135158293) (lf 3440961) (lf 1099000916571226162) (lf 64327135158293))) (node (node (lf 120958896832669) (lf 16040943787) (lf 1080949682140479516) (lf 120952453464084)) (node (lf 16241836211) (lf 206716307161204) (lf 1135012667535654936) (lf 118759202062386)) (node (lf 581699) (lf 1056881) (lf 7822284274044454305838) (lf 581699)) (node (lf 9076798002144061571222) (lf 3318163) (lf 4563501064) (lf 9076798002144061571222)))) (node (node (node (lf 11745239183) (lf 6241820701) (lf 3309941) (lf 114354578391048)) (node (lf 4362346521) (lf 62129722499121) (lf 102264245534772) (lf 120960775323668)) (node (lf 2031808) (lf 16846119099) (lf 1134992876326256668) (lf 118761349333060)) (node (lf 1704138) (lf 3293461) (lf 9298023806540972556346) (lf 1704138))) (node (node (lf 10182981059645284720658) (lf 193522637078560) (lf 3539327) (lf 1098987168514752520)) (node (lf 1333091880732508168) (lf 16309182643) (lf 1117024658647875696) (lf 103358656905264)) (node (lf 35738221977629) (lf 1153060609606975708) (lf 954858784151683112) (lf 118761215328336)) (node (lf 120410953392339) (lf 3326259) (lf 122606686879764) (lf 120410953392339))) (node (node (lf 119859250954395) (lf 16040911047) (lf 131951059927064) (lf 97861098684428)) (node (lf 1071961176664260750) (lf 7986798647) (lf 864786790262095896) (lf 1098989367538040880)) (node (lf 1581247) (lf 2056415) (lf 1117009263874179112) (lf 1581247)) (node (lf 64327135043605) (lf 3178821) (lf 1099000917242314812) (lf 64327135043605))) (node (node (lf 188431) (lf 68727060930667) (lf 9664102440) (lf 103358656905236)) (node (lf 64324987412501) (lf 16712114393) (lf 1135023662652096536) (lf 103361341325372)) (node (lf 1630279) (lf 17249050865) (lf 9298113871936450363438) (lf 1630279)) (node (lf 16644776150) (lf 3473761) (lf 3221389320) (lf 16644776150))))))
set_option maxRecDepth 524288 in
private def p11659 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe76183826a872b09741d0404180820e741ca439f8022005a085c01104e2042a155c1010556018c20f839f0ea50e8608780ba807f0e8401f441185de1f521f2c3030f110efe18182d687570efc1d543e180820e741f1817c85070f942088282850305f41f0828087cb0f943aa42ab83ae0aac3ab47e584960b4a0fec00f002d07c60f881fc8b0f04d42c347e384e6003c1418411072e005a3f0c00f0031145e28c8517026e147a166c2ad05991f7e0b1815f02310af60b0816301e90ae615e82b88fbb0c3419547db80ba0c7c106441d86e610723ecc057061a048a3cbc14d0f2d1f5e0a7817280d704f403547d5808e07ea17ac2db05e90f461168072808b01141e847d3856a0b523e8c19b034110de14c84368f9f023c08a43a7874e01a21f6c3ed07fd0b8602282e08f9b011c0fc441d84760f2620e832885c3056417080ed021a0f241a946d78c4a064436b4437804603821e8c2e102190e9e1d383d080d7015c186843700d50e9611083a4842306741084763828e1d8a213c023084d1f2e00b87c987320f9a029c03500a51f1e385868303be1bf2218c0a308611ed612582d4894f129c3e380288ec71d8c06581730106021c3da47c7894e1f160db826c8f870e1c3bb412580ae04f409247c1845e01d23bcc0a90ef11dfe3bf823c8f5f08fc3d7805088270e6420947bf85ce0db215cc2b906d91ef61c381728f770d6407047b984f6033a144c13d05111ede110837304791d8e065835506b204b404587628f6b1d8c1ae812c824b0c34092416b82d606961ed8401047d007600e81a4881b0c7c108405380a601a2144c30d00ae05641108373013a0fe41fd83cb0ee61054092812300d201ac1958329052e003c13982ad005e0a0420683b3005a091405b80ef05be0a24203478b803e1d8e06580de886f0cac1d4c3a9086d10fe0d58028887b02e408a443b84ba02e2107c05d063e083a21cc01f01bd05ae1bd816a88630dec3b3816a885f0294039441b8802106a214c29301bd109e14c80de884308ec195841d882a0fea20cc373080b088411d440383a619ba1fbc29301b90f761e9840487ab0afc07c43b78c4a094430c42978652093c19541bd815a0eda0b2c165052d065e38f872882af055c3b1416d82ea1e2a0adc3870551031e0ab816c816f02b406340ab815602da05ac0ab0169042e0bc81968213056c08540f182b6042206dc15d01b502be05780f082d3055c0b4417d82ea05f20bdc17b03790f4e1ee83d287930f741e44081880602021d3c403074d0e661ea8398877f0f541df400387ee000a1cbc3f7072d0fbe1fb83ee882f106420b43ed88320fb21dcc41907710fce21383f28787109c1e14415886210ba1f8c43107e1101e21d840687eb10ec1fa43eb88760faa1e5c43b07950f1621d83c48817105420e439388420e4a122c42904890e2e214838a86a710fc1a94409887a0d4a203c43906a5091620382448757102c122438f88120912040c3ab0101000e1c78002871b0e34001438b8716000a1d2c09d047a0fec21883a500ae01a4217830d06520fe421d83cb01fe048e0ac8122824b0564092419982f206623d2c0a30f491e6e0b0879a8ef702a43bd47b3857e07223aac1750ea9070611981c0868f05941a340dd82ca037208ac163022904be0b0812e83f708d40fd41f9846a07e20fbc23503ed07d611a81f4842308cc108420d84660832107c233041d1d4611a87508eeb00bc077877500811ec602687af87fa0e8e21383a28f5b099c3d5c24905a50ec621383b0878f109c1e3405b80b601c23d4c0630bf51e9e1f2841e831b098c0c647a586f608ea38fc71f03ae074c344471f8d32077c38f472183ae1c823d1c09d080a01a41d4c3dd07511e76051879c8f430974135479f851e0a341264425884e10923a2c25d04cd1cb6352872d03aa1d12371c2bf038917be2e585ef03aa179a33dc6d10cf60754371479d86f608ec3b2816a8257058409543b784e6003c12280c708160f541db40ef815e03ba3cdc31502551e6612d8188825b0584096479782c20c54096479586de0b241944793814a00aa070c16501c103263c980c8852f037414ac297052a0932064c0ad001e03223c9c3b307211e461b883288f1f058415882b5025d1e3616b82b303d11e2e128817c87cb0fdc1f2439f87ee0e7a3c4c33d03ce0b5a3c3c17500ca1d543ae83e707430f541d04785848e0924190478384c602ea3c0c38106851dfe1ff877d8832105c151477b803e00aa3bcc38102e51dde05481728eeb00b41cd43bb85fa0c141b6402d88520eea014c02d010e00a2249c0e501d2124a086c15b02191dce21883a48ee30c44187824c853709d414d476f8602099a3b6c0a90059070618b81c104191dae0a983448ed3007c014476381461d8c3b3c23d0ecb0f6c200c40308011d8e051816c8ec30afc07b475f803e01de054802680eb01d404180768ebb03fc0ef802f00811d6e14982a88eb30c541b6440f84e20a021f0c3e10842103a3abc325059d1d5612981df02f91d4e0eb803100811d46177804703ed0e7620a839c87d30fa421483908e9f06cc215c29105510d1e14980e08227097408980ba81bf059406f4345868a0d541a343b588520fa21d9c42907650ebe1d7842b07690eb621483ac82e7057c0b9474d879610ec216416b82ae05aa0b4c0a302d1) (ReplayFast.packedGroup 6 0xd4c13f82df048a0e3c1c883df07de040c3aa803503fa05ec32f87610cc904260db876c80ff0424098877909fe036c03f82f10996051c08b84ef09ce0ac427e4109821213843bc84ff00fe0bc426587c309f6045c27e84e705ae0b1c26b814501ca1b0a084c77909fe036c03f82f10996139c08b814509fa0b1c194876309dd01fe03f80f18ef213fa03fc2f1099601fc0a284e680ff13b417884cb01e20e143bb84d709ce051c277812501da0f341e783c7077201fc270877b03560432078c4fd01b60bc4265809d00a2139a06dc2f101670884265407f816603c4084807f06a2036a178c2f109fa11661c2863a85e3029c0a787bd05e209b203ec13b00f9115e1ae836906b21c4c3b74267848e099a1c5c2ff04d502b6056800f07150f161e285e4830b08d411b8184878b16e411a8237032206142f5410588ae11640768454816b02d405b407d81da0c341648105078a0f2c03e40238742008c131441d8442027420e418584b606123f5c14f0f7910361c1874e863701742064317862e0c6c126476b84b20b9c126422f845e1daa0b4c0a302d11ede0b182e506d91dfe132824c84c7098c0c44771801a11523a6c2eb03f11ce6123826a856f0aec15b836c87d3097405d432986de0c34092874d06510ac618681250e9a1e52157c2b1055e0db21e4c3830eb508e61b9821d05960c341e4823882170e7c1f4810a85c70b8c0fc46d78dae122a325c7290e72192a36bc48501ce11f20f4c1ef0fd607a236ac13b0282166a369c24903111b2611583448d8b011c3e6875107421ff234dc35d06aa0aa2345c2650ee119ee12d82688c370ddc04e877e8a03140428580e70a0d14ee09b853a8b570ddc1b985aa803b0a2c00e43a184c602e214cc237074109861308298817f02fc1d883d68657186c195867a8c43038c074857c89ab007c01344cf89b2135407384ce8c3f14fc2aa80e70ab9186e33d81d703be1b2a30cc61b0d92188430c461b8c3e18840c7861a8c3f1a2c30f46218326065436244df8daa1b340c886208537039426f41a983520a6a15fc2bf038d1a2e0c886d28ceb1b5c36741d38d36074c345440380b208643f743dd86f2031a195c4030ce905ae051837b02d5086e18580590436081a034c069065504363db83dd024901f6086807d024502ae00580aa880b0dbc2024735884a0bda255c73508de04f425541fb83f60492404c139027614c239ac137028611b21d3c099006e0e9a11fc0a3047d078601d82cb03c1191638e87350322191239cc1910e710e9e07683a68b3b121c2c8859d027214ba398c0a3013a028426446358c6a190438c81910e610ffe04283fe8c2b16ac297813d0b39166627284c9028a13da292c133027e050429245858b32050c28e45158a1e050c2b84487890e147409a8584890f04fc09985228837106c073813f0282145220dc13f028214ea1e0c1ad090d0dd620d861483f71d343ee417f82fe07ea082c3c102090146164837500a1201e01c8546900b0d741ac834087db087c0264181835a06041f6823e9007095c13443ed87da0072400c1ab082d0be610e82f88f5f0dcc01b822100991a4e0db80288c0f020c0b9423b86de02740a28606809b026411d83fd07f60e8c3b988010099181e11082c900a3014411d43a78fae04f402b83a686971a2434981910c0d0bee15f824c85ef0bec1a582f6882b0b2c01e81e080a30ff41fd8425082a0142211c1c703e90ea601d8508858f0b1c16484e680d30ea4034420186de108c17d41bf83fe06fc10042f982820be20dfc1bf0821108e211832e8f47011c08a4767835a0dd43d747378ece1cdc28e4767806e00e42ca4737807614d2399c7a304790a860d882a08d7308840a182f885430284150416986f61d9c0b44423882a108a30ac37704710b861b882e085430ddc150823e869b064433442f38c861c6c0c8873280f71acc35c81910c2901e6324872703221cda037c30704d901b6036807900dd01463ca834d05e5013e028807b009d200603e8068874b0dcc1d24299853202e23ffc20103fe078c0fd47fd87aa04523d8c227067d1e9602e812e85eb0b2417a42e1861a0b820d2c09f035a06921d7c0a1047d02d61d780b4837b035c0de47658f6208fa20bc0a303490ffe047802685f31e943b28168834b0dec0d2816885bb0b7417c42a187fe105c15047fb8106022c01347f9814a01c2057c2ad005e02ba14cc2990fe9069e0d387f48fdb029401347d9805e1fb23d7c0a10f5d0aae12782aa874b04ec1d2441f82c2107a3ebc13d0fb11ede04e87b682d30dec0b447cd85de1f32389c25704b20db231dc0a70fad043616e810c8c6b18d40ca81930e2518d631d818f0c691fde13a819a8feb097c0c440f9857203e23f9c7f30fea162c01b84f08feb00f401c84e48fe7132428c803b0a511de60a8877882af0dec0ab47f186b20d7419f402b836a0084054802a8fdf027403447ed855a03ba3f5c2b303911e5e15a82d28607032c3cb417d86061faa00cc17d0f9200620c6c235046e17340c685e88fd708d40ff47e982e6047a01fc03f07cd1f9e1198537043216ba3eac27d03351df615a80f885f3109417c43d9846a08cc3d9439387b2031a1c6c39307190f663be83d88eb3035c05a47578a6e14ce10b85328ea709c4140c2510501107e1bf8758874309a413582910775)) (q (ReplayFast.packedGroup 6 0x39424d40e1852a03821f6c50101c6144a1f2c50101ca14420b0c38302c1088e11184148473027420c413b827608e21ecc2ef0d890f36392872903ba1a221afc1d106be1c8a0a2c5a9028a14a20fbc23703ed0f161cf8413081d0cbe244858085bf0cbc16f42eb8e5a0bac390814a8227044c0f740f181e203aa1ddc68b02b10d0e1bf8342824f049c07c437386ba0d0a0c5c25b031503ce0798118842b0dcc21041c9842a14e20bdc1930e290116022817a822707240f5408f811e044c07043a18f9e0d1a174c2e9022900fe0ef803e869f07a43b7431d8c521bd40c886f0825f04bc18c831c85430d3c1504381846a08dc0f5436784b61d32048c367012207e21b6c319025d0da618f87a4867708dc0e242d3846a0b4a19ac33506750d9617480ea84131d84104435f83b6052a175c14b03be1cb2078c0f105d6093218ec31d04990cee19d80ea86b708ac0d042ed83be077439242e985da0ba4126427984f203aa1a9c4c3088a11e21a0c73706a600d215cc7fb0ff107f61be8340819306b4257403d87020a1a01cc0c90072115401e8450807300e401d846881931174251803708e502ae06481fc812f0c5c15b405f820e02aa020c05f012d00c601880630082006a07bc18501ed0ade13c819a82c3058424b80ea855f057c1c381e884c318ac0c88702847f06c411f41d380760dec09f83ec839b03fc3ec402384c2008c1d0414b8296073434e81d90d0d07360e681cf0d1d052e0e986a4827b0c3409e841c80e701cc0a540f980e603e211bc073056d08d603982ae846701cc3db41e980e61c4a0c6c073083d061603982b882b301cc1dd40eb80e60db204bc073012d02e63e48754812b03b41694093828605a2046c24904d1022602c83cc80e7061403983c506d2025407580e1011a0564044833d0f2e10f2044c1590112025401381e901260d9405c8237023905f60a7811e82b30c1c25b85e8817302e40cb81eb094502360758073078a0d7c049835b046a02240468365046601c40b98159023e046418081150f6607ac1a0823082b30d6c044817308ad03ae05880eb060e1e82075c4b7031902e605c81e902fa0da404a80d101be10ec2e640b983d21744058809506d203841f280b9017a05f40f483d901d608d411985d50f6607ac06881590b9d0f960f485b681730f640758235046602e42eb87b30bdd02e60be8131017203ac0eb81df08590f660be8073078a0cf41f280eb062617520bec17d06b602240b98185099a0c0408f417d830a05f408083d90bb105f60c284ba81d703ac07e80fb0b960c0409884d681d7135407f80eb0bbe05f42ee44d786b602243f440eb89aa03fc0758369012a034406f8185099a10f603983c501260d9419e830105a60474124843c89ab171405cc369012a022406885b30172037c2e085c3004e035c05e847c899b16f42f381910bd912ee2e385b30322172205cc369012a16fc2e2825d01a2037c05c44b78b6e06442f144b584ba09a21ecc5b50322176a11bc3d9022907a611a830703fd00fe01f875480e701cc1098235046608dc0f483070e721f42259c30104d901ce039830105aa01cc18080ec80e70d6c1af8213067e01cc25a84b30fcd12d610a8233043e087429c44b380e608cc110853280e7084c044808d00e5115e183811e885b17841ec85d286270c043cb42e786261ec2151c377054508260fa87cd05ce03da0e4c2bb04120722105c16704150dae1b58456847f0dec11f4405870e1d6a1c9c37b0b550d2604e873281330264202432f82662022196c085022906be19783490659028e05181af050a0e4a0cbc71f085a065a24cc087011601ca24bc319063a1dfa244c13d0b2509fe13f86d6828312240a0813f0a6d12262cb81430a35117e02382ef0ffe1f321c7c4bb071e12221c9c37907250f0e1e1845e81430ddc05044938282129a050c0a10ec9111e05284d4888b05143d74181851606020abc0e902ad0f3e129824f0e4d082e1e7820a81570954055442d8d4607543a14051814201421f8c3810292181c3cd43ef869a199a1e9c387023d008e01180de879f050c081420b820614942c3414b86da082c0a541fb827a07ea0a5c2b7038d016e0a5805a879b027410c8732878f15142a480e70a790a1e143817287730ee425243c388a603a422d43b9894203a423f438f81d212c21a9c737099a00f427443518a6a169c35c85b08653185419485230286168a194c1350a750b46168824c85e3123425f80e909690b7e0a2859e85af055406942c78f9605b2161c22b03dd0ac6310857701ca169a14bc49701c612c213fc49304fe1262143c08701c109fe07184b2848b00d427841b7803e03820bdc2ef0f45056606b853e8247123c07484b682131e3416941038a2e1494404852081e308d43df40ed849209aa053c0a70fd5036e1f883fa806b00d422e407f862a1e0201ac03509fa1de427f80db01da13ec3e18131028e139c163807f09dd03b626b80ed09c2039407684e1050e1de427f80db05e2132c30d81af005613e2076c03509fa1de427f80db05e2132c3b184e7058e13bc0a2807f861a1e5439a8432808b098c3e6403581e20e143bb8147022e13bc27684e701da0bc4265814500ae0c3409183cd078e01141e5842d07860f4c0ac80db00fe111c222802b09f2042427d83710f220a143ee82970586) (ReplayFast.packedGroup 6 0x34c000862d0c4a16ec0308005060200c4025862901f600f403180a7023d00f618080d30e8a019401e40638d2611a2025c0810efa0c4c03a806280630c04003862d0bf6012c0f381e500ea191c01886290efa0c4c031c0cb025201fc1a183e4806303ec018404b86021f4c1df862902a603ec28d40078396075416a82b30c8d0006003830700960af4088800101021df418980af041e06341364001800e018c003833f03e6012c1ca8007060e0cfc03080050001017e05e8503057211fa000c4a304a6077c3aa810107be0f841d6800100321954334865d023a02f402f404b800e0c1c3d08067000e0cfc00283070096064433a838b0d261aac3d580bd02a61192033c007067e0d34003833f00c2064418e84a302361e1c39d400780ce01e404280070d5a1b9419780bd0392012a003c0670cd601e4042817500c20014068874b0dee00bc3ae86ad0d760e6c00380ac810b0c040b18301023e0c043ef80d3007a01941e98173023a021417487e504561ed201ec109041e047c3c0803d07e20c4203cc1110fbe065439f80790096096c0d380f904d5019e033866a82c70254093c151023d019e002806100360e641f387550f420c043a5406586020802002c00500c31a84304868d067e064434a4005800a0cfc183806100ce128c3c4806507de17ea032c06506b5019e033811b00090186002806101a2019c08dc307067e07fc22f811c80c3018400280d300c70c1c19f80ed0e72018c08f814702a204740df832080c70c1c13680ed0f3e1ce4135833f055e046c0b182a705e606540bd4061800a0c1c19f85bb0c6e17ec0fd863d00c6019403082170c52049c136826b03d20a9c0c78642842f189432680d1067e18f431b85bb060e03fc0c7864304da06a43d0826b07ee0a941b3825903d20cd418482150ae108063d6836b04ce08d20fdc7a90c5902561808094835f0a9c15282d2815f1df40a683128103044415a8313066e0cc4075879f069d00163ef866b00c61c2400286f7024e01e43cc825b0531001633580630e1219240328747000a1d2c19e830106aa1a4c040803708c61a4c0d78433084a0bdc23040818952080425340058cd6018403280630be21c9c1e780ff000901ae19f8714809709a4136825b060e01e201fc69309b100160ef8175055a00bc3aa803f07be0f8c025802d081602bc16682cf06de001202bc00904aa02f43ac400580ae1f7403581fb086a02b4002808080cf085c03380630cd9085e33080650e190816156877483bb0bac0b441d183ae07740e8874283eb198c03186fa83e30f3417681db0e9105b60b68243050505e60bc8195093905e620e860482db093c16787a702d9052612e8164818f072c0f8832a813f027c063411186c6044203fc14900fd049e1b08126811305e40fa4041829e0102039c073067501a6185821704090166110837700b20c2c044829f00d10dce2fb85fb0ea617e2070c01f01c107160e581c486bf182c34781910d460cfc34b435b8e5619340c8873a84130824371435786ae0ea42814357806e201a088c357022203da05fc00d013e0de405f80c686b3184c34986b104d2096c0c886b6867f096c1ce40f587aa104407a43118622033a0a9c1530f8108d619b8331046a0d7a12fc637017a1aa2063c0e9018d02860d880a080170954005420f86b20dca01ec151007906a618282a704d902be07f80ae814b1fec05283d0830b083c12f81a8816b06141d280ea8017035c00580b4856f0d6c17382b7067d128e397864f03221cf222ec58b08ba1652108c31f04221f6a250c64f0202182224dc49b0d1912760c88690893704043974283849e0a0a24bc0e90a311056180841489231ad4007866684131f3410444898cee1af407f86e688e702ec06e41f582ea05dc38740918ed607d404844218f1e05521aac3010f590aee23f84a101c61242093c355024d09f613e842081ef0af407b412786ba049a0a2c1450ead048e09184c083af1a7c3a481d70e8107d615d81f488bb039c2b6443d8c4e1bbc0c886f28827104c24744318e021c1c0c8862e82df08b40b7432f865e1c2c35180fb0df10d4e1a98460884f159c110850c865f0cbc08080ff0dd50cbe33e80fd0d0504ce09985048653162c2cd81390a510b7e19484ab0245082e21382630da60592038c08b010e01c2081c32f0206082c16f432f84160cbc081442d8daa16a409985a0884304a406741358a86140c09a8544883f050c21841f383221c12039c1f300e510760c78602874b04a41d240f98706058407c43ed83be0a021eec18f0c7d0f1e1cb801a86cf183c06b861683ef0d9c126876b03ed070e11b81c2821b152c281810d0a85098613086fc874b09ec1904289851208e21afc1e90499087604f83dc83931a4c23f4145843e08740e44141828205142c5420d862e0832175c4bd026e12b214dc4cf0536138c07184f482970bac0a581dd06bd0a6e074829a82bf057c262427984f20f1a0b7c14f00e9057e26884d3074a1372020c15f02de051c020427987da03a4072856a84eb09d413c441983621572027c037009d016e052805a87db1644071856e86cb11fc078c4a501ca1242048c09101e1058e0b1836487cb0fb41f280e90a0107160e28196848f091c13442b18562187a1f6c3ed0a5d10560898158881f103c24644138982039424e440f897e))) (q (q (ReplayFast.packedGroup 6 0x18d2016c11f012200b4076879f02b500b613582590e7210ec15380d3005a033c094811f02e60cb408e40918526008c04b82a70f42024204dc2fd02c1025e2028023023d0246143811e81171a4c14d83e5006e09e2044c2ff07161eac12c82570145021e212840880d70c1c0644059813a016202ec05d04210186035808900c200ac2464061810e0182044c0890ab21de4246408982ce047a035c06b0ab202440458153011205aa035c06b09190246043809100d6103c25381530ace1d8c2a9808b027605bc2af40918ac6156417880e7088e1502044c0890ab1022e24686930362158a044c4930acd021e349848c80c314342ac8567084e050c3ce85630a1a15642b38087053e0182043c5630a1a15642b384db084e050c04d82a104290206079836c80ff09dc13d807880e312d40b2406580f20a443fa4063836a1f5202bc58f0b26086c28c402b815200ac3b68057035205ca02bc3ff0eda1a4c07c806f0356015c3cc82e280af053c0a387790d26061c26f80251006057c1a580c906ad012e37083070c32012612d826a808302fc32240358f0a015a016c05704d5008e1838265052601e4011811708e609ec0164023852601e417e8161010a008c1c1803505ae09ec040877e806b0a4c03c8023005a09ec214808b010e0f42016c2930602008c1c1877f00fe07aa011c29307061a4c03c8265004611cc13d877f00fe0bf40b08085062e02d40618301079206ac0168459046201c406f80350082009431184890ee101062a88561021a14241d3854c805b0464011c11704ca0a4c03c831705fa058418080850706008c06080d5008202b40cb802d01a20982011c11704ca1a4c1498079062e0bf40b08301010a0f240d5838308520fdc01180d3008205540568499032e084c0ee84b080831f3405d403985960d7a012c025070a1d3c01c84b5086d00e61c280410c7603c4024807906020c1c08b808d048e03dc134825b087a0d2c031803901fe10c40f782c3028e08941904049804a0a4440140418056009608b83e900ca0e14012829301b900961c2830105fa0c1c08b80650d26099414e8001004a1e6431a82a500f2058407b8317012e1ee404480d30082012404884230efe072c1378281087a03ec1b9860d0c6218e43088255009503ee006810480cb0e1431d806f011a0bf4180880300ee1e6403283ff05c6044c0e2802101ca0d041a540dd81ba034414340658372019205fc0bf032a0f72075c375054503a6349880281ab1ee405a83a081830e0c119827b0efe01fc3a8818a8123092c04840bf8e3a1c5c0c98638816704d405985070272153a059c13f026502c61ea8209030a071a051c339066601da00ac3cd03e2005434f409f801e00441ac402d885a162c2c181370b2d009e158838f003f035400f40218d2600840b380c1003e13842be82b10165007e013801f0fda030401086930ed21fec0da8303005a200c0db402d805a13ec27c80e9014500b6058802d0b5a121c0d2402d81d202fa013c01f0fda0304010869301d603a401684ff0996009c0d8841e805b0dec016809e81d7059c1a840c1804214fc00f87ed01821a4c20c84168183142409f854681670de404f83d7076200340604027816613fa010c0f901f615b407583850d2615f4054811702e6009c1ff8573004215e418382fd0f320a140fc857b0ef2051c2bf82e10ae903ee3af80ea81f31a4c13640eb8aee007c2c580eb035603e43f6852881f3091434985a706ee0ebc1fe83a30aaa013e006804e81d71a4c2d3801f0f261fcc12281b10aaa003430240df83a2075c1af81cf0d3102d63ef80b481931f7c20a40738fbe01ca05bc7df01f102be3ef81f6815b1f7c0e140958fbe0cea049c7df04e902163ef83ba81071f7c19a40818fbe0e0203fc7df046d01e63ef815880ef1f7c07540758d260e0c21580c90d26121422d800d060e1902038c1450432087c11085ae80d7053c15c401583b60052033c2950871019633d863480c703ec07e835e80c30884049405f827e10fc20b40578fbe07a2025c24f055a06f201ec101064a05b2018c67f0c020644340833f0d0500560ec835e800f0054349858502ce001c28a80e7043a00b61ed8401047d00562758143098d001e0818131003e032c06f835d025a020c013400584e60fb2000c005000218dc333800701a21b3c35a8491002a0e441d6802d0de20e54354805700d61c9a016c00100621cbc3338007000a03442488015072200b403081cd020e1c9c183811c8063001c00cc7df0602018c00c8355035e068a00cc301024d001e00087df00c2001437f800700ea006418080d30d9e012c37880fb0a0611a412f86930e89006639586ff0e5e0d1424d83270a3d001e00086ff0fbe0184002800701021bc407d83010c6e1b3c02f87a10d51001e00086ff0cce18dc03080050e5e126c367805f0d520fa41ca81070de207341e383bc800300042fd8061000a189401880d10c2e003c01e8301000e1f8400c839104820ecc05b80d508760d9a031c33d012900f600085fb0062034430b800f00c20014327825303be0062018c0010c4a0184002862d0062193c25081df007a018c281806508d21a4c00f851d01ca143a032c4690d2601dc24b851c80c70ae4038806307720d943dd863a80c7029c1a382ba807b018400283e9072a041c10286288063) (ReplayFast.packedGroup 6 0x5440a3807b00020184164813d00950006000800500be009401d81170012010c0368015006e028401f40158002001402f802508b2013a002c01900020014011830700c600540a9808300ca00e4116802680470064000802f01a2008a017c005060e000406980cd060a00bc40281fd061e023c05781c500d6009a017c001000a018c06980cb060e01dc3e3802700fe07aa00ac1ef0029001608b800507d210da002c117005e0c1c31a8001000900be3c1825b086e0622011c08d00e10006183800100460a9417e80b700320e0c3a78799087a0d2c32580ff00a5008e00082a5004a0e0c1838023003201e404d811907b2044c04a802f00cd00061c180010eb610ac039802500ea038c0d6804080e70e0c215807300010026004848081070024091408180120d4a03dc009082501de00482de80e700241e0406d80120d92034c009081d019e004829680cb00241e1406380120ee202fc00904fd0176004844280b7002422040598012127a02bc00909510156004845480a7002423f404f80121192025c0090905011e0048466808b002425c40418012125201ec00908c500ee004845280630024234402b8012123a014c00909850086004846e803f002423b401d801211b200dc00908a1005e004846a8027002423c4011801211d2007c00908e1001e004847a800b001c0dc400383460e1c0ff82ef03660a9439c80ed010a01dc0ff804705de051c0018321022a098c0df40038f3203d2000c019053a000434d802d01a2000c03280488007000c0208179000a01ea005c02301da00b413580d1029100260148007800e0bf43e24007800e00ec114800f0d26002402d803504d10026007802b0d26006a003c03b033a004c015800f0012012c0058693000e004400b841b01a200c200bc1ab0076084c00980d3026205a2003c1ab0076084c0078013000e05a2009c02b001e002402581b50e6200ec10983ff03561a4c00b8225072608f41fc83fb07d60fd43b980130a32015c2c4858f0376100c09880d3019615ac0c0801d02fe1632009c02b0e6206ac01d8213001e1a4c1c9823d07fa0e8c0058009007a004c298804f0ab5004e01d80090056003c00b82250e6206ac1098693072608f41fc83f50396007c010852d0376078c185820700d2194c350868900260b1a010c02b0e6206ac01d8213001e1a4c1c9823d07f20fac004804b036a0ffc00f8527004200442884021830200740bf852a803f00ec0058009088a00f200bc02b0e6206ac01d8213001e1a4c1c9823d07f61dcc1fc83eb001600240da8045003e00840a085290b4a113c226801d069201b4029818300aa0e3400b40458076002c004803d0056084c0078231009601740dd80450022025a022c02b0e6206ac0078693072608f41fe83f307460784298804f0089012e0aa810300610116007802b00be156a01ec02b0e62084c00781ab0d2613942cc84f7099213d40188371047a01640aa83fd09e60fcc112831b048a06ec111401181d21e2a004c0090056022c005c03b001e00ac022804b00161b1c32b86cf002209c41cf8391076a0664101823103c6079c36586d105561afc0aa80d1024202ac357400b835600ec109803d0bea18941db861d0016042a01ec0450322012c044833f0cb21b640ef80630022027c36e86df007a03443604063858e005c05c86e8809717fc33786510cf219cc00882c7032202240638670808b00ec10981ab0db6196c37286cd02160944005c00b078900ee0d087fb085e00ea00ac015004d00ee00c804504ba00ac022804b00c6047c08c824900760ffc34980e1022a033c13e87db060e01ca025c0450492003c01580d300ce0554025831f0fb60da400c802b0d26047c22b807383de02c403c404b80760242022c03b0ff6003c015824d008a0acc10680630842034a022c03b049a1fec007802b008a070403180d302aa04bc17d81ec808b00ec12687fb001e00ac02280d10096040c18c80f30255012e015803110021fca022c0d30102055201dc00f00561a4c0d0809300370c141c4400f803206d4349801b001e09b200dc03b026208bc01588010fe601142aa801b04890116015803b023e0464172804501d2020a022c37d0fe206840a58073002900ee1a2822704262014364822f005606ac349811f06fa00ec02281690166055c2ce40458056047c08c87f300620ca401782bf015a0c1c022402f860e065a00dc35f064600342f98609049e1f8c06885fc801f0df40da822b056d002e14280ea80131a4c07484b5036d000e001833f0e31000e3198711001205dc014804b0032198c342871d001611fc22080bd0d4e0e541f486ed013a00bc1de8003072e003c35980d103ea006a005c0190e3a1a14331871b01fe040437686fb072a034400586b2813b041c08781cd0dd9002e3538273001e030c0258029017a002c06b8711041611f201ec1df007900ee18a814d03f900e601d8038812f09e434982ba8033006401684b281130bfc1368089005902460da819a810b02141bf842b05520a34147809105ce1fdc0cf409185a209aa042c085024e00b2042c2a5010901fe1ea832e80bf08e406d8222807f122c01f802b0aad00fe01f855d00be152201fc03f0a92074c17c850b02a6159202fc05f014a142a00fc693003e1172016c091005a0c1c069807f019e026c15282910fea)) (q (ReplayFast.packedGroup 3 0x3141d5400780060014036829d028e05440a7850f0ad2112422582890ae1001604b8003800600040be40038012001c00180850079000e0008009000a001c0088003006e003408f808502e21d3c3b380448023021401440078002001c1918080801f0c340ae83cb080e036409240078476000e004800502620004023801302ba038c0108085070e051c00d8007003a01f4186801700a2084c3a7800f05160054008800307b100561b782db010e0bd2004c00500be053c0a8807b0012011c072801e8013000411d8068800b0014004805f029e013a004c001023e0014053804e800b0014042802b000208ec030400580be) (q (ReplayFast.packedGroup 2 0x140058002800b001408e8007010a0e1c016814704d6012401a81bf09bd001e08f8005860e001400084de800b10343cc4003800600041364003805a000c0988001000a053c0a88147094e001c02c80570062016c02e805506de088404c83fd07f204f402682dd0796003c16082c5006604943eb82d901de) (ReplayFast.packedGroup 0 0xe0004001806f000a09a2003c00304d9001612d84de8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11659 : (runProg 6 (evenMask 217) (s11659,get4 s11659 0) p11659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h36 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h112 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u116 (R u92 (R u82 Z1011 82) 92) 116)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90) u114 114)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s11659 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z2294 u76 76) u100 100) u112 112),Z3762,(R (R Z6737 u68 68) u74 74)⟩,⟨(R (R u15 Z741 15) u47 47),(R (R Z2776 u22 22) u38 38),(R (R Z4771 u8 8) u84 84),(R Z7119 u74 74)⟩,⟨Z1307,(R u116 (R u92 Z3112 92) 116),(R Z5058 u84 84),(R Z7696 u98 98)⟩,⟨(R u36 Z1770 36),(R u127 Z3294 127),(R Z5521 u90 90),(R u36 Z1770 36)⟩⟩,⟨⟨(R u79 Z335 79),(R u48 Z2364 48),Z3854,(R (R (R Z6801 u44 44) u68 68) u88 88)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z2880 u52 52),(R (R Z4815 u8 8) u90 90),(R (R (R Z7165 u44 44) u74 74) u118 118)⟩,⟨Z1447,Z3175,Z5127,(R Z7755 u98 98)⟩,⟨(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),Z3420,Z5692,(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118)⟩⟩,⟨⟨(R Z484 u2 2),(R u49 Z2510 49),(R (R Z3993 u8 8) u90 90),(R (R Z6864 u44 44) u68 68)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z2966,(R Z4902 u8 8),(R Z7514 u88 88)⟩,⟨Z1513,(R Z3225 u118 118),(R Z5220 u84 84),(R Z7833 u44 44)⟩,⟨Z2115,Z3563,(R Z6112 u74 74),Z2115⟩⟩,⟨⟨Z682,(R u113 Z2633 113),(R (R Z4749 u8 8) u76 76),(R (R Z6990 u70 70) u118 118)⟩,⟨(R Z1180 u88 88),(R u63 Z3037 63),(R Z4959 u76 76),(R (R Z7547 u44 44) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3256 127),(R Z5297 u84 84),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2159 u44 44),Z3635,(R Z6548 u98 98),(R Z2159 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2327,Z3773,(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨(R u79 Z746 79),(R u63 Z2824 63),(R (R Z4777 u8 8) u84 84),(R (R (R Z7132 u44 44) u74 74) u98 98)⟩,⟨(R Z1362 u28 28),Z3124,(R Z5066 u84 84),(R (R Z7725 u44 44) u118 118)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z3316 u112 112),(R Z5534 u90 90),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R u102 Z2383 102),Z3866,(R (R Z6816 u68 68) u118 118)⟩,⟨(R u79 Z792 79),(R (R Z2909 u88 88) u118 118),(R (R Z4825 u8 8) u90 90),(R (R Z7360 u98 98) u118 118)⟩,⟨Z1491,Z3200,Z5141,(R (R Z7762 u44 44) u98 98)⟩,⟨Z2015,Z3458,Z5737,Z2015⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u113 Z2531 113),(R Z4313 u90 90),(R (R (R Z6876 u44 44) u68 68) u118 118)⟩,⟨(R Z1048 u22 22),Z2978,(R Z4910 u76 76),(R (R Z7524 u88 88) u98 98)⟩,⟨Z1530,(R u63 Z3232 63),(R (R Z5232 u84 84) u90 90),(R Z7845 u44 44)⟩,⟨(R (R Z2135 u73 73) u97 97),Z3579,(R Z6136 u74 74),(R (R Z2135 u73 73) u97 97)⟩⟩,⟨⟨Z694,(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R (R Z4754 u8 8) u90 90),(R (R Z7007 u70 70) u118 118)⟩,⟨Z1200,(R u127 Z3057 127),(R (R Z4976 u76 76) u90 90),(R (R Z7566 u88 88) u118 118)⟩,⟨(R Z1629 u28 28),(R u127 Z3260 127),(R Z5419 u90 90),(R Z1629 u28 28)⟩,⟨(R (R Z2184 u74 74) u98 98),Z3661,(R Z6584 u44 44),(R (R Z2184 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2347,Z3816,(R (R Z6783 u68 68) u98 98)⟩,⟨(R u79 Z752 79),(R u127 Z2840 127),(R (R Z4799 u8 8) u90 90),(R Z7138 u74 74)⟩,⟨(R u92 Z1371 92),(R u127 Z3152 127),Z5091,(R Z7734 u98 98)⟩,⟨(R u36 Z1822 36),Z3372,(R Z5539 u90 90),(R u36 Z1822 36)⟩⟩,⟨⟨(R u1 Z415 1),(R Z2397 u112 112),Z3875,(R (R Z6839 u68 68) u98 98)⟩,⟨Z917,(R u113 Z2943 113),(R Z4852 u8 8),(R Z7445 u98 98)⟩,⟨Z1500,Z3209,Z5147,(R Z7777 u44 44)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z3510,Z5851,(R u48 (R u36 Z2047 36) 48)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u49 Z2547 49),(R (R Z4733 u8 8) u76 76),(R (R (R Z6887 u70 70) u74 74) u88 88)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2992,(R (R (R Z4923 u76 76) u84 84) u90 90),(R (R Z7530 u88 88) u98 98)⟩,⟨(R u86 Z1541 86),(R u63 Z3241 63),(R Z5251 u84 84),(R u86 Z1541 86)⟩,⟨Z2143,Z3595,(R (R Z6384 u44 44) u88 88),Z2143⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R u49 Z2706 49),(R Z4760 u8 8),(R (R Z7086 u74 74) u88 88)⟩,⟨Z1260,Z3071,(R Z5005 u76 76),(R (R Z7595 u98 98) u118 118)⟩,⟨(R u92 Z1645 92),(R u63 Z3266 63),(R Z5430 u90 90),(R u92 Z1645 92)⟩,⟨Z2217,Z3708,(R (R Z6681 u44 44) u118 118),Z2217⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R u48 Z2352 48),Z3830,(R (R (R Z6796 u68 68) u88 88) u98 98)⟩,⟨(R u15 Z759 15),(R u127 Z2852 127),(R Z4810 u8 8),(R (R Z7158 u44 44) u74 74)⟩,⟨(R u92 (R (R (R Z1441 u76 76) u84 84) u90 90) 92),(R u127 Z3163 127),(R Z5104 u90 90),(R (R Z7749 u44 44) u98 98)⟩,⟨(R Z1896 u38 38),Z3380,(R Z5585 u90 90),(R Z1896 u38 38)⟩⟩,⟨⟨Z472,(R u48 (R (R Z2475 u44 44) u47 47) 48),Z3880,(R (R Z6847 u68 68) u98 98)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u113 Z2953 113),(R Z4882 u8 8),Z7454⟩,⟨Z1506,Z3216,Z5186,(R Z7790 u44 44)⟩,⟨(R (R Z2081 u100 100) u112 112),Z3540,(R Z6016 u68 68),(R (R Z2081 u100 100) u112 112)⟩⟩,⟨⟨(R u15 Z622 15),(R u116 (R u113 Z2622 113) 116),(R (R Z4739 u8 8) u76 76),(R (R Z6950 u70 70) u88 88)⟩,⟨Z1133,(R u63 Z3023 63),(R (R Z4934 u76 76) u84 84),(R Z7538 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3250 127),(R Z5266 u84 84),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2153,Z3617,(R Z6496 u98 98),Z2153⟩⟩,⟨⟨(R u15 Z726 15),(R u113 Z2743 113),(R Z4766 u8 8),(R (R (R Z7093 u74 74) u88 88) u118 118)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z5029 u76 76),(R Z7626 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 Z3273 63),Z5481,(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2240,Z3758,(R (R Z6723 u68 68) u70 70),Z2240⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2295,Z3763,(R (R Z6739 u68 68) u74 74)⟩,⟨(R u79 Z742 79),(R (R Z2778 u22 22) u38 38),(R (R Z4772 u8 8) u84 84),(R (R Z7123 u44 44) u74 74)⟩,⟨(R (R Z1309 u18 18) u28 28),(R u92 Z3113 92),(R (R Z5059 u84 84) u90 90),(R Z7700 u44 44)⟩,⟨(R u36 Z1772 36),(R u127 Z3295 127),(R Z5525 u90 90),(R u36 Z1772 36)⟩⟩,⟨⟨(R u79 Z346 79),Z2367,Z3859,(R (R Z6802 u68 68) u88 88)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z2884 u52 52),(R (R Z4819 u8 8) u90 90),(R (R Z7166 u44 44) u74 74)⟩,⟨Z1470,Z3177,Z5135,(R Z7758 u98 98)⟩,⟨(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118),Z3434,Z5706,(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R u49 Z2518 49),(R (R Z3995 u8 8) u90 90),(R (R Z6867 u68 68) u118 118)⟩,⟨Z1023,Z2972,(R Z4903 u8 8),(R Z7521 u88 88)⟩,⟨Z1516,(R Z3227 u118 118),(R (R Z5223 u84 84) u90 90),(R Z7836 u44 44)⟩,⟨(R Z2130 u97 97),Z3566,(R (R Z6116 u74 74) u88 88),(R Z2130 u97 97)⟩⟩,⟨⟨Z688,(R u113 Z2636 113),(R (R Z4750 u8 8) u76 76),(R (R Z6994 u70 70) u98 98)⟩,⟨Z1187,(R u127 Z3050 127),(R Z4963 u76 76),(R Z7556 u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3257 127),(R Z5310 u84 84),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2163,Z3637,(R (R Z6552 u44 44) u98 98),Z2163⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2338,Z3774,(R (R Z6747 u68 68) u74 74)⟩,⟨(R u79 Z748 79),(R u63 Z2826 63),(R (R Z4781 u8 8) u84 84),(R (R Z7133 u74 74) u98 98)⟩,⟨(R Z1363 u28 28),(R u63 Z3127 63),(R Z5070 u84 84),(R Z7726 u44 44)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3317,(R Z5535 u90 90),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R u102 Z2391 102),Z3868,(R (R Z6834 u44 44) u68 68)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2920 49),(R Z4838 u8 8),(R Z7368 u118 118)⟩,⟨Z1496,Z3201,Z5142,(R (R Z7764 u98 98) u118 118)⟩,⟨Z2030,Z3465,Z5751,Z2030⟩⟩,⟨⟨Z567,(R u113 Z2534 113),(R Z4315 u90 90),(R (R Z6877 u44 44) u68 68)⟩,⟨(R u86 Z1051 86),Z2984,(R Z4914 u76 76),(R (R Z7525 u88 88) u98 98)⟩,⟨(R u86 Z1534 86),(R u63 Z3233 63),(R (R Z5234 u84 84) u90 90),(R (R Z7848 u44 44) u118 118)⟩,⟨Z2136,Z3589,(R Z6168 u74 74),Z2136⟩⟩,⟨⟨Z695,(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116),(R Z4755 u8 8),(R (R (R Z7029 u44 44) u70 70) u118 118)⟩,⟨Z1235,(R u127 Z3061 127),(R (R Z4978 u76 76) u90 90),(R Z7583 u44 44)⟩,⟨Z1630,(R u127 Z3261 127),(R Z5420 u90 90),Z1630⟩,⟨(R (R Z2186 u74 74) u98 98),Z3680,Z6588,(R (R Z2186 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2348,Z3817,(R Z6785 u68 68)⟩,⟨(R u79 Z753 79),(R u127 Z2841 127),(R Z4802 u8 8),(R (R Z7140 u44 44) u74 74)⟩,⟨(R u92 Z1375 92),(R u127 Z3153 127),Z5099,(R (R Z7736 u44 44) u98 98)⟩,⟨(R u36 Z1825 36),Z3375,(R Z5541 u90 90),(R u36 Z1825 36)⟩⟩,⟨⟨Z460,(R u127 (R u79 Z2443 79) 127),Z3876,(R (R Z6841 u68 68) u98 98)⟩,⟨Z922,(R u113 Z2946 113),(R Z4856 u8 8),(R Z7446 u98 98)⟩,⟨Z1501,Z3210,Z5173,(R Z7780 u118 118)⟩,⟨(R u102 Z2059 102),Z3517,(R (R Z5960 u68 68) u74 74),(R u102 Z2059 102)⟩⟩,⟨⟨(R u15 Z619 15),(R u49 Z2549 49),(R (R (R Z4734 u8 8) u76 76) u84 84),(R (R (R Z6896 u44 44) u70 70) u74 74)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R Z3013 u90 90) u114 114),(R (R Z4925 u76 76) u84 84),(R Z7532 u88 88)⟩,⟨(R u86 Z1546 86),(R u63 (R Z3247 u47 47) 63),(R Z5256 u84 84),(R u86 Z1546 86)⟩,⟨Z2144,Z3596,(R Z6412 u98 98),Z2144⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R u49 Z2707 49),(R Z4761 u8 8),(R (R Z7087 u74 74) u88 88)⟩,⟨Z1274,(R (R Z3093 u28 28) u52 52),(R Z5007 u76 76),(R Z7600 u44 44)⟩,⟨(R Z1656 u88 88),(R u63 (R u48 Z3267 48) 63),Z5436,(R Z1656 u88 88)⟩,⟨Z2218,Z3710,(R (R (R Z6713 u68 68) u70 70) u74 74),Z2218⟩⟩⟩,⟨⟨⟨(R (R (R (R Z273 u2 2) u8 8) u22 22) u38 38),Z2358,Z3831,(R (R Z6797 u68 68) u88 88)⟩,⟨(R u15 Z761 15),Z2855,(R Z4811 u8 8),(R Z7159 u74 74)⟩,⟨(R u92 (R (R Z1442 u84 84) u90 90) 92),(R u127 Z3164 127),(R Z5108 u90 90),(R (R Z7752 u98 98) u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3412,Z5656,(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨Z475,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3881,(R (R Z6851 u44 44) u68 68)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u113 Z2955 113),(R Z4886 u8 8),(R (R Z7481 u44 44) u118 118)⟩,⟨Z1507,Z3219,Z5191,(R Z7792 u118 118)⟩,⟨Z2083,Z3553,(R (R Z6022 u68 68) u118 118),Z2083⟩⟩,⟨⟨(R u79 Z647 79),(R u116 (R u113 Z2623 113) 116),(R (R Z4740 u8 8) u76 76),(R (R (R Z6954 u44 44) u70 70) u88 88)⟩,⟨Z1155,(R u63 Z3024 63),(R (R Z4935 u76 76) u84 84),(R (R Z7541 u44 44) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3251 127),(R Z5267 u84 84),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2154,Z3618,Z6500,Z2154⟩⟩,⟨⟨(R u15 Z727 15),(R u113 Z2744 113),(R Z4767 u8 8),(R (R Z7094 u74 74) u88 88)⟩,⟨Z1294,(R (R (R Z3097 u28 28) u44 44) u52 52),(R Z5039 u76 76),(R Z7690 u98 98)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 (R u48 Z3274 48) 63),Z5488,(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2241,Z3759,(R (R (R Z6729 u68 68) u70 70) u118 118),Z2241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z2316 u47 47),Z3764,(R (R Z6741 u68 68) u74 74)⟩,⟨(R u79 Z743 79),(R u63 Z2814 63),(R (R Z4773 u8 8) u84 84),(R (R Z7130 u74 74) u98 98)⟩,⟨(R (R Z1310 u18 18) u28 28),(R u116 (R u92 Z3115 92) 116),(R Z5061 u84 84),(R Z7703 u118 118)⟩,⟨(R (R Z1812 u97 97) u100 100),(R u127 Z3297 127),(R Z5529 u90 90),(R (R Z1812 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u102 Z2379 102),Z3860,(R (R (R Z6804 u68 68) u88 88) u118 118)⟩,⟨(R u79 Z786 79),(R u116 Z2891 116),(R (R Z4823 u8 8) u90 90),(R Z7169 u74 74)⟩,⟨Z1471,Z3195,Z5137,(R (R Z7759 u44 44) u98 98)⟩,⟨(R Z2002 u47 47),Z3452,Z5725,(R Z2002 u47 47)⟩⟩,⟨⟨(R u15 Z531 15),(R u49 Z2524 49),(R Z4093 u76 76),(R Z6868 u68 68)⟩,⟨Z1038,Z2976,(R (R Z4904 u76 76) u84 84),(R (R Z7522 u88 88) u98 98)⟩,⟨Z1519,(R Z3228 u118 118),(R (R Z5224 u84 84) u90 90),Z7839⟩,⟨(R (R Z2133 u73 73) u97 97),Z3572,(R Z6128 u74 74),(R (R Z2133 u73 73) u97 97)⟩⟩,⟨⟨Z689,(R u116 Z2678 116),(R (R Z4751 u8 8) u84 84),(R (R Z6995 u70 70) u98 98)⟩,⟨Z1189,(R u127 Z3051 127),(R (R Z4968 u76 76) u90 90),(R (R (R Z7559 u44 44) u88 88) u118 118)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u127 Z3258 127),(R Z5311 u84 84),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2165,Z3639,(R Z6556 u98 98),Z2165⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2344,Z3810,(R (R Z6769 u68 68) u98 98)⟩,⟨(R u79 Z750 79),(R u127 Z2834 127),(R (R Z4782 u8 8) u84 84),(R (R (R Z7135 u74 74) u98 98) u118 118)⟩,⟨(R Z1364 u28 28),(R u63 Z3128 63),(R Z5071 u84 84),(R Z7728 u118 118)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3321,(R Z5536 u90 90),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R u102 Z2392 102),Z3873,(R (R Z6837 u68 68) u118 118)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2921 49),(R Z4842 u8 8),(R (R Z7390 u44 44) u118 118)⟩,⟨Z1497,Z3202,Z5143,(R Z7765 u98 98)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z3498,Z5820,(R u48 (R u36 Z2035 36) 48)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z4525,(R (R Z6879 u68 68) u118 118)⟩,⟨(R u86 Z1053 86),Z2989,(R Z4918 u76 76),(R (R (R Z7526 u44 44) u88 88) u98 98)⟩,⟨(R u86 Z1535 86),(R u63 Z3237 63),(R Z5240 u84 84),(R u86 Z1535 86)⟩,⟨Z2141,Z3593,(R Z6276 u44 44),Z2141⟩⟩,⟨⟨Z696,(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116),(R Z4756 u8 8),(R (R Z7032 u70 70) u118 118)⟩,⟨Z1236,(R u127 Z3062 127),(R Z4984 u76 76),(R Z7590 u98 98)⟩,⟨(R Z1631 u28 28),(R u127 Z3263 127),(R Z5424 u90 90),(R Z1631 u28 28)⟩,⟨(R (R Z2187 u74 74) u98 98),Z3684,Z6600,(R (R Z2187 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u8 8) u22 22),(R u48 Z2349 48),Z3823,(R Z6786 u68 68)⟩,⟨(R u79 Z755 79),(R u127 Z2847 127),(R Z4805 u8 8),(R (R Z7143 u74 74) u118 118)⟩,⟨Z1393,(R u127 Z3154 127),Z5101,(R (R Z7739 u98 98) u118 118)⟩,⟨(R u36 Z1831 36),Z3376,(R Z5569 u90 90),(R u36 Z1831 36)⟩⟩,⟨⟨Z465,(R u127 (R u79 Z2446 79) 127),Z3878,(R (R (R Z6843 u44 44) u68 68) u98 98)⟩,⟨Z940,(R u113 Z2947 113),(R Z4857 u8 8),(R (R Z7451 u98 98) u118 118)⟩,⟨Z1503,Z3213,Z5175,Z7781⟩,⟨(R u102 Z2060 102),Z3519,(R Z5988 u68 68),(R u102 Z2060 102)⟩⟩,⟨⟨(R u15 Z620 15),(R u49 Z2610 49),(R (R (R Z4737 u8 8) u76 76) u90 90),(R (R Z6930 u70 70) u118 118)⟩,⟨Z1129,(R (R Z3015 u90 90) u114 114),(R (R Z4926 u76 76) u84 84),(R (R Z7534 u44 44) u88 88)⟩,⟨(R Z1549 u90 90),(R u127 Z3248 127),(R Z5261 u84 84),(R Z1549 u90 90)⟩,⟨Z2145,Z3613,(R Z6432 u44 44),Z2145⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R u113 Z2738 113),(R Z4762 u8 8),(R (R Z7089 u74 74) u88 88)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z3094 u28 28) u44 44),(R Z5009 u76 76),(R Z7603 u118 118)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 (R u48 Z3270 48) 63),Z5447,(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2236,Z3733,(R (R (R Z6717 u68 68) u70 70) u88 88),Z2236⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u48 Z2360 48),Z3847,(R (R Z6798 u68 68) u88 88)⟩,⟨(R u48 (R u15 Z762 15) 48),Z2859,(R Z4812 u8 8),(R Z7162 u74 74)⟩,⟨(R u92 (R (R (R Z1444 u76 76) u84 84) u90 90) 92),(R u127 Z3165 127),(R Z5112 u90 90),(R Z7753 u98 98)⟩,⟨(R u102 Z1952 102),Z3417,Z5660,(R u102 Z1952 102)⟩⟩,⟨⟨Z478,(R u48 (R Z2478 u47 47) 48),Z3883,(R (R Z6854 u68 68) u118 118)⟩,⟨Z976,(R u113 Z2956 113),(R Z4888 u8 8),(R Z7497 u88 88)⟩,⟨Z1510,Z3222,(R (R Z5208 u84 84) u90 90),(R Z7796 u118 118)⟩,⟨Z2107,Z3560,(R Z6028 u68 68),Z2107⟩⟩,⟨⟨(R u79 Z660 79),(R u116 (R u113 Z2624 113) 116),(R (R Z4744 u8 8) u76 76),(R (R (R Z6957 u70 70) u88 88) u118 118)⟩,⟨(R Z1177 u88 88),(R u63 Z3025 63),(R (R Z4936 u76 76) u84 84),(R (R Z7544 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3254 127),(R Z5295 u84 84),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2155,Z3620,(R Z6516 u44 44),Z2155⟩⟩,⟨⟨(R u15 Z731 15),(R u113 Z2745 113),(R (R Z4769 u8 8) u84 84),(R (R Z7102 u44 44) u74 74)⟩,⟨Z1295,(R u116 (R u92 Z3106 92) 116),(R Z5040 u76 76),(R (R Z7692 u44 44) u98 98)⟩,⟨(R (R Z1737 u2 2) u38 38),(R u127 Z3291 127),Z5491,(R (R Z1737 u2 2) u38 38)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z3760,(R (R Z6733 u68 68) u74 74),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z2318 u47 47),Z3765,(R (R (R Z6743 u44 44) u68 68) u74 74)⟩,⟨(R u79 Z744 79),(R u63 Z2815 63),(R (R Z4776 u8 8) u84 84),(R (R Z7131 u74 74) u98 98)⟩,⟨Z1341,(R u116 (R u92 Z3117 92) 116),(R Z5062 u84 84),Z7704⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R u127 Z3299 127),(R Z5531 u90 90),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R u102 Z2382 102),Z3861,(R (R Z6813 u44 44) u68 68)⟩,⟨(R u79 Z787 79),(R u116 Z2902 116),(R (R Z4824 u8 8) u90 90),(R Z7355 u98 98)⟩,⟨Z1480,Z3196,Z5140,(R (R (R Z7761 u44 44) u98 98) u118 118)⟩,⟨Z2009,Z3456,Z5735,Z2009⟩⟩,⟨⟨(R u79 Z557 79),(R u113 Z2530 113),(R Z4095 u76 76),(R (R Z6872 u68 68) u118 118)⟩,⟨(R Z1046 u22 22),Z2977,(R (R Z4907 u76 76) u90 90),(R (R Z7523 u88 88) u98 98)⟩,⟨(R u86 Z1528 86),(R Z3229 u118 118),(R (R Z5228 u84 84) u90 90),(R (R Z7844 u44 44) u118 118)⟩,⟨(R (R Z2134 u73 73) u97 97),Z3575,(R (R Z6132 u74 74) u98 98),(R (R Z2134 u73 73) u97 97)⟩⟩,⟨⟨Z690,(R u116 (R (R Z2695 u84 84) u114 114) 116),(R Z4753 u8 8),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨Z1191,(R u127 Z3056 127),(R (R Z4972 u76 76) u90 90),(R Z7563 u88 88)⟩,⟨Z1606,(R u127 Z3259 127),(R Z5312 u84 84),Z1606⟩,⟨Z2174,Z3641,(R Z6568 u98 98),Z2174⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2345,Z3813,(R (R Z6777 u68 68) u118 118)⟩,⟨(R u79 Z751 79),(R u127 Z2837 127),(R (R Z4783 u8 8) u84 84),(R (R Z7136 u74 74) u98 98)⟩,⟨(R u92 Z1369 92),(R u127 Z3151 127),(R Z5088 u90 90),(R Z7733 u98 98)⟩,⟨(R u36 Z1819 36),Z3325,(R Z5537 u90 90),(R u36 Z1819 36)⟩⟩,⟨⟨(R u1 Z414 1),(R u102 Z2394 102),Z3874,(R Z6838 u68 68)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2940 113),(R Z4851 u8 8),(R (R Z7401 u88 88) u98 98)⟩,⟨Z1499,Z3203,Z5145,(R (R Z7768 u98 98) u118 118)⟩,⟨(R u48 Z2038 48),Z3500,Z5846,(R u48 Z2038 48)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R u49 Z2546 49),Z4527,(R (R Z6883 u68 68) u118 118)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2990,(R (R Z4922 u76 76) u84 84),(R (R (R Z7529 u88 88) u98 98) u118 118)⟩,⟨(R u86 Z1540 86),(R u63 Z3238 63),(R Z5247 u84 84),(R u86 Z1540 86)⟩,⟨Z2142,Z3594,(R Z6332 u44 44),Z2142⟩⟩,⟨⟨Z697,Z2700,(R Z4757 u8 8),(R (R (R Z7085 u74 74) u88 88) u98 98)⟩,⟨Z1259,(R u127 Z3063 127),(R Z4995 u76 76),(R (R Z7592 u44 44) u98 98)⟩,⟨(R u92 Z1644 92),(R u63 Z3265 63),(R Z5428 u90 90),(R u92 Z1644 92)⟩,⟨(R (R Z2188 u74 74) u98 98),Z3704,Z6672,(R (R Z2188 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R u48 Z2351 48),Z3829,(R (R Z6791 u68 68) u118 118)⟩,⟨(R u79 Z757 79),(R u127 Z2850 127),(R Z4806 u8 8),(R Z7144 u74 74)⟩,⟨(R u92 Z1427 92),(R u127 Z3162 127),(R Z5103 u90 90),(R Z7740 u98 98)⟩,⟨(R Z1894 u38 38),Z3378,(R Z5571 u90 90),(R Z1894 u38 38)⟩⟩,⟨⟨Z471,(R u127 (R u79 Z2447 79) 127),Z3879,(R (R (R Z6846 u68 68) u98 98) u118 118)⟩,⟨Z941,(R u113 Z2952 113),(R Z4858 u8 8),Z7453⟩,⟨Z1504,Z3215,Z5177,(R (R Z7789 u44 44) u118 118)⟩,⟨(R u102 Z2072 102),Z3525,(R (R Z6012 u44 44) u68 68),(R u102 Z2072 102)⟩⟩,⟨⟨(R u15 Z621 15),(R u116 (R u113 Z2621 113) 116),(R (R Z4738 u8 8) u76 76),(R (R (R Z6949 u70 70) u88 88) u98 98)⟩,⟨Z1130,(R (R Z3017 u90 90) u114 114),(R (R Z4930 u76 76) u84 84),(R (R Z7537 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3249 127),(R Z5265 u84 84),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2146,Z3616,Z6448,Z2146⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u113 Z2739 113),(R Z4765 u8 8),(R (R Z7091 u74 74) u88 88)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z3095 u28 28) u44 44) u52 52),(R Z5011 u76 76),(R (R Z7625 u44 44) u118 118)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 (R u48 Z3272 48) 63),Z5457,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2238,Z3756,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2238⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),(R u48 Z2361 48),Z3848,(R (R Z6799 u68 68) u88 88)⟩,⟨(R u15 Z764 15),Z2875,(R (R Z4814 u8 8) u90 90),(R (R Z7163 u44 44) u74 74)⟩,⟨(R u92 (R (R (R Z1446 u76 76) u84 84) u90 90) 92),(R u127 Z3166 127),(R Z5114 u90 90),(R (R Z7754 u44 44) u98 98)⟩,⟨(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118),Z3418,Z5662,(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118)⟩⟩,⟨⟨(R Z483 u2 2),(R u48 (R (R Z2479 u44 44) u47 47) 48),Z3886,(R Z6855 u68 68)⟩,⟨(R (R Z995 u28 28) u52 52),(R u113 Z2958 113),(R Z4901 u8 8),(R (R Z7512 u88 88) u98 98)⟩,⟨Z1512,(R Z3224 u118 118),(R Z5215 u84 84),(R (R Z7825 u44 44) u118 118)⟩,⟨Z2110,Z3561,(R Z6108 u74 74),Z2110⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u113 Z2632 113),(R (R Z4748 u8 8) u76 76),(R (R Z6961 u70 70) u98 98)⟩,⟨(R Z1179 u88 88),(R u63 Z3036 63),(R Z4955 u76 76),(R Z7545 u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u127 Z3255 127),(R Z5296 u84 84),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2156,Z3632,Z6532,Z2156⟩⟩,⟨⟨(R u15 Z735 15),Z2755,(R (R (R Z4770 u8 8) u84 84) u90 90),(R (R Z7118 u74 74) u98 98)⟩,⟨Z1298,(R u116 Z3111 116),(R Z5041 u76 76),(R (R Z7695 u98 98) u118 118)⟩,⟨Z1765,(R u127 Z3292 127),Z5493,Z1765⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z3761,(R (R (R Z6734 u68 68) u74 74) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11659 ok11659)
