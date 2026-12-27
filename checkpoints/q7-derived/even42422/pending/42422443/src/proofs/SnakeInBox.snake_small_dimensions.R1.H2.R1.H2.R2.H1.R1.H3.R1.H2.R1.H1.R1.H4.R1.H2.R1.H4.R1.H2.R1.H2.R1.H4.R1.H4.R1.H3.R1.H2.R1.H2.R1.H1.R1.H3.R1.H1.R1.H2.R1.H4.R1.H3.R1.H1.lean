import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s30966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981874338628845584) (lf 90117) (lf 90117)) (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 1974479) (lf 8855446067257749012544) (lf 1974479) (lf 1974479)) (node (lf 16443654372) (lf 1044926379994693668) (lf 16443654372) (lf 16443654372))) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 774711498374479912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725987057755) (lf 15838576735) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 107763548586026) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 864785690750517292) (lf 101717107957911) (lf 101717107957911)) (node (lf 15906709733) (lf 111059801817096) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 9002893911361545863218) (lf 3162419) (lf 3162419))) (node (node (lf 8043618171440365453450) (lf 1008926174237950042) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1008901982364893230) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175177957) (lf 1044953870201847820) (lf 16175177957) (lf 16175177957)) (node (lf 3244397) (lf 1098997070428012626) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7158066364012550996100) (lf 107212853116956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1008885489422041104) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 860264503768612872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 118759201587236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537246859) (lf 95668450787374) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 837761893560385576) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 990900776048754758) (lf 778331) (lf 778331)) (node (lf 141303352131776) (lf 127555295051826) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3691175955) (lf 963877535123947578) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 8265006130714777223212) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 8560172030501967134728) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8560181064089500958776) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682645) (lf 131954482577520) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839118407) (lf 927847081589604404) (lf 5839118407) (lf 5839118407)) (node (lf 16175194287) (lf 8560036929110215540756) (lf 16175194287) (lf 16175194287)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 89620667629596) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 774704901304713244) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248573974) (lf 990868890211549196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 1098987168514752548) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 95668451377198) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 8855274917277769089064) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272225) (lf 972854494452875272) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 127556503011396) (lf 3293461) (lf 3293461))) (node (node (lf 14563860617) (lf 981891934036115520) (lf 14563860617) (lf 14563860617)) (node (lf 12550824107) (lf 1080958476622889004) (lf 12550824107) (lf 12550824107)) (node (lf 1080992019110461608) (lf 8559955859918876213260) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440975) (lf 8117477227315245695044) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614215221262) (lf 8855193839290336739344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 119854821228596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177961) (lf 8560090972305744085012) (lf 16175177961) (lf 16175177961)) (lf 3441023))) (node (node (node (lf 1122313) (lf 981891932425502760) (lf 1122313) (lf 1122313)) (node (lf 127555698237576) (lf 837755296490618908) (lf 127555698237576) (lf 127555698237576)) (node (lf 51133398212635) (lf 12819152934) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 14496874534) (lf 1007735) (lf 1007735))) (node (node (lf 79724190736521) (lf 123156241842228) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 8855446054063609479208) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 118756382900232) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 127557442535506) (lf 3211559) (lf 3211559))) (node (node (lf 972878685320429704) (lf 981897981551394894) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12886425772) (lf 8264979110216524578862) (lf 12886425772) (lf 12886425772)) (node (lf 16846250187) (lf 129751768203276) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 8560235114981610897478) (lf 3391835) (lf 3391835))) (node (node (lf 6509830173) (lf 7084333429808762830864) (lf 6509830173) (lf 6509830173)) (node (lf 1941725) (lf 8043645209526441345082) (lf 1941725) (lf 1941725)) (node (lf 16846315699) (lf 8117513229723985657876) (lf 16846315699) (lf 16846315699)) (lf 756694357259911184)))) (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 8043645186436697161744) (lf 1466531) (lf 1466531)) (node (lf 1843345) (lf 1080969472007602240) (lf 1843345) (lf 1843345)) (node (lf 16443654372) (lf 12348489764) (lf 16443654372) (lf 16443654372))) (node (node (lf 13624500363) (lf 963864889196724268) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 7600833269868454576168) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605853) (lf 882806688410271800) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 120957688315946) (lf 8658067569) (lf 8658067569))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1080958476085526572) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 1098997068280528946) (lf 3359031) (lf 3359031))) (node (node (lf 10477894764999764770828) (lf 119859854639194) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231119008) (lf 837769590141796404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 9003056020057410568204) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 1044956074325377116) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483101701) (lf 878304192388087836) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 6346436651858344083484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7852417093) (lf 882780300131205128) (lf 7852417093) (lf 7852417093)) (node (lf 13872528070710259515496) (lf 990893079265738788) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95118293082253) (lf 878304193596047406) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 1008898681950601256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827035) (lf 1044946171204460618) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 111063023042616) (lf 3318163) (lf 3318163))) (node (node (lf 1237127) (lf 1008913531397734458) (lf 1237127) (lf 1237127)) (node (lf 66524279119913) (lf 7896134299634698403884) (lf 66524279119913) (lf 66524279119913)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1044953873154637880) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 6346382602065745772560) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 1080969471201902644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 774711505823563816) (lf 4764917767) (lf 4764917767)) (node (lf 10920724715757726105608) (lf 7895981168451274506268) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 135804250415303) (lf 12819005460) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 127557845188644) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 107214597963828) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8043645199630836695080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876645) (lf 666607514057605128) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 14497136710) (lf 3490077) (lf 3490077))) (node (node (lf 14563942549) (lf 1008913531800387648) (lf 14563942549) (lf 14563942549)) (node (lf 16845856939) (lf 837765192095268910) (lf 16845856939) (lf 16845856939)) (node (lf 1925227) (lf 6789149493632830849036) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 8560235113882099269700) (lf 3293523) (lf 3293523))) (node (node (lf 1564833) (lf 774698304234946576) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 123153624596532) (lf 15772377291) (lf 15772377291)) (node (lf 7986913395) (lf 8117396136133673811988) (lf 7986913395) (lf 7986913395)) (lf 94568939282476))) (node (node (node (lf 11342520455) (lf 92369916461096) (lf 11342520455) (lf 11342520455)) (node (lf 58827831894059) (lf 1080949679992504348) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003542139091) (lf 13153894463) (lf 138003542139091) (lf 138003542139091)) (node (lf 909407) (lf 7231952430489609371686) (lf 909407) (lf 909407))) (node (node (lf 9731940489) (lf 131952334995508) (lf 9731940489) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 1080956277868068904) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1990819) (lf 6272640657369000624136) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 15571026024) (lf 3424553) (lf 3424553))) (node (node (lf 3959660571) (lf 1080977173353726030) (lf 3959660571) (lf 3959660571)) (node (lf 12886311068) (lf 7896071250339426730030) (lf 12886311068) (lf 12886311068)) (node (lf 1941613) (lf 8560117989505461846028) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 8560280150977884684358) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 8264925050528321617936) (lf 1319069) (lf 1319069)) (node (lf 1062970471896088716) (lf 1080966173204283450) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121131123) (lf 1044953870738718740) (lf 8121131123) (lf 8121131123)) (lf 89619861766160)))) (node (node (node (node (lf 1204359) (lf 89619862355984) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 864770301614358544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107619411) (lf 1080977168320561230) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 14093533220) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559941) (lf 1008900885470511148) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234445) (lf 774711502937882664) (lf 11611234445) (lf 11611234445)) (node (lf 8389369885) (lf 891820484734795844) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 9002839863767970807850) (lf 8658034785) (lf 8658034785))) (node (node (lf 29139004465157) (lf 100066497855542) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 7600878308063751618604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 9002812823478508863496) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 7305793459875714990136) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875768844) (lf 1080987068958376032) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 680003) (lf 1080963973643681844) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 882786895388770324) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 1099005866923688040) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 927848736091652124) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 6862945485923151052828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689621) (lf 76972189581324) (lf 6241689621) (lf 6241689621)) (node (lf 13872528070710259417144) (lf 891820483057057828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 6863008542915004121128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1585337444088922204) (lf 1099005860212703295) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293453) (lf 127555697705016) (lf 3293453) (lf 3293453))) (node (node (lf 14429642899) (lf 107214866939962) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 927836089560449068) (lf 12953526455) (lf 12953526455)) (node (lf 8121098345) (lf 1044953869933412360) (lf 8121098345) (lf 8121098345)) (node (lf 3490121) (lf 9003002001051137835064) (lf 3490121) (lf 3490121))) (node (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 1008919572671742004) (lf 7047012361) (lf 7047012361)) (node (lf 13577380161132323242088) (lf 14496727060) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 92363473453096) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 774704906136551452) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191327264458147414166) (lf 1564708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 1098999263142838308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 107215269134388) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579237) (lf 864783495753891880) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925349) (lf 8559955857719852957704) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 134153707094086) (lf 3490079) (lf 3490079))) (node (node (lf 12416458889) (lf 105564055994432) (lf 12416458889) (lf 12416458889)) (node (lf 138001260109979) (lf 95665565106222) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742763) (lf 101164465455116) (lf 7315742763) (lf 7315742763)) (node (lf 3490133) (lf 1098997069488488516) (lf 3490133) (lf 3490133))) (node (node (lf 1826971) (lf 7895981161854204739600) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635)) (node (lf 7718199347) (lf 972885281584218132) (lf 7718199347) (lf 7718199347)) (lf 113260637044803))) (node (node (node (lf 756683911430455428) (lf 783720897659125804) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664843) (lf 819740902141902876) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003407855771) (lf 13557555274) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 9002839861568947552294) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 8053612596) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 6862972516317008347180) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 129757136912476) (lf 3244331) (lf 3244331))) (node (node (lf 10537361547) (lf 981902377450422358) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 864786794020339758) (lf 516143) (lf 516143)) (node (lf 68727060930605) (lf 972885281047347212) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473761) (lf 9003074066341757288518) (lf 3473761) (lf 3473761))) (node (node (lf 1319057) (lf 819734300642934800) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339913230) (lf 927847084676726848) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389599349) (lf 8707908119275567382548) (lf 8389599349) (lf 8389599349)) (lf 837759150552727568)))) (node (node (node (node (lf 1335435) (lf 774708756574732316) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 8855401004873196158992) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970954113218) (lf 1080983765390327898) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 15838576676) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997285959254020) (lf 94568939716652) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 7600842277067709333544) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 8560199070791429079082) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 8855274919476792344620) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040927463) (lf 8117396129536604045320) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 8560172056890246201400) (lf 3522875) (lf 3522875))) (node (node (lf 10537361549) (lf 123158389555296) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 1008908577555300404) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 990873288056274964) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 9003074085033454960744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 1008895937198424092) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 8855193845887406506012) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531287651154952212) (lf 801717705861644300) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 8389615723) (lf 1062957271447273508) (lf 8389615723) (lf 8389615723))) (node (node (lf 1140973575) (lf 1008901980485607470) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 819747499211669544) (lf 63225878470707) (lf 63225878470707)) (node (lf 1585337444088922144) (lf 76974940848136) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3440913) (lf 111063828348996) (lf 3440913) (lf 3440913))) (node (node (lf 10134659209) (lf 927848738507571264) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 981879285088993324) (lf 1531963) (lf 1531963)) (node (lf 132506789404841) (lf 8707908112678497615880) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293515) (lf 8117459212916736180292) (lf 3293515) (lf 3293515))) (node (node (lf 221207) (lf 6715371526736136437776) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1080981565829988404) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 134150351650836) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 878304193193394216) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237606) (lf 8855220867485170778140) (lf 127555698237606) (lf 127555698237606)) (node (lf 15101272279) (lf 108858027065380) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 93469628776486) (lf 1056891) (lf 1056891))) (node (node (lf 1224988445433233416) (lf 117660831105076) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 963862687287787560) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925351) (lf 801715503818375176) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 127556905664586) (lf 3260709) (lf 3260709))) (node (node (lf 828750302433935496) (lf 107215269625920) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953542813) (lf 8855256906177794457646) (lf 12953542813) (lf 12953542813)) (node (lf 15906726091) (lf 115458116829196) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599))) (node (node (lf 1826959) (lf 774698308798349328) (lf 1826959) (lf 1826959)) (node (lf 13624713357) (lf 8855401025763917086774) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 972886381095862292) (lf 16443662515) (lf 16443662515)) (lf 13087211555))) (node (node (node (lf 5033517067) (lf 819749701120606252) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 8265123215508996046876) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 9003001991155533185062) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 13087244340) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 783720901215895596) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315693605) (lf 8560054936911655288840) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 927837188803641390) (lf 1564847) (lf 1564847)) (node (lf 13429788191944845590572) (lf 8560181039900245147660) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162467) (lf 9003056054142271029322) (lf 3162467) (lf 3162467))) (node (node (lf 15101075617) (lf 1008885487811067920) (lf 15101075617) (lf 15101075617)) (node (lf 13893165199) (lf 8265123235300205346880) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 801731996492808228) (lf 8121131061) (lf 8121131061)) (lf 927831143100301328))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891930814890000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 819734305072136208) (lf 417827) (lf 417827)) (node (lf 1695889) (lf 1008911877701107776) (lf 1695889) (lf 1695889)) (node (lf 16443654372) (lf 1098969576328445988) (lf 16443654372) (lf 16443654372))) (node (node (lf 13624270987) (lf 878307491996762156) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 6715389554328785485864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332555816989) (lf 16376127604) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 108863060230186) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 927841589735833654) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 927836086473228332) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443580645) (lf 115457848393736) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 972886383109128242) (lf 3195187) (lf 3195187))) (node (node (lf 1286173) (lf 1008926176385433690) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320480) (lf 1080959576134516782) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175177901) (lf 1098997065730392076) (lf 16175177901) (lf 16175177901)) (node (lf 3309933) (lf 8560280157574954451026) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 1008885489690476560) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241804357) (lf 630578720997998600) (lf 6241804357) (lf 6241804357)) (node (lf 66528440393785) (lf 1044932977064558628) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11610988683) (lf 819750800632234030) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 864783491727261736) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 134152364916786) (lf 3162371) (lf 3162371))) (node (node (lf 3691175943) (lf 981886984287633466) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136297) (lf 8855301941074556616748) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911015) (lf 8707745983091911983112) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 8707773031077955321912) (lf 3473729) (lf 3473729))) (node (node (lf 10805813389) (lf 10939760760) (lf 10805813389) (lf 10805813389)) (node (lf 1035945575865442498) (lf 963875879145439284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 93468420816916) (lf 16040943823) (lf 16040943823)) (lf 3473785))) (node (node (node (lf 882786900221427845) (lf 107212853674012) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 6715389547731715719196) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441748167) (lf 1044912086343999500) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 990907372917112868) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 107214061666350) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 837761897721184296) (lf 133602945163411) (lf 133602945163411)) (node (lf 141302345441441) (lf 8117197971152999383048) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375389) (lf 129755526299716) (lf 3375389) (lf 3375389))) (node (node (lf 14564139159) (lf 1008911876090232867) (lf 14564139159) (lf 14564139159)) (node (lf 12550824091) (lf 1080958476891324460) (lf 12550824091) (lf 12550824091)) (node (lf 128108541542568) (lf 9395535884) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457359) (lf 8560199085085080240196) (lf 3457359) (lf 3457359))) (node (node (lf 1319067) (lf 756683910288834576) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 119855089664052) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 7231952420594004721684) (lf 17248952557) (lf 17248952557)) (lf 3506559))) (node (node (node (lf 1140924423) (lf 1008913530189774888) (lf 1140924423) (lf 1140924423)) (node (lf 1400875) (lf 864776894657495068) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 12819185706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 127554489745446) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 123151745310772) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 1008898683561574440) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 990866690986508296) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 129756465823826) (lf 3227943) (lf 3227943))) (node (node (lf 972878685320413320) (lf 1008919577168183374) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12886425756) (lf 8855274920576303972398) (lf 12886425756) (lf 12886425756)) (node (lf 16846250155) (lf 134149814779916) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 9002956972751445442630) (lf 3490139) (lf 3490139))) (node (node (lf 4362346513) (lf 7600842263873569800208) (lf 4362346513) (lf 4362346513)) (node (lf 1810573) (lf 8265006138411358617658) (lf 1810573) (lf 1810573)) (node (lf 16309182643) (lf 8560235087493820203028) (lf 16309182643) (lf 16309182643)) (lf 878294295977984016)))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 8265006115321614434320) (lf 29140078370853) (lf 29140078370853)) (node (lf 1974417) (lf 105561438748736) (lf 1974417) (lf 1974417)) (node (lf 2007268) (lf 13153894436) (lf 2007268) (lf 2007268))) (node (node (lf 7453250302387237781643) (lf 963877534184423468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7895981175048344272936) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389402717) (lf 990893079467360312) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 127554758180906) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 94566053478444) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 8560280139982768406578) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875818004) (lf 119857707188314) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 864791188308672564) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 747678904554389524) (lf 7584211051) (lf 7584211051)) (node (lf 3408241) (lf 1062970472834891868) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 6420223628153316507676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5570600981) (lf 909801897895477256) (lf 5570600981) (lf 5570600981)) (node (lf 113643749955258445950943288) (lf 1044936275599491108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537279629) (lf 864786796906020910) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260774) (lf 1080956277062271016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827031) (lf 990907373118521426) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 115461069619256) (lf 3350935) (lf 3350935))) (node (node (lf 1499287) (lf 1080966176089964602) (lf 1499287) (lf 1499287)) (node (lf 66524816023593) (lf 8265069181109560524844) (lf 66524816023593) (lf 66524816023593)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 1062968271664152632) (lf 3375433) (lf 3375433))) (node (node (lf 14832345237) (lf 6420169578360718196752) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 105561169854516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 108861583835156) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 878296496611885096) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 8264916049926136627228) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311441649815) (lf 882786897200971796) (lf 119311441649815) (lf 119311441649815)) (node (lf 1130536563082215610) (lf 129756868476964) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13892706443) (lf 102265520603188) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 8265006128515753967656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942187) (lf 81372987424776) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 120959567364166) (lf 3522845) (lf 3522845))) (node (node (lf 12416360585) (lf 1080969474624847936) (lf 12416360585) (lf 12416360585)) (node (lf 16845856923) (lf 864786790262145070) (lf 16845856923) (lf 16845856923)) (node (lf 7449976939) (lf 8560036924712169029644) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 9002956971651933814852) (lf 3375445) (lf 3375445))) (node (node (lf 1269911) (lf 6715389541134645952528) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 131949449314356) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 8560117993903508357140) (lf 7852679219) (lf 7852679219)) (lf 10939293748))) (node (node (node (lf 9731907717) (lf 92369916493864) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 85769960456220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510733439131) (lf 13154902084) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 972878685722312742) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715085) (lf 131948912074804) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 92367299215400) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603)) (node (lf 3457321) (lf 15839461484) (lf 3457321) (lf 3457321))) (node (node (lf 6107144219) (lf 113262784872526) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8043645202929371578414) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 8707691942095406694412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 9003002008747719229510) (lf 3375457) (lf 3375457))) (node (node (lf 10805813393) (lf 8855220860888101011472) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 7896134310629814681664) (lf 1695823) (lf 1695823)) (node (lf 66528306159669) (lf 1098997066267262996) (lf 66528306159669) (lf 66528306159669)) (lf 107212047810576)))) (node (node (node (node (lf 1335431) (lf 107212048400400) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7896134284241535614992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222074355730) (lf 113258020143182) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1769508) (lf 7986798647) (lf 7986798647))) (node (node (lf 24740957921293) (lf 1008913530458210348) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 774711503206318120) (lf 15906218155) (lf 15906218155)) (node (lf 12839492374438441861148) (lf 909834883244310596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034753) (lf 7305793452179133595690) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946329093) (lf 107214598504502) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 7748515317645549535288) (lf 3391803) (lf 3391803))) (node (node (lf 86322065875085) (lf 123156242038880) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 100063611633716) (lf 1614019) (lf 1614019)) (node (lf 7449960527) (lf 891794094777729044) (lf 7449960527) (lf 7449960527)) (node (lf 3506545) (lf 1099008065946943596) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630683653) (lf 963859940924637212) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 7852498965) (lf 860280996711710732) (lf 7852498965) (lf 7852498965)) (node (lf 13872528070710125199416) (lf 945863679390810148) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11611119757) (lf 981891932828155950) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348640) (lf 5460866824533992112136) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326221) (lf 129754720993336) (lf 3326221) (lf 3326221))) (node (node (lf 12282159239) (lf 102265521143866) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 8855401020266358947884) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642281) (lf 1098997065461956616) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 9003056044246666379320) (lf 3162443) (lf 3162443))) (node (node (lf 270359) (lf 6346436645261274316816) (lf 270359) (lf 270359)) (node (lf 7046995977) (lf 1080977167783411764) (lf 7046995977) (lf 7046995977)) (node (lf 1657386792662171752) (lf 120956211920916) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 107213658423336) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 7084333436405832597532) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571222) (lf 778276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619420) (lf 1062977062656868388) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7600842263877932630150) (lf 113260637044788) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 8855364989270316662824) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 115462277578826) (lf 3522847) (lf 3522847))) (node (node (lf 14563942537) (lf 105561169879104) (lf 14563942537) (lf 14563942537)) (node (lf 138001260044443) (lf 95665833541678) (lf 138001260044443) (lf 138001260044443)) (node (lf 7181262891) (lf 107761535320076) (lf 7181262891) (lf 7181262891)) (node (lf 3539285) (lf 8560280149878373056580) (lf 3539285) (lf 3539285))) (node (node (lf 1237135) (lf 8043555114444149587984) (lf 1237135) (lf 1237135)) (node (lf 1941707) (lf 8855301946572114755638) (lf 1941707) (lf 1941707)) (node (lf 16577896691) (lf 8117450179329202356244) (lf 16577896691) (lf 16577896691)) (lf 117658683621443))) (node (node (node (lf 1138699) (lf 94561490010147) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 8265006121918684200988) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956933029675210) (lf 14094426194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 8560172046994641551398) (lf 2105535) (lf 2105535))) (node (node (lf 3422724115) (lf 8321925155) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 7084333445201925619756) (lf 65424767508519) (lf 65424767508519)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 134155183489116) (lf 3309867) (lf 3309867))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 864786794288775214) (lf 1581247) (lf 1581247)) (node (lf 68726792429613) (lf 8560172032700990390284) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490145) (lf 8117513259410799607882) (lf 3490145) (lf 3490145))) (node (node (lf 1581217) (lf 837748699420852240) (lf 1581217) (lf 1581217)) (node (lf 13893198023) (lf 8265105220901695832128) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 9003056024455457079316) (lf 68727597867061) (lf 68727597867061)) (lf 878304191582781456)))) (node (node (node (node (lf 1597579) (lf 878296495806578716) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 963849493148254224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 1080987063925211232) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 16375513124) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997286160605188) (lf 107213927415852) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11142328850567594852366) (lf 8264925063722461151272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101304989) (lf 1062957271447494724) (lf 15101304989) (lf 15101304989)) (node (lf 17248952545) (lf 9003001993354556440618) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 7600923344060025405484) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 131952335061104) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 1080966172666970164) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 1044916484390027284) (lf 16175194347) (lf 16175194347)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 1008913529384468508) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 756690507358601244) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098986069003108388) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 1008913530592428078) (lf 3154255887) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 819747499480105000) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101305049) (lf 6789032397843495747592) (lf 15101305049) (lf 15101305049)) (node (lf 3457297) (lf 115461874925636) (lf 3457297) (lf 3457297))) (node (node (lf 12416376981) (lf 963875884313002048) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 8855446056262632734764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 132506789388457) (lf 9003056017858387312648) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342667) (lf 8560181070686570725444) (lf 3342667) (lf 3342667))) (node (node (lf 221199) (lf 6862945479326081286160) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 117655797940276) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507192107241) (lf 7231925398996240449556) (lf 132507192107241) (lf 132507192107241)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 864783498371137576) (lf 13355901063) (lf 13355901063)) (node (lf 127554691580040) (lf 783712105122873372) (lf 127554691580040) (lf 127554691580040)) (node (lf 15034163414) (lf 115455096930340) (lf 15034163414) (lf 15034163414)) (node (lf 1056887) (lf 8560054953404329705510) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784716) (lf 119857706909748) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 8265123222106065813544) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990887) (lf 828737101985251336) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 134153975529546) (lf 3309861) (lf 3309861))) (node (node (lf 972865490509791368) (lf 963883580894396494) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550774941) (lf 819750797746552878) (lf 12550774941) (lf 12550774941)) (node (lf 15906726059) (lf 14496661516) (lf 15906726059) (lf 15906726059)) (node (lf 3473751) (lf 9003074065242245660740) (lf 3473751) (lf 3473751))) (node (node (lf 8191210140627507527822) (lf 774698309066784784) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 1008906380142968886) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 8117459186528457113620) (lf 16577880275) (lf 16577880275)) (lf 10939760707))) (node (node (node (lf 9597722763) (lf 878301994438541356) (lf 9597722763) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 981870488995971100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 8707908129171172032550) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 783720901484331052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 101164197019656) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 8560118010396182773810) (lf 3408175) (lf 3408175))) (node (node (lf 12550627467) (lf 117660831383638) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 927837189072076846) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314358828) (lf 9002902897670079692812) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309923) (lf 9003074068540780544074) (lf 3309923) (lf 3309923))) (node (node (lf 1335331) (lf 1080943082922737680) (lf 1335331) (lf 1335331)) (node (lf 16040714383) (lf 8855419045659984740416) (lf 16040714383) (lf 16040714383)) (node (lf 68727329300533) (lf 828753594659684388) (lf 68727329300533) (lf 68727329300533)) (lf 927848735286345744))))) (node (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 16175079631) (lf 1008911877969543232) (lf 16175079631) (lf 16175079631)) (node (lf 2007282) (lf 11408850980) (lf 2007282) (lf 2007282))) (node (node (lf 11476885643) (lf 927836092177694764) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 6862963506918730334248) (lf 1417261) (lf 1417261)) (node (lf 8389369947) (lf 16375513183) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 111062083518506) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 981884785264377910) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 963864884029063212) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241477) (lf 14496628744) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 9002902918560800620594) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 1080983768276009050) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526433) (lf 1080959576402952238) (lf 12953526433) (lf 12953526433)) (node (lf 15906676909) (lf 9003001976861882023948) (lf 15906676909) (lf 15906676909)) (node (lf 3342701) (lf 9003002015344788996178) (lf 3342701) (lf 3342701)))) (node (node (node (lf 872488965) (lf 878301993364799516) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 1080943083460100112) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852499027) (lf 12818907144) (lf 7852499027) (lf 7852499027)) (node (lf 70926621122617) (lf 882806686598234148) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 95117487743109) (lf 878301994572759086) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 927833887449972776) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 118760812568650) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 107764488110136) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 864785694508711980) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781959) (lf 9002893888271801679880) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 8117513249515194957880) (lf 3506497) (lf 3506497))) (node (node (lf 14832378013) (lf 13087244408) (lf 14832378013) (lf 14832378013)) (node (lf 963883583311200390) (lf 981890277923356724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 97866467393556) (lf 16040943791) (lf 16040943791)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 89620667662364) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 7084324429206577840156) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415315) (lf 1062926485121916940) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1098993765584617508) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 100059182432291) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 7600923341861002149928) (lf 133603213598867) (lf 133603213598867)) (node (lf 17248821409) (lf 8559919828922833928200) (lf 17248821409) (lf 17248821409)) (node (lf 3391773) (lf 134153572876356) (lf 3391773) (lf 3391773))) (node (node (lf 10805747849) (lf 1008911880586788928) (lf 10805747849) (lf 10805747849)) (node (lf 16845856947) (lf 94566322470956) (lf 16845856947) (lf 16845856947)) (node (lf 131957033582760) (lf 1044912086343516172) (lf 131957033582760) (lf 131957033582760)) (node (lf 3490127) (lf 972892981386952772) (lf 3490127) (lf 3490127))) (node (node (lf 1319063) (lf 756683910557270032) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1080987063388209204) (lf 14698537163) (lf 14698537163)) (node (lf 17248952553) (lf 7748461254658811691028) (lf 17248952553) (lf 17248952553)) (lf 3539327))) (node (node (node (lf 2751602697) (lf 1080956280485314600) (lf 2751602697) (lf 2751602697)) (node (lf 32438747504683) (lf 927827290380206108) (lf 32438747504683) (lf 32438747504683)) (node (lf 104576584825608357357895706) (lf 12819251250) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007679) (lf 134151559610406) (lf 1007679) (lf 1007679))) (node (node (lf 9731956873) (lf 123158389325876) (lf 9731956873) (lf 9731956873)) (node (lf 11363716797751741530148) (lf 1008898683830009896) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1925283) (lf 1044909887320260616) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 1269787) (lf 1269787)) (node (lf 105565599924380) (lf 837765196256067630) (lf 105565599924380) (lf 105565599924380)) (node (lf 15772246187) (lf 8560090967907697573900) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 1044953874094161990) (lf 3539291) (lf 3539291))) (node (node (lf 6509830161) (lf 7895990169053459496976) (lf 6509830161) (lf 6509830161)) (node (lf 1941645) (lf 864793391090106426) (lf 1941645) (lf 1941645)) (node (lf 9224480056519836713138) (lf 9002956945263654748180) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774708755769425936)))) (node (node (node (node (lf 1597573) (lf 89619862323216) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 8855301925681393827856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131956429406352) (lf 8265105228598277226574) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023543) (lf 13288128548) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 981879287706239020) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 8264916056523206393896) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510321693) (lf 1098983324787834936) (lf 6510321693) (lf 6510321693)) (node (lf 8658067521) (lf 129753781469226) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139004465171) (lf 1080963977066709046) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 94566321913900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099008067021611204) (lf 134149546344456) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3506487) (lf 9003001997752602951730) (lf 3506487) (lf 3506487))) (node (node (lf 10478164982626875817996) (lf 119859854671962) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 581699) (lf 927841584031383604) (lf 581699) (lf 581699)) (node (lf 7584211047) (lf 9932406804) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 1098999269853921372) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 756690502795198492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852417045) (lf 990866691188293640) (lf 7852417045) (lf 7852417045)) (node (lf 13872528070710259515448) (lf 1062950674377408548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11611021453) (lf 878307492130979886) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260750) (lf 92367030222888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827023) (lf 120960775348316) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 14497022008) (lf 3178765) (lf 3178765))) (node (node (lf 1761431) (lf 1080971125435793466) (lf 1761431) (lf 1761431)) (node (lf 11511308769138242388008) (lf 8855364991469339918380) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66528037642343) (lf 8117477194329896861704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424585) (lf 8560280143281303289912) (lf 3424585) (lf 3424585))) (node (node (lf 14832345229) (lf 702640710196887568) (lf 14832345229) (lf 14832345229)) (node (lf 7047012421) (lf 105561438289972) (lf 7047012421) (lf 7047012421)) (node (lf 8855513644349823500462) (lf 111060607123476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 92362466721827) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786378424328) (lf 8855211860285916020764) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135804116164807) (lf 909808494965243924) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 134154915053604) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745222791) (lf 107214866432052) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 8855301938875533361192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106994141370981130044981282) (lf 6567707497755597504520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 127556637229126) (lf 3359007) (lf 3359007))) (node (node (lf 14563844233) (lf 1080971125838446656) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 1008901980485484590) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255283307) (lf 93467883945996) (lf 8255283307) (lf 8255283307)) (node (lf 3391829) (lf 990910678431400004) (lf 3391829) (lf 3391829))) (node (node (lf 1269903) (lf 7084324422609508073488) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 131949717749812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 9002839851673342902292) (lf 7986896979) (lf 7986896979)) (lf 102265520676922))) (node (node (node (lf 11342520453) (lf 107213659013160) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 85770228891676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855819) (lf 13154115652) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 8117396146029278461990) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 131954482479156) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 783720896652492844) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506473) (lf 16376332404) (lf 3506473) (lf 3506473))) (node (node (lf 6107389979) (lf 113260637421646) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 8265006131814288850990) (lf 516155) (lf 516155)) (node (lf 68726792478765) (lf 9002839847275296391180) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408225) (lf 8707908146763358076998) (lf 3408225) (lf 3408225))) (node (node (lf 12953329821) (lf 783705508053106704) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566579) (lf 8560280123490093989908) (lf 8389566579) (lf 8389566579)) (lf 819744752043212816)))) (node (node (node (node (lf 1597575) (lf 756694358065217564) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 8855364976076177129488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410953375891) (lf 1080981566367072342) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 14764703780) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 1080958479508570156) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218125) (lf 783718697629237288) (lf 15906218125) (lf 15906218125)) (node (lf 15101305051) (lf 945863680263340100) (lf 15101305051) (lf 15101305051)) (node (lf 8657969249) (lf 8560172049193664806954) (lf 8657969249) (lf 8657969249))) (node (node (lf 3557007381) (lf 107214598537270) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 972885284000137272) (lf 3440955) (lf 3440955))) (node (node (lf 10537361557) (lf 123158389522528) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 100063880069172) (lf 1630403) (lf 1630403)) (node (lf 7449927759) (lf 945837291111481364) (lf 7449927759) (lf 7449927759)) (node (lf 3539313) (lf 8707908158857985982556) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630814725) (lf 981874339434151964) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852302357) (lf 12818939916) (lf 7852302357) (lf 7852302357)) (node (lf 2056315) (lf 118760409694244) (lf 2056315) (lf 2056315))) (node (node (lf 6346382602072256233604) (lf 1008901980485435427) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439284441139) (lf 8264961092519480180776) (lf 32439284441139) (lf 32439284441139)) (node (lf 12987084341976450695200) (lf 630578717038575624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 134152767569976) (lf 3375377) (lf 3375377))) (node (node (lf 14429642887) (lf 107214866972730) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 8265123224305089069100) (lf 12953526441) (lf 12953526441)) (node (lf 7584161833) (lf 8560280116893024223240) (lf 7584161833) (lf 7584161833)) (node (lf 3244363) (lf 9003074058645175894072) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 6420223621556246741008) (lf 270351) (lf 270351)) (node (lf 180326886850568) (lf 113257751363636) (lf 180326886850568) (lf 180326886850568)) (node (lf 1657395039200723052) (lf 127553281785876) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 819747502097350696) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 7600842270470639566876) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798002144061472918) (lf 105015708942372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227553884) (lf 1099005860212703268) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1187857) (lf 113262784528436) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 927833890268758056) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876163) (lf 747672307484622856) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 14497169482) (lf 3178789) (lf 3178789))) (node (node (lf 14564139169) (lf 107215269593152) (lf 14564139169) (lf 14564139169)) (node (lf 9224227823600260169882) (lf 7084369475098456277038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235)) (node (lf 3359063) (lf 9003002007648207601732) (lf 3359063) (lf 3359063))) (node (node (lf 1564823) (lf 8264916043329066860560) (lf 1564823) (lf 1564823)) (node (lf 1663117) (lf 864791192066850870) (lf 1663117) (lf 1663117)) (node (lf 16846332147) (lf 8560172037099036901396) (lf 16846332147) (lf 16846332147)) (lf 123156241842243))) (node (node (node (lf 2885787659) (lf 94568939159596) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 8855301932278463594524) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191345281055680184474) (lf 1769663) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1044953871946678310) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 10939760692) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508503) (lf 7600842279266732589100) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 129757942218856) (lf 3326251) (lf 3326251))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 8265069182209072152622) (lf 1564859) (lf 1564859)) (node (lf 13429734148749317144620) (lf 9002893890470824935436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3514795) (lf 9002956974950468698186) (lf 3514795) (lf 3514795))) (node (node (lf 1843361) (lf 864770297587728400) (lf 1843361) (lf 1843361)) (node (lf 13893197967) (lf 8855401031261475225664) (lf 13893197967) (lf 13893197967)) (node (lf 8121131109) (lf 9003074038853966594068) (lf 8121131109) (lf 8121131109)) (lf 864780748316999696)))) (node (node (node (node (lf 1335443) (lf 783715955829489692) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 963849493416689680) (lf 100617059377319) (lf 100617059377319)) (node (lf 1089988771729391762) (lf 123153624793184) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 882803388063301668) (lf 16577781943) (lf 16577781943))) (node (node (lf 95117487743115) (lf 94568939749420) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 783718702461075496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123160135155868) (lf 909835982755938374) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248952513) (lf 101167015591986) (lf 17248952513) (lf 17248952513))) (node (node (lf 85771907383428) (lf 927848738104918074) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136309) (lf 7896071249239915102252) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638257863) (lf 972885280778911752) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 972886383511781432) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 131954482544752) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 102262634922036) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194343) (lf 1098959680723779604) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 1080953531236483100) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 756690507627036700) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426780905495) (lf 909804096918732812) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 118760543928356) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 95668451344430) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 7084387486198430908456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 141302345474265) (lf 7231754255613330292744) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 14497120324) (lf 3490065) (lf 3490065))) (node (node (lf 14563860629) (lf 963877535526600768) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957909018) (lf 1008900882584829996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131957033582820) (lf 666609713080860684) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 8707755023276515573828) (lf 3359055) (lf 3359055))) (node (node (lf 188431) (lf 7084306408210998558736) (lf 188431) (lf 188431)) (node (lf 12175328519692063694914) (lf 117656066375732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194349) (lf 7305712375291212873748) (lf 16175194349) (lf 16175194349)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 927848736896958504) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 783712105391308828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794139) (lf 14496292900) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 97867675353126) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784712) (lf 119859854393396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638464533) (lf 8855419032465845207080) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892547) (lf 882780298319003656) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 14497235026) (lf 3326245) (lf 3326245))) (node (node (lf 972878685320429716) (lf 963883583041880142) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953428125) (lf 7084387489496965791790) (lf 12953428125) (lf 12953428125)) (node (lf 16040943819) (lf 120955675049996) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 972892981521170502) (lf 3490135) (lf 3490135))) (node (node (lf 2214830097) (lf 783705503489703952) (lf 2214830097) (lf 2214830097)) (node (lf 1941701) (lf 1080963974181027894) (lf 1941701) (lf 1941701)) (node (lf 16577880243) (lf 9002902902068126203924) (lf 16577880243) (lf 16577880243)) (lf 734172510832263184))) (node (node (node (lf 10403029131) (lf 837764099630121004) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 1008892086760243228) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1810525) (lf 15570821224) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 9003056034351061729318) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 819749693805723692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 107761266884616) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 9002839868166017318962) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 117658683932758) (lf 14698111115) (lf 14698111115)) (node (lf 1441187619047669792) (lf 8855446057362144362542) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175177963) (lf 8560199054298754662412) (lf 16175177963) (lf 16175177963)) (node (lf 3342691) (lf 990910679370924114) (lf 3342691) (lf 3342691))) (node (node (lf 303139) (lf 79172890689552) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 981890279936835648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566517) (lf 882796790993436708) (lf 8389566517) (lf 8389566517)) (lf 963859940119330832))))) (node (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7896071233846752313360) (lf 1400995) (lf 1400995)) (node (lf 1974497) (lf 1080969471739166784) (lf 1974497) (lf 1974497)) (node (lf 16443654372) (lf 11945787428) (lf 16443654372) (lf 16443654372))) (node (node (lf 13624369291) (lf 927848737165393964) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 7084324435803647606824) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241869853) (lf 860288695843356722) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 14496907306) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 1008900880973856812) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443613413) (lf 120955406614536) (lf 16443613413) (lf 16443613413)) (node (lf 3522869) (lf 1044953872751984690) (lf 3522869) (lf 3522869))) (node (node (lf 51129237020685) (lf 1080983770423492698) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559289) (lf 95665834098734) (lf 17248559289) (lf 17248559289)) (node (lf 1080994218402152620) (lf 8707908114877520871436) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3285391) (lf 9003056058540317540434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 837759151358033948) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 79173159682064) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241804309) (lf 882810539452432392) (lf 6241804309) (lf 6241804309)) (node (lf 66528306077753) (lf 118759604289572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940485) (lf 837765199141748782) (lf 9731940485) (lf 9731940485)) (node (lf 131403384938639) (lf 963862685005807656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843423) (lf 990902975072010314) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))) (node (node (lf 1237139) (lf 1008908582051905594) (lf 1237139) (lf 1237139)) (node (lf 66524816023605) (lf 864785694777147436) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781927) (lf 972886380290555912) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9002956965054864048184) (lf 3522881) (lf 3522881))) (node (node (lf 10537312397) (lf 6198808649475800924176) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177349128326) (lf 1008911876090232884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055)) (lf 3539321))) (node (node (node (lf 2617434119) (lf 107212853706780) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999369) (lf 7600833263271384809500) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748119) (lf 81370236092436) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 120960775323684) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 100066497314868) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 7896071247040891846696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9445746397716005191840) (lf 9002641686692668473352) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 111063962566726) (lf 3473693) (lf 3473693))) (node (node (lf 12416458901) (lf 1008911876090257472) (lf 12416458901) (lf 12416458901)) (node (lf 12550758555) (lf 819750793317351470) (lf 12550758555) (lf 12550758555)) (node (lf 131957033566376) (lf 1062926485121433612) (lf 131957033566376) (lf 131957033566376)) (node (lf 3539279) (lf 8117513256112264724548) (lf 3539279) (lf 3539279))) (node (node (lf 1319055) (lf 6420241635954756255760) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 123153356161076) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837160) (lf 972878684514353172) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 89619861889040))) (node (node (node (lf 9731907719) (lf 1080971124227833896) (lf 9731907719) (lf 9731907719)) (node (lf 32438747488267) (lf 1008892084880834588) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510733439179) (lf 12819300408) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 9002812839971183280166) (lf 974959) (lf 974959))) (node (node (lf 88520417976457) (lf 131948911951907) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716797751741530132) (lf 1080956277599633448) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990851) (lf 1098953083654012936) (lf 1990851) (lf 1990851)) (node (lf 3375401) (lf 14765719644) (lf 3375401) (lf 3375401))) (node (node (lf 1946378259) (lf 1080977171206242382) (lf 1946378259) (lf 1946378259)) (node (lf 12483657884) (lf 837765196524503086) (lf 12483657884) (lf 12483657884)) (node (lf 9224444023324234301610) (lf 972878683977482252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277149) (lf 1098997069622706246) (lf 3277149) (lf 3277149))) (node (node (lf 6510092321) (lf 8043564121643404345360) (lf 6510092321) (lf 6510092321)) (node (lf 15906414733) (lf 981886981401952314) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 990910675210174484) (lf 2007157) (lf 2007157)) (lf 878296495001272336)))) (node (node (node (node (lf 1138823) (lf 107212048367632) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 864770301345923088) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728595) (lf 1008919574282502222) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 13556596772) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 981891932693938220) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351104630041640972) (lf 8855211866882985787432) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 68725987057693) (lf 891820491177246788) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 134151828045866) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946329107) (lf 1080971125167358006) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274567) (lf 972875385174114312) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 9003056040948131495986) (lf 3178809) (lf 3178809))) (node (node (lf 10478164980977407000588) (lf 1080987066810892384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 1008906378532012084) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 801722100888141844) (lf 7584211023) (lf 7584211023)) (node (lf 3457393) (lf 1062977069904658536) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 927831143905607708) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 6715371533333206204444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852499013) (lf 666609717040283660) (lf 7852499013) (lf 7852499013)) (node (lf 13872496543863466164280) (lf 1098979471933243428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95118293049477) (lf 963877534318641198) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 92367298658344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 1062970465587028060) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 120958627840056) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 102265521111098) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 927836089292013612) (lf 106115288719529) (lf 106115288719529)) (node (lf 66528037642341) (lf 8117513223126915891208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457353) (lf 8707854095871248138296) (lf 3457353) (lf 3457353))) (node (node (lf 8117288054694580748428) (lf 7084252365015470014480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294601) (lf 963883575726948404) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 115458653700116) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 92369915904040) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 774704905868115996) (lf 101716168335497) (lf 101716168335497)) (node (lf 9076798002144061571270) (lf 990873288258060308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 1044956066809085988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 105564055535668) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 864783495485456424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 972858892499451912) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 129755660517446) (lf 3473695) (lf 3473695))) (node (node (lf 14564139157) (lf 105561169854499) (lf 14564139157) (lf 14564139157)) (node (lf 138001260109995) (lf 1080959575597154350) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742795) (lf 97865930522636) (lf 7315742795) (lf 7315742795)) (node (lf 3424597) (lf 1044953873959944260) (lf 3424597) (lf 3424597))) (node (node (lf 1564827) (lf 7600833256674315042832) (lf 1564827) (lf 1564827)) (node (lf 1663173) (lf 8322482228) (lf 1663173) (lf 1663173)) (node (lf 7986896947) (lf 7748515297854340235284) (lf 7986896947) (lf 7986896947)) (lf 105564055560256))) (node (node (node (lf 11342585993) (lf 783720896249823267) (lf 11342585993) (lf 11342585993)) (node (lf 102816082665643) (lf 7084369465202851627036) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410684874907) (lf 13289119814) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 8560118003799113007142) (lf 2105591) (lf 2105591))) (node (node (lf 720655664502898824) (lf 8053489699) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 6715398563727063498796) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 127558113624156) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 113262784905294) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 8855301942174068244526) (lf 516151) (lf 516151)) (node (lf 68727060930661) (lf 7305793435686459179020) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440993) (lf 9003056051943247773766) (lf 3440993) (lf 3440993))) (node (node (lf 15100813469) (lf 783705508321542160) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 927847084408291392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 9003001981259928535060) (lf 68727329415221) (lf 68727329415221)) (lf 878301992559493136)))) (node (node (node (node (lf 1204363) (lf 878294296783290396) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 927820696129224720) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 1008926171620704346) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 15570108452) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652997286160605194) (lf 1080971124496269356) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129753983303820) (lf 7084333443002902364200) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709890977949) (lf 118760409915460) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 8560181056392919564330) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931262867980292) (lf 864793393975787578) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 819749698234925100) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 972878683709046792) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8117450199120411656248) (lf 3506491) (lf 3506491))) (node (node (lf 121506572230805) (lf 123156242071648) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 864793387331960884) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 118757188206612) (lf 7449927727) (lf 7449927727)) (node (lf 3277173) (lf 9003056064037875679324) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9463472261) (lf 981891931620196380) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8264898035527627112476) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531287651155066900) (lf 9396019212) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8389615731) (lf 1044942872669356068) (lf 8389615731) (lf 8389615731))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 32439150206995) (lf 8855256902879259574312) (lf 32439150206995) (lf 32439150206995)) (node (lf 12987084341976450695200) (lf 6124949611188743929864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408145) (lf 108864805060676) (lf 3408145) (lf 3408145))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897448) (lf 8855419034664868462636) (lf 105565532897448) (lf 105565532897448)) (node (lf 8121032745) (lf 9003001974662858768392) (lf 8121032745) (lf 8121032745)) (node (lf 3260747) (lf 972886384317087812) (lf 3260747) (lf 3260747))) (node (node (lf 778273) (lf 756683905725431824) (lf 778273) (lf 778273)) (node (lf 180326886834184) (lf 113258019799092) (lf 180326886834184) (lf 180326886834184)) (node (lf 1657395039200723048) (lf 129752305074196) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 837761900606865448) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513416) (lf 8264925057125391384604) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798001593970114710) (lf 107758515421220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900700) (lf 1099008059235991588) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10035172900632860393480) (lf 117658683621428) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 8855401018067335692328) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876131) (lf 9127100424) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 120959835799626) (lf 3227941) (lf 3227941))) (node (node (lf 14564139145) (lf 105564056027200) (lf 14564139145) (lf 14564139145)) (node (lf 12953542829) (lf 8264961095818015064110) (lf 12953542829) (lf 12953542829)) (node (lf 16846266603) (lf 111060070252556) (lf 16846266603) (lf 16846266603)) (node (lf 3408215) (lf 8707908145663846449220) (lf 3408215) (lf 3408215))) (node (node (lf 1564815) (lf 8855211853688846254096) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 864791192335286326) (lf 14832722117) (lf 14832722117)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547)) (lf 131952334995523))) (node (node (node (lf 5033271307) (lf 94562496708652) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 864776898415689756) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956933029675162) (lf 1827032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 8560280133385698639910) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 8322048052) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 8264925065921484406828) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 7305676339897124077576) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 134155988795496) (lf 3391789) (lf 3391789))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 8855364992568851546158) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314407980) (lf 972886380558991372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539297) (lf 9003002010946742485066) (lf 3539297) (lf 3539297))) (node (node (lf 12953329809) (lf 927820693310439440) (lf 12953329809) (lf 12953329809)) (node (lf 16040714439) (lf 963875881427320896) (lf 16040714439) (lf 16040714439)) (node (lf 66528306044981) (lf 11140382756) (lf 66528306044981) (lf 66528306044981)) (lf 878307490117713936)))) (node (node (node (node (lf 1597587) (lf 89620667072540) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 8855446040869469945872) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970752647314) (lf 131949717815408) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 891810587452260388) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 107213927448620) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 819747494782468136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794719) (lf 118760543928383) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 14496972850) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 963872585778118714) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 8043645201829859950636) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257831) (lf 8117450172732132589576) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 8117459206319666413624) (lf 3408193) (lf 3408193))) (node (node (lf 10805813397) (lf 131952335093872) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 102262903357492) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 91269397528596) (lf 16175194319) (lf 16175194319)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 6420241642551826022428) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672278) (lf 118756651819020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 1044943972181000228) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301985295) (lf 107214061633582) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 8264979106917989695528) (lf 102816619585683) (lf 102816619585683)) (node (lf 17248821465) (lf 7305541231908302716936) (lf 17248821465) (lf 17248821465)) (node (lf 3522833) (lf 120959433146436) (lf 3522833) (lf 3522833))) (node (node (lf 12416376969) (lf 981890282822516800) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957843482) (lf 1008900882853265452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1080992019110461608) (lf 81373255860236) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408207) (lf 9002902928456405270596) (lf 3408207) (lf 3408207))) (node (node (lf 778255) (lf 8264898028930557345808) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 1008926169741606964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194345) (lf 972875385979420692) (lf 16175194345) (lf 16175194345)) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 963862690173468712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 819740897712701468) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133398278219) (lf 120952655151140) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 101166210285606) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971768328) (lf 123151745187875) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864357) (lf 981877085797302312) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892515) (lf 891787497707962376) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 120960372670546) (lf 3162407) (lf 3162407))) (node (node (lf 972878684649324680) (lf 981897979403911246) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105565599924380) (lf 7600896323561772761134) (lf 105565599924380) (lf 105565599924380)) (node (lf 16040943787) (lf 127552744914956) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8117513257211776352326) (lf 3359067) (lf 3359067))) (node (node (lf 4362346525) (lf 6862972500923845558288) (lf 4362346525) (lf 4362346525)) (node (lf 1613965) (lf 100063880609846) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 972892978165727252) (lf 16846315731) (lf 16846315731)) (lf 878287698908119056))) (node (node (node (lf 11476770955) (lf 878304193461829676) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 1080949680529866780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510321755) (lf 15839256684) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 101166478721066) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 837764092583641132) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 8560172053591711318066) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 117660831416406) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320504) (lf 1008901982096457774) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906726061) (lf 990910674673303564) (lf 15906726061) (lf 15906726061)) (node (lf 3178861) (lf 1044953874899468370) (lf 3178861) (lf 3178861))) (node (node (lf 319523) (lf 79173159125008) (lf 319523) (lf 319523)) (node (lf 1843407) (lf 981890280205271104) (lf 1843407) (lf 1843407)) (node (lf 112434676557187077582389300) (lf 118758396182564) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p30966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1df43c3871e0f0a1dec38f077942ce24f84b48963127c25844b3893e12ca84ec1e721390e761c9839c871307e41c45059840a4162820c4ab208141761cc905ca16307948144f9b8d323e6a81ec55320793fb627c8fec9fe3014c7f84fdb84123f6a802c36d20093f461bc8fd0a0c714147dc42ab86f20aaa158c37905610ff625683fc84f7081c13d427f840e09fa13ec20704f911ce2548472879b0e5c1e64fa584123e92187c377061d0c4e1bb8312862b0ddc18a4419873210621aac37506a908be102822e845708141154231840a08c2140c20705013e8e0408fa2858f082416342cb84120b2a210c3990841106e1cc841a8453081411443a9872a0ea222bc4ab08ad1156255845488a712ac229430d86ee0c32188c3770621182e064860a859f082416742c984120b22166c20905990a0e103828287570e541d543a7872a0e9a1d1c39507450e961ca83a4883f0e6420f444f8956113a228c4ab08a1131e25384c688f712a423d4477895211da23ac4a908e911e62548478a097081c82544eb89d6418a7ebc4ab1fad3ffe1048ffe9fbf0ddc7ef457b840a15ea857c5030c0542b602a822c855b08a41178523055942ae0ca81daa153136c30146e98f421ba23aec7750eb91c2e3d0870aa14f2f2c852c5a10b8d1b9e81086e6a1470154850822c854f1a0c15381daa14303340648020a13f137400a822ca13b127c34c84b4a137426c21684291ba1426e6ef84351e8910761cc841ca1331234842509786f203147e8509582d2062a849c42d1e8d424621a842d1e91423e0be80c103b5423634884a3210610443af87610f7a1ec43b58757096a06cc21f508b8d221234844d073210f07843bb818b0d971ca4365508583ce419a841c16d0c7e1044231508183e2056225cc49f09710e7601d839ca0ff147c2a14f4f9e9e37a42188f88a0fb16742cd84eca0f70ddc095830ca0f305bc010507783c2123424f8691096a18a483ac76f0f3f1e843cf5073893e078424684b4a0e32fd42088bfaa0df147c29f506d9bde3d542158f84883b178c20e506b89563ea482c861b08a941a67628db908563b9220ec1070839419e24f8699096a41968058382a0c7137400a822ea0c3070c0e58158a0bf154403a84cd04d61df437ac71b0de9417607e841ea0b7415c82cc051045d415e29385230d050af610182bca0ab07a40ac5053873203f420e505187321072827c1f102c1413609583129f830e5428e83a68df3081428f822a8d573f0437c45cf81760a7217bc5150b9e0bdc266821b0d561df2825c56501120a02824c6870be6194a157c379055d411e15590458b5216942764f65840201d41364f379eca3d3c1d88f369ecb0ecc1d78f6487131a7c1c450438d12194a820c12d08a540fe0e181cb02b540f6100807904d940ee0e181cb02c11b063b486c0a073141c3014d2f9a5e34dc2148d1ea06f136426d864a9f5314a47d45035822a062a819c4a30e7a1d0c3de87910d6a1d6c06d81b3088140c62c8837101760a6a817c7af0f621e2a816c5910ae216d2815c68d070140a624f8695096d409e27c8551040201d47f6826b0dde1b527adc07904d51c063d4870082c7058c27e84f91eb5058e71c84f51c75057e0af81c502c50bee1b782fa9f370dac7cd42c380423ebc1618310a04b12ac7d89023804205bc0ed50218f7a1be280fc76d203b1ec4362501b83e640660968160a02f16dc80acfc10e7908b6102822c9f5308147d4501386e60e22808c16b08c9403e2c885b6a01b164410c829ca0171c943b9c7750ee5402601e80f70041401e09581f306620582802c63f02da0cf2801c3750c8e166c341500189520dd432486829fff178c08382ca9ffb03140fb80ee9fdf13347f785789ff713cc1094ff981d201c27fbc7810dad3fd612282109fe7193c2bc4ff189aa133c1d34fef8efe1ea43bc4fed83fa00b414682149fd7153c2ba4fe98aa20a2c2ba4fe783e605727f2c1e902b93f8e05a8193033a076a7f0c34703b51e063cc878081cf068c07380b49fbf187c09b83108e671ccc3d486d49fbb051409c81da9fb7178432482cc9fb313f417182149faf187c09b84529fab1ccc3d486ac9fa7071c0e282af0cf60c4a7e8c5a1055d3f3e03f80b48af7147c128830500b208ba2bbc57b099215da7e6c1471f9704ec0ed4fc98a9e15e27e3c4ed0b5a175434140f781f203dc0ed4fc586f20ab27cfc4ad0b560ff2372c2091f3d1aae35586e49f8719ac2db87bb1f831ef43c44fbf8f521cca377c7a90ddd3ef609681da8d531aa43794fbb8af21eae39987a90efd1ce634485b68dc31eac37042a986f20aa2354c6a90e711b7e3d486de9f730e4c1ce46f18f321bc27dbc0fd02393ed606f8fb38ee21aee3c886ba9f6304c409a80209f5f04cc09780209f5b04a409380209f5702ec06e4fa980ba08ba7d3c7110f7a1eb21c1c36b07053e9607d82ca8c1719cc33882710559181630584d30c092ae67d2832706320c9455c4fa59f4a2f5418d8ace9f4b0c741948ab29d1b35341468e8c9c0b350c70c828b1c093e8e10282a104f53e861468d629f3f03ec2ec82ca9f3b07a409581609a7b10bc2118f269a4f0eb41d98d26842307f41084cb580aa01640ed4cb3807a0472013c027196600940148d3c9967009c664802d1965009e013802b006232d27cdc1e70701) (ReplayFast.packedGroup 6 0x8b2124c78b178e2f3c3458249155a44344fe81e508022ed403280bd01ba1aec3b89111891642ca887d0b9216544362058248a1e7147c11650c5a1de0e0a3c5c4070493092487986a1218a43cc5e382490d0a2f2c556835d06b22f3c5858b9d0ae218f429a85b30f161e5c2458654a21705d423c51098b1e0fba883c06501b943ce1248685155a1a7c5d5840907fe27f45da81e300ca43ca882c16b091218ec232510389f20a347f690e79fee15e25ddc1e121cd09265e58aad179e43145dd8bc7049244065d590f583ce43a62459066a14f2f3c3448b0b06c215c432485b508f2163c8535083a1d20fba124caad17962f3c12490c517762f1c344835d06b22c2c5ce85710c7a09345a885350b661e4c3c4878b0d7a1c443cb865508fa12045e08175210627f40f2806501ba037c0dd8287067d420e0f680ab1ffa06bc0a59012849b18f43dd859104ca1e248108711049a0a6a5ddc68903de126c87a84c7175610241ff835d13fa2ed4585858f0a6a15c42d887930e8a11648418bbaa18b2f2c5e7868914d644045e3848f03c242cc83390f9175615c48628b0aa20329ac5e58bcf0d122ab420489fd0a6a01940ee83ff21be2ed435e858f0f2616da87fc157202543f61e285b982fe192423c45b38b7219742d950fb83be43da87cc76d0ee21e5c3c786550cc616d287bc697070543d6204840707fe27f45e58bb500ca078c34b90f3817a0e0c878c0dd21df1af439250ed818a3f12875c699070543a61dc83e8a1cf42c480f818ca1cb031486850e382be04ac19b50cd817a0fba861c5030a8543063c785b6a14f0f145da508387fe101c5da8bcb017a41962c7901587420fc23cac7270f29396686a84b8849309245e78e5909162f1a72cc24908fa420c5e78aad03de131c22c8bbb080e10241ff8bcb13fa2ed434485350b1e02f41d085b7202a0fc2124cbcf04922eac34690831cb227f40f183830e4a1dcc866849b1c2939665e7824917561a342048bc703ce41948594b9387420ed2126c1bb067d09265e790c1178e1a2c8418359173a18f40f48aad20260c5c1988b931cb227f403281e521661dbc3b686e90f2e09241268655043214ac29a8569214e2d4272cd08303d2404c198835906ba438c8618e58a1c706b470a4e5997262e745858aad1ffa03bc5a880c30182099410c822904f6396286ec04f00e1420e5e78a6b092229ac5e7908317561a340ef90dca1c305ac31d841108c5437e06e80bd07fe2ed286ec3830e4a1dcc85990c1178d436e20980dd16a202dc05e826f1f8a16ac5da50d98a6a43262c785b6a107432484150d7a16643563b98792a1a71cf435a50d18b423f12867c5ab1f8943368598bc6a19329ac5e784912191432e2cc829ca193384c0a78e151b1a181470d843507b6382a863c5050a3a150a862c76d0f2e40743b5871106ae2e740b4863d067e063432a8263011a15a414b509ba13641a2860d0c11c29430e0ab8e12a18312ec709505b81ba416c2db50bf8d761b1a85ec63b08c540be8178654a177074c0b050b98caa42de3cb876ca16b42c4851cfb301b9423e11f8e1687130dcc1c446f5815606ba368c6f50da142360f69012809f013402781da8d9f000c367508383e6404a7dacfb5216141ae0e0877aa0bf036c2da905b8d7e1e52826c0bd01b9411e70584fb1c3540b6345848f216540ae2148da8a04f1e3c2da50118b420aaa7fdc7190eed3fe608385e305993fce002801102393f8e32984f50ca90a9e1bc82a69fb300f47f14fd38402417a161c37705850ab610282ac9eb7183c84647c586ee413217bc1ff05ed1f0e1bc90468f83081482d47bf840a428a3dec20520d512d634884b48f771a2481647b189ea3fca3d7c4a9211d1ea625090828b9f0dc42e747a186d640aa3ccc28d204d1e462a98f5a8eeb1284808476983923f4a3b1c0311fb11ca60fe8ffa81cf00dc07342bb806e3fe2101c203057508360fe820c85370dc414d426d840209b2135c20104d5104e0f18faa85fb0dbc17e421b83fe086a14ec37105390f061c783c086770db419d429f86e20a7a109c1fd0425083e0fe820e842b07f410a438186d60e021bfc36b06fd0df61b5837c87230e442094465894211921f7c4a507dd1b1639486c48e4f1ca439347198e521c62383c7290e0d1bfe39486fe8d7f1ca435f41c18eea07023a8c7750ea11b263ba86c88e8b1dd43a247318eea1d8a35ec7750d791c6e3ba87308dbb1c6c36e46b38e361aca001c76900051ac63b486b08e931da43a4478f8f221e3a3a1c7910e851cbe3c8872e8dd71e44375474f8f421d3a382c7a10e091d663d087588e5b1e8439647978f621eba3b0c7b10ec11d363d8874c8e271ec438946f78f621bda369c7bd0da51a9e3de86a68ebf1ef43af47558f7a1d5239ec7bd0e791c463de87108e131ef438447878f0e1e5a3b3c7870ecd1cd63cc87348d5f1e6435744cd8f521332351c7a90d4519ae3e2866a8efb1efc335477b8f8619aa3bcc7c10cd51b4e3dd866a899b1de426646d18efa1332367c77b0999070636881c08d9b1b3c0e046c58da60702353c6cd0381000e35380028d4b1a9400146a38d46000a25bc1e1093e12dc3b687b10d8a05a40c587af0c7a194c3b587bd0e220b6c19ec36d06790cfe1b6833e88c71284231443f894610fa220c4a308810fc625283f0877f)) (q (ReplayFast.packedGroup 6 0xe7290dcfb323d948661bb8379242f014411452158b2216d2909c36d0c7a1b4a908c697224f078c893441789b60e9c20b520f840e08141554417882e115a8a7c5e1229d483631e8654a2ef00848509176a41700c4106520983ea04b4263866f08a9481e3078628a2a302fc8a85205825a056a901c66f0cf6171a900c4810c7647fe34581e1232240b21f7c1e5017a0fbc25c51fd82fe192423b51938d16464a8fdc0c1018600828fcc17102de456e035915aa1df43bc1c051f782d218f419e51f58c3a0c528f9c68b090242ca8f8c69923d947be0f2915ea3db079425c51eb86b216928f4c48f0319479e76683af1d8147961208e16a3c733ec75882451c1147863b787710f3e1e3c31886670b61477e2c785b48d8f1e3c363500980fe081c80451dd9abe0a3470b51db9aa20a3470451d98a622b828ebc53115d5432629990c8a3ab384c775828d1ab5474e09b8456a3a318ec8874fa19c363e8477c51cf8c1e18b28e6c1050202076a8e5c5350769472624483c2a38f0dd40b981daa38b0a1c62851c38a7a09728e0c55b04fd43ae0f390eaa22b18fc88a4a038632280a8dfc5d90c0d46f60f190310d2e408438e8380a377024c6a1515982d6121c81a45478da645622a2c545099e151a880c1dd0d2a123488051b9879a0fa28dbc0bd03ba46d681691b39f66036a8d8c0cd044a0aba366c6cd01b546be01b80b4a34b46940bc82c6a35b011410d51898b5646228d5c2a903a60c528d2cfff234a0b228d4d0cf17dd469e31d8654a34b178423b51a38cea3f6c18843ef87de46863a18770a33f0c3430c82cca33b0ad4802519b81f60b1a8ccc13708a9410e245863d208642dc8585197825a11528cac48b204d464e8599191a16e194a887c68b221d463e85082aea31b0e641cb8474a317074c7e2518981a20aba8c3c5d920710f2e1e5918582fa11e28c1c5fd022a37ba82fc68903ba15c4049905e96a32d443a0518182f2076a8bfc15900c203725f3c63d0c762f9a8bec32f202645c6337867122e144f688c818ca23705a431e911b0319409e2b8868b216244f43b88663204d45ee01e8fcea2f300f405a44b7891e12da8bbc2711f8945d61598310a2df087415582a90cf645ba8b9c3d108f545c610e82af22df074c189516d8a5201741d4516b84de433e06890ce84db09b4022916980061bca3bfc10d0efd459e03082170a56097a027c039009e00828b2d0b72165447e13f827b0aca447a8b1c7610ed945863648724a2bf02f406d50e982d243a28aec16f02e200828adc06700411b3635d86cc8e7f1d8439f51598f1216d28abc53500ca416a8aac50b0c0d1ace3598784a203440485851538c2e1a0a8a8c59907dd453e2ee8682a29b3ee41f4514b8b320a6a266c6d50b9613328a4c6a30daa08528a3c169031945163468382a28707742cb902ca28302ec06d512d8d1642ca880c7710f1e1aec3b590210176164480785cf047e0372874c63d067d429e2ad827c865b142c7dc4249865a102c1244fbd89563ef25d5c68d179d09265d58248979f0e0c32a8bc78f2e1c7a5d5c40706591cbe397877093fb046c08c8020849327f45e3824917561a640f28bcb973a43aa5e0c265067d0926196911d04912ed63a2877a96a31d642204b0b88b24062196cb51065a10244fe432d96a2092419681e322562eaa196cbcb179e1a241968b5109362c2c1428571176a2eac1b090f702e61c7c39187970f1e16d485386631782121432a4bb5a25a2d42585c32d16a22f2c5e7868916160d745d590f70e461e3c39287450d7a2ed25cec7250ee612e25a8cbcf178e2f2c8749101065a0d745858359173a0924055824d16a1396672c85b4a1d32f3c5e58bc713fa07948a090e917554506196835d06b22c2c5ce85710c7a122c89e513fa1423f1289ec695217242c2891c6972245169615482af0b4a0a0289dcfb3097144e681086b4a26f074c0ac513583ea131a88bcfaf0625437e18b8158a1b702fc1f84bb5976a437a535c48f0c2523be0ef9116865b2f3c535824921b62f1c1968b0b06d223bc5e5911d8d3a23c287cc64908f523c60f9911c91df123c2b8868b03c243e4859477f82ce062a309c1e1012642c45dd877103761aec06d432d865a29ac5e790db178e123c0f09135050a123c34581e111e223bc1ab8b9d2166165e31e816906da123c34581e1093e1dac3b68711203a1e5c19f833d0316063432a86531fc601d42a885cb01e615d43bf86ef0e02133413582bd0c26165c369432d94d62f3c86d8bc7091e07841969135a0ce2eaa5a8cb51018a44c6037870f83e203ba196c357173a18f40b4836d06f6123c34581e1093e092411988f111de42cc3b5876d0e2240743cb833f067a062c32a90431fc615442e580f3066a44c43878435065a3abc1ed8ea4a26704ac18851318e02133415e86130b1a1b4a86dd0db080e2f2a86dc24921b644ac1b450db979e1a24535912d17560d8c0ef840913fa43ec39287230d7a1d143c78bb521b543362c790cc976b0ffc5da858f225f02f41f883b10b6d44b6124912b8d3e07e488e51298176449e1c190ef01b50b163218177058a0d52892c26f1f89448e87d87950b6944863af86c2a23f05fc23c511d866a404a88dc65522331b2c3dc5117891e419a88ac16d08c9444e15f830ca21b0a0c14b4aad838e074c0ad478b80a2) (ReplayFast.packedGroup 6 0xe84220532d83ce4cb2997c1d301dd3cf61d883b31e794cb634c8b9d973a3e6a995c1f720253e4e3138f92a653005c05a5327a55a12e2357c21d19b1026e35786e2812f184431840018136000404b532580a63f02991d07509714c863cf878ca63f0314154531d8ee21e3c2d8531b854616b2988d311151d2d162fe85f916894c660e181cd01dd4c5e02983a6a62b16ac976531387ee4bb2988c53115214c3e0f580eea61b05bc0844c2189f23082930c38f24c145de90791769fa70a2c7e942c389ce0b0a946c6872519474624091d0a4bf164492f530ba3ba3bd28f4c1e123d144a60f19128a30712448c147c1a4321f02972c10325c94b860f092e0a36707948d952d789064b5a613c02d184d4b3601892cca61313dc7e4525386e2494a833c1e520cd438624390e0896b127c25a500d86e24032980c28b26014c1e34e9012a3cb04cc8f24ff580523fd2288c23f0a2133660958cd8a4131164904514583be4512816c1e120592c2e0fa8b0a8f2308043c8476383fa1d8a982c209040e0d841b4930382e60d52980c0750aa209aa97fc1ab02394bf607b811ca333187c8cc52fb8a32146c34142fb8c220bea97cc07f00f63f1297bd0b323420fc297ac17508ed179633d86770bca41f2979c4dd09aa14f2978c5370a622192977c05b0749105e0e581c5035d04c60088131082d15762ae83cca5db14841d352eb8d0219ec255813508aa4ba602b81daa3cb08841894f0fa3c63c1612391e49bbb10bc21a8dec9b7b36f416c82d71bb936f66de82e31e0937069748f0f05c63702974c2d905ae37ca973c3d9046e3092972c1d1039e4b8e8a782cc895b12b406381daa5c3120c85942e7856a0b9a897c58f017a1c9439186bd0e8a1e3c89780dc8b47168c27651b3817646cc85852df8ae21a242da52dd817a163c1f852db83f21a7c26351818782153c1f592bf0ae912a60f887af22b612a48c052d99f5a056296bc16b25a54b560f291f2a5a707840c652d18d22473a967c1a700fe0a448bc52cd85ba084a360c0fb0239045e36d86c1022d4b2e0d39178a4bb0b8492e4729848a1ca2964c24f20b14b1e0d38cb29f6b07947da52c585960d52961c01702394b060c1849c9feb13cc7fa509d83ce1a641c0900b21394afe2d7840ca57b02f40f2913ba276037295dc5091f714ad61a092b4a573156c2c352b7a1aa16d295ac5d9256703ec166527f8bb249fa958c6290f3e1de2957c6a50e6a0f02956d0750c614aae00484d31f7110862708420a5530ce41b152a7811215941e652a58bb20b32951c00f0169452e05f914aa543078494d90b2a53f43041c0529d8d2a42c494dd0d50b6d4a660569130a1834304391529783ce1a6431d84810f422f1c329529581fa106a949c2e304254a4602983a48caf1a2c32b4bcf8d1a18ec5e7528f840a0962946c49f091617c425a928ba0ea18b266cc3330625333626080ed0819332666682d905b63322666cccd05c63362944c4db045d4a1e13f84d904594a1603b8094a50705540a181daa50305d423d527f86820b321e0c077078149f625d845a8783153c1e0527b8aa20a2c7b251ad85fe08ba288c511235949e617f82caa3a7187c8e94fbb80ee153c7dd83c0a4ef056c12a815ca4eb31ac61a8c49086231e41ba8373035a0d8a939d2530ef549c62a88578a4df1a4c316838124db1c9c3d352658d260e02931c0fd196549462a88574a39314049314c8f802e0b1a630c37506ee466a619c3d9042e095a613c28d0421308610783e79fee15d21eccc2707be0f646478c5118c208cc1228c3287b3323c1ec8c2118a213cc10886d50db61b5c7df86b10f020f9c1ec8c271842314464784f3186a0f3c1ed8c7118f23f242a791c887cf31fc1ee8c2687b3309c1cd8c5118c249441ec83e6a4a33184142924d18a20a1c6314c33a4323092613cc6b191e31849288679875a31ba1f3cc61050a49346288c33051249b21ecc3e707b219e49364c2198c2314401a802306ee0de461080510462133c7dc8c6a98433144014802d006a323c6138c20991f499463e4c2798c249441ef8c268d5b1ab47df83c0984f309c1d88c8ea4db3184142924d18d631fc63183e7050e30d2934c5d720a149961bb8c6106f21be41298c2524d23184928926518d549ae327924aa4d331841bb83790a3e08c40029062a4cf07540e48160a4cb0ebc63752638b8214f2930c5530da240f2926c37506ee0de413e924d04f50b3e07d82cea4bf485435585cea4bb189c124525b89c2180a92cc37706e60cda92bc075012919e633c83750d020ddc1bc828524ae13642b38231001e09ea92bc37506f20a14144827d18c549562b2808905051ca601482d90e51494e25280bf038149461bb8379249f14a402e8230a49b13640078230a49713e410a8ff71f91472603b91c9013145868b0818aa49301dc36c52478886491602983a880f301e42a983c28f0f01dc04c46d98db61ac404c45ff8db21e1c2ff52438bae1802920c37506ee041c2f182cea47f0104831523da4660252916c37506f248b2853c37506f2429a86fc1d50392437a91dc1d50392056291cc5d9059148de3598098a46b01d404c52338d5e1b5a918c041065948be2eb90aea45b01fc13d522b8a620922914c44320a5489e22192258a3a0ea2911c18306c548860208fb8a43f142c1ce521d8a0a))) (q (q (ReplayFast.packedGroup 6 0x2f2aa19c79521ed50c6330833e9a230a1c6884ffba05a3fec874542f80da0982173c70505cd4a2e348928aa85b0b2c2738faca85700440c04d71875e35c2045c1cb03a6022c7d646818d0219fc2af828327f602040ed42fb85f606e419e54298be2122c8c950b7a16e4122a13d26d0c5d50969369350a847160c9f854219ff2474aa0fc04b0435442e24b910a96eb02f405d8b74a39f17cc34381e3064e1e8493691ce97af2eb418e8bd697c318ec5f0541d83ce12e2a0dc26104b201a411854198f3e17cc317536b820e107a5a3c32706422d1a5adc31916b5280e501936b141d280e5018327064227c2501ca030491505e79b8456a66f18441909336a82b1844190935aa8271a2c97b53c78bf24f1aa08c1e526c54cde3499336a81f1a4c3478a0ca81b0ebc7b353ef83be4d6a2ddc5bb27dd0a7e05f829e9e3b3c7479483ad1e2945962479164a81709d404554098d2e0e02a03c311049e0c529fdc08527f54fb69f685ad0a460962397c72f076950162988ce6a807137c27285aca803176416553ff8d221a4c60053fd89062ff29adc69326b52f66307861117b14fee2af8282a7f3140c6ec53f78a0a3762997c521074507160e2932ea7d7133c9f542c3a3ca0b0a319d3b10c654fd646889550be625629f9c29706b60a0a9f8c207052d4fbe2808dd8a7db1a0433b867f0ce24bec6ec93eb89a216b25eacbf717de2d445ea53df8d0219dc33f867127bd4fa61aa8362a7cf3d547cb83ad1ed54df603e807b03b50a96340867f05460a949be4fe18d0219fc9ea93951fc14f96002800701a54f8e0818343058d3cde02b83a68883183c1d08f3708814d1e98b9346a7c302140ed53dfa0ae08c29b7c1e126dd4ede4ac8939127a246434385f1094a183c9db53dd859a0c529edc207041224fc9b08916a23318ec244816b223137062478dc123d14f660f28d26a7af4c8431753d58abe09f29e9c49523f946ae1038205041246aa9a2c52126894f461d084b92342436a9e7c013074d4f36037812b0666413a9c1c21919dd4bae0fa859d0b3e19c433d84591c6a131c9c192eaa797077c1c053bfa77e057a9e4c20504ad4f1e3cf862ea78b122c84e53c383be1e849368dd0a783136c27085aca233062c88c9048861f4bb422b413386220c3c099822ca72312449c853978d0e4e5a9dfc12d08b54e5e0f09396a77b05a481a53bb8aaa161a9dcc20504120c3a83ad0750c5d4e5e24785f3272e42ca9dbd2130c7a1eb432953b58946438431d87610ef9146628c853e9b8f371c25d8dc89bb3146429e45a38b4e168a6e8c6870be218b2667cdd11bb20ebc66750239f5a408a02fc21f00bd4ece2fa8fee826b114c2278135074d4ec61cc8395089d4ebe10483990bc613b28bec32f22fa08743b4489b9132226c27648939122224c27653ad8e8a4192710c2db1c414eae31f816d08c538fe71f83af1c6d4ea605e8b50a74f14c429b8a8ea74b081c102931e8c673ec422a462f8c66196c317538fa71e2dca975d31707460e9c902801125d6065c08e53a382ea06ba9d0c5f10ca54e7e06981daa73317cc3489398a73b07844d7539b8bfa045421b53358d224cd29ccc4b1272f1dbc3b6879f0f2e18b43309048a72b020413f5393817e2d460928b50a723194c88c818aa71f17c45b8538d8bfa09226fac5fd1be90cee31e833aa2cb45949064b51874218545a8538b8d2212e29c4c0170022034a999c1370629195e8b28656a10f339c6c983b10e65407e092843e8b4b4ccc2d24e23a10e42ca6e0d01f216536f63488ae699cf37046de8e231ca91cce3998ce69c470b6c1718e22a2231a2c8884b5196a20fc29c3c1f526ef0f842634b938d1e14c42d8937717254e1633d86aea70700141d353818d2a12e29bfc695096136f66e08d9a9b2736f46c94f37837a0fc268ecf371a3938c61d983b11c614df669581daa6f704dc1895379806a084a9bbc71b0f253db669c8f57075e3db29bac70905f9420e3b98745096212e423e81b521054d660819358a6e7077c3d052578ec21c7a919c3cf07b611e2688c02d19a6495a000c02d0002334e9198210999305ac89e91a68e67332466982d71a21064639983c2831f063c0d88190a6e300c4108508b82d20454845536f891e40b480f8190896f1a2c25b536d874e03341545315a6be017498a536b94020c744fa5369959a0c8455b4e4180b208ba70fc27906c1364e7208d9305b6387a9a7c07d269d4d9e7fc8314a6cb05c40bd8366a6c71a44993536182fe0d529afc05d04594d2602c9348a6670324999535d8ce223c2673ccc919cd4d6e1c0926d0c614d065d4932d17894a2e2f9928b0971349e308928c9a3b34c46938d1c9a5707349a082a89a4b34ac69d83ad1a49112e02d844b07514d661a182cca6af2fec2428c08a6ab0ad417d53539baa37746f953518d0e17cc31652a3800a4a8a286c3df0a194cee99d8b1706322c926fcc2db1bf14d3e0cc80b4a69b09542a2534b866a15129a4c305045d4d1e0ab813f08a94d161fb805d074d1cae307872a9c6b11648cb475599c238d41d78e3c8e570e845c984410eaa1caa99ed33d15111cbe39784b8a6871e6c3d387090e4e0bf40d98380a6830d1c04285a4a67f0d1c140533d87422a2a99dc31d064e2c3a99ccf911bd20b6c783533783ce4c9a99ac1e1264d4cce03f82a8a663) (ReplayFast.packedGroup 6 0x16cc2c783ff163615c45f84b9384ae2cc628f853c8b4b0de48e381db0b4a087c83c4b1f89364c724e9c3a113a5273e9bf8f588e57340c050849b080e07bc25392db098e19b433983ff07be0f54885872b072a2c7458f84cf09b6273c02989fd0c022ca6a318ebc939f0e5405080b1163a3eb4a4c89cf00ae27f258fc395014202c458e8fad262e3cdc4e74b1d89be4f3a395c66d0e5602cc50e9305014202c47d681a702b528769798d1c939f0284a3f815a8e5719bc8cb86730cda1a1405980ab014202c4a4f872b139d274e8199064939f01a4030808d13a6076c9828fad0fd623444e7912693a75284a4d472b816602ac046872b00d2018405980ab014202c404689d3143a04ac09c813f285a4c147d684d509ce4bcc3048b1d224e4ce44aa853112992c765018f1c943b06640ed49d3836a06f44e789d3143a28345088a07141e15c42c78b92943b28745128a270ae2163c8404a1d864e0e0439087230eb21e3c5098a1d143215c48ef4a138c1e4cc24e9ca13142a281450b860f0a620c9c9ad49cf836a02f44e790c501bd273e49c893720451cae03089d3037a1cac05e8b2916362cc48e78b2e8e57273c4eb89d913a214c439549d3963a0dac89389cf13ae27644e989d113b612942c790650c76183c5da4b1d963a2c8c58d8b1f164e2c94251860f0742163c832863b193e2ed2a4fc67100d2074c069920f293e528612a944aa93f05744fe92f32895526e0e5819302b9340e24d840703de129c68184c70cde19b433983ff07be0f548858545289602ac058948b2932064ca4d90411f7a4174a4ec4db1e6d526e05092ef074a015ca3f5499a40a4bbc0ad531da63a3afc77984351b65523e0e581cd02ea05bc20d9489291e36bc2188ebaa92f133c26c85869ceb3ac473a8e08a92b10c46da542d8412049c095942ca9270dcc8e3815903b60cc40b782c6a91b4cbc8b683a325de0e9426c8057238e0a04158548b80a601c2681c4070a8a116405580b10936129c1ff83df291633fc97783a3074a136c008805720a25234681948f29233afc1d98d069a07340c1d98ebaa91f0284211842718d651fc6d4548d9dc23b042118eeea917151422c81ef094e4a4433c819921b919e6635867918f9509e1959426a9133afc76f842b1b6533260ee80931991521e33b866d0b8d50fe347943ea6cf04dc8cc8fd726be4d9aa42c12b0629520e8a5915129031d1437e547f816602ac7ec547d84a21512950c695254151ee7c883b11ecd51e634a868b18112b6e56d8ae5091228da51ac48d146951de7778ecb075a3afaa3acd5f050e3a2a7adc47f1eb539ee2af8e7a9ca713fc729450f8ad2143a9ffc68f27fd436e2cc90da8263185c0984c2789f2309a9bdc61f26f54d7e294935ea62b3ac475283ad1d4d3a3673182351c2d148e29193149cd73ca471382391cd539d611c8e5e9bff39d4121823d1bfd39d672482351ce939b673882391c5d38a67368f2d047238a2702ce0528e23a341438d60a8e7092c3748720a8d704fc0ed54679c263ba411c8e60a8bf0144a35537f9f0e10ac6f95069a0d2519c6ce5069885210d46ca502ba8be40ac834531da63a36e42178da8a63b10cc2188ec49f333e6418f832b17b54ade34a92b726fd1b4606280ee8457148c11545538aa61b443c850d78d2a435c2da47958f2a502298dc695263a42ca73dc523263533a667c823d19d132de662823d196d34e65438a9106422a0a678ce7b1a7208f46784e7b848e08ec73d54719c0a0a247464e199dea342c1228e18a8df071482745ad8a420fdc2d65439838a056a840c79521ed3e66601832317a13dbe5658ab506422b8a721c1e71c8539be56581df146d390e0f08a329c573ac475283b319f532fe65f83ad198938061d983af1edd1e563ca9438946b11fc51a46cf80961b3a6ccce431b3210b47284dfb9f5a42026e2cdc31b9a10a46e24cef86560c8c5874ceb848233aa676c4fd1df1336e2798f9899ab37ec6768ce519aa08f466d4ced99da090c11a8cee99db33b468d4dfb9bf6091c11d82411c0137ee7378dfb047e38aa737c245046e39ba729c4f709e2394aa36c4f309f213fc7ab546b8a4608b2676c23919d9411e82384fd09fe3b12a34d469086a10ac79354699e3610b4789546788563912a32ce8705123baaa31ceed086a36c2a2ed08f1a12517466b508fa8c6423c6fb5463848a08dc73154619a12090c66b545fa0d210b421a8ebaa8bb091411c8cea9c6738cc6c8842d1c75516e685945999ae0a2467954579a0a398411b8e12a8ab3b2475e83af1a09509e2999426a3cf3b2468283b11dd133fe8f38d0919fe0eb467e51e7a3ce0ec41d98eb6a8a7116c0968456a6d34da457354519f5a0582873c28d21cd4dae2f1936a8a1f13dc0b144cd9dd63a1c7768ee91ab63b248ea8e131b623a7c27782010aa200ac1c6850f099a0852a27cea51d4e0ebc67d544d9d863b3c1d78d0aa8973b2475e83ad1dd1512670b8e8b05123bd287dce810512382a741ce0d05123a0a860c697218243eaa23d1a122a151160ef9414a77f4efc0ac54438d262f6431654278d26509c1c05441a39a106aa1fd3810a624a6aa1ec5310b6d37866f084291ba550ee6af86271ac550e634b85b4a05740ac6d750d5a1aa16caa1bcead286b3ba43138eec9af30ebc6bc4e598d2a39625e5c1e70d32)) (q (ReplayFast.packedGroup 6 0x28760b08129040e51448bb8e1e90bf0abc09d8a1d17b246c410f83368cbb081c0e680c921420e4c2d4ca19231a3c7228cc1ef0e56046c08c849b080e14640a784c70ce2483c7e290a1072a40ca28cc55d093607bc28c84c702c219c48c545198712157458581ef0b4a16a436890cf0e56046c08c8379080e129c09e8297032a16140ed8fb9019a0e9460880cd214245dc102865d0a32517442f4f87884610bc7c34bd9823604641bc90a103b605c44fe45a98e562f640a78459219e046c08c855d080e07bc2538fc70b524cbc89f84d70cba15048e1cfb919fd44fe08c811b1f8e433c997813d06f242ac73d90a09f8f483c7e282ab214245b473dc39318234bcc67f4bd98e56046c08c85a50936101c0f784c70ce22864907913e8e57304433885ab03de126c2d281af0aba40fc22c932f082e05640e68407094e1cac154947d17b22c160d78173039a105c3028361292633fc1ee8e05210e09245818b05142a2c225ecc16f02ea05cc1ae81cd055251f410b841b062e39ec10e8fc717b139ee19b82ff22151cae60885ab03de126c2d281af02e205d42ae903f02de116420d841702b20c5c98c8407054a39ec1ae8f1d0c0a4fdca2e825b183243145f8853115d22b5c39591cf13812fc65f88aea982307bc24d85a5035e05c40b981cd1f8a0ffc8e191e506ba30428f2d04b050213442ad914ca387126c2d2841703de15740ac81af02e605c40e682af1f8a00148e183ff1821470e34f835d11e20cc414084d9045d30460f7849b0b4a06bc2ae903f08b20734157916d082e0564203947d042e05d40b7841b062e05cc25f92e5221608745ecc605210e092460886870be23bdc2988b910e562f649a19442a21718148438249218a3bdc2f88c10a18b092429b910a8abb0de40f784a70aba04e486281710192076a862c1ef093615740a683ff098e19c4337811b0232101c56c93b1252240ce979839328952b66907802121420144157455d8b4a126c20381ef035e105c0e6817502e205bc2049033098e0ffc22c8157202641e42ae8fc5052609cc1e68ad88abb1814809841b0aba2b641ee902a9833181460c91b90bf243128dcc2490bfa2baa56cd3f11be60fa490e803b073a0084269806900a24d6456c510b8a622aaa862caaf0be2306256ccad904923de429b8e8d1ce941e60b98360a06716940f7849b035e0734204817102ea05cc20b8671055e3f1402884bf02ba0ffc127807100763c7482582810ab60fa278ec2931e39408e10282b0a02b002c00980709f8f0b1c9c292e49dfb078c8404e298a624f5c598405f80d2017a6f9c39707260fa264fd1cf15ad30667c38df3084e3e5a5f8cacf13862b9c56a868d193e0dfa56cc5450c0a339c0ac92910076364c0388051061a2ae45f88ad90bf238bc77e82d71b992fc62a28e2917e214dc29a848518313de65538aa5142a2aaa56ccad907422b525f8c53717e1217e435884f0fc221a442d91cf10bd3c7613991b89d6f07bc24d840907fe131c339866d0cde3ef471a90411e6e015c26d80d307964172681c3331f39327e0f1912e943b0e541c98a1c982b078c1c14c138a62403a608cbb7177a28545e64bf1944e302c6098c1f176b078c34b8bb497ab1a240f18bb5a25e0e0a355c591053a1aac598445f9ef23e5c22f8f8696631a3ca1e4b1f8b324544a40829c943710441d08f5e94330e5c1c984e309aa285e2c383e8942b163c34785310b6e1e343c9875917e1274609581588e5741c460493570be23e1208bc031022e084a357cf53084e3d2232ec20509be135c8e145a5834e16941ef8b1e8b4b340c39584590936101c25383df1662523c20380ab01661cac25381ef093602c40508d0308b20ffc1f283df097e2cc45fb865d0b4a133c046927509ae13547d681db07461abc4e88a1728ee14c46da84311d8127461d186af28ee33fc0ab806904b2034c1508bb50742274450d853128911abe50c8a1528ee0e845da465d8d5e0f7c20380b31a061cac59884bf07fe116405080b1011a126c0f784a7291e169426a84d71f5a49d40ed80b7242219745ea45a5966242a4046860724ea138427384e90bb2175c2e98fc71f5a042485085a497ef140c502c53d09b642ba357c4071a061cac59883df07fe179c895845901561abc5024b31829e053413082570a062cc2502ca05141a281c507858f0c1e503c29886290f4a1d745f8c74508812fae283925b0b0d2f562038beb17aa0ffc4b44beb87fe259a5eac72b08b20284058808d0936101c0f784a71f5a0ffc1ef8c11291e49d434981db016e449a32ec0bd03c6449c06d865d0d261ad460a873d20291abe681912b0e56116405980a1011a101c3578bf5180e183c2038bf5093607bc25383ff17da02f41d0903321b62dbca468ecb176b3adc2188daa8d5f340c89586af176a274e1ff8bee8d5f340c895872b08b2126c0f784a70d5e1a3c2988bea8d5f163c05e83eb01560284058808d12aa25445fb8bd51f5a274ca478377066618340ed86af23ca034a5f5c58f017a340c895872b08b22ed42db8bf7275a1e4a5dacb1f0bce340c895872b08b20284058808d03de1a3c2988bb5017a163c2db878d0f261e7c35e92070c5e036449d893d062e018496c4bb58a621a3c58f8d0322561cac22c8bb50bce481c1ff8bea976b1a3c681912b0f461e3c05985310b6e) (ReplayFast.packedGroup 6 0x135c29e4f019b223c0416b8dd6a943137426a853ea93f137c26b853ea9371364268853ca047081c8115499a3324d7c9bd532587e64c92a49c4f907ce309aa47c293214d4e4e09583770d060c541a892e4a6eb16649c953278d2214dc1918219012e4c9c3cd81b326e95236809869d0a891b3e35992348d47080403a86a283ff07fc36746578d16195a135d16904d50bee18e82b50c2218f417d879b26a13f9e19a8fe68e2b07d40ae47098d3a171a17dc7090e220bea173c2b523ee04541738714a3ff4d7c0688cdea243123c8ff500b9d1a402ca04465b890a1ea232cc48722b244843d444638cb61964208843f08c61d863b08756a90314741d153cf82fa4f3aa3fc12d28c707a40ad544383d206ba89ed13d0ca550f6281853c978f194c5e39264a85b0c849e1540f8a6218a2a06c51d24894fee936862aa7af142c7dc800b09d94f3e0bc8020a1f305fc87c46418c82191427653b18a36185c2764cad885e32b201fc03f1f714eb67dd85fd1fd94e360a68c4aa70b0044828537f894a12842a783bca6af01dc1df45d181fa008215ec5d105794d0e2a783c29d2b163c24692a09d2717c471fc6051f212c7e05f8b1e8aa708042a94e31842e0aba6ddc6970b49337e02e8cde996b32d41184d919b220b8c16c8dba99eb3a4c74a83b119e9337666e8e311c7d33960ab814f210d337e29483a699bb339466e83ad19bd387630d84549b23364416d8e1ca67316847e880c981920aaa982c4d909a2150a96cd14f059147968e189a50bf223e28e1c5f12719177e2ef85db0d0546e630b86830bbe115a064c0c9050146467e0851d1e6e01747e8518b8a3e08ba7d3c6870c7a43a47d38652a29b17542e98682a27f094483f510d83ba024c0c6510b8c76121432850ef83c6441a865c68b091617f431e9033a32212c2812c0bf21953f562cc82190b9d3f1e280853c973b1a5c0f38b9c9d6f078c75b4f79a50a3f541e04eb7a1de0372746c69523d939d634791ed0ede1dc43cf878f0c521cae33385b68b4b164405d91568abb00fc83143cb9a0a3ba41d98ebc83df126c0f785a50796157422c92090e56073c0b883ff163a39d474681950cb93a361ca805300da409273ac1ef0936157422c84c70cde4b6c25383cb025a471c90484090a324d9c19b8b0b02ba046ca454c9f9cea32367468243047a37da60cc157289528761d1932f1433149434146aba5f614f2310c0bb0d55157650e849b0b4a15741e5862120f22862582c53d251d188650e83ff0b4a0f2c28c81ef0936101c2538c1902e6471c58281af025604a4977813b02361882643cb930a89315628f8256983328742ae8360960b05cc8e3813d035d28762ae83ff0b4a14640f7849b080e129c1b9869f25b60e2447883591c3e055c2a281af02ea05c413d8b0507464cbc29290370d0515761ae849b03de0ffc2d283cb0a32101c2538a1d0aba131c32e8673183204ec8554c1983de197408d8f9d02c204a49778621a8aa3ee42678505283608c4a2e86210c0a2ae475a8bf18bf246e22aeca1d093607bc1ad83ff0b4a0f2c20384a70c0a15740d78119029e04f40ed837707b20b1c10b82570a8a51743108ab918aa323416c8c868c433de4124455d943a126c0f7835b07fe102420381cb02ea05bc20d819502b20c5c2ae82c706660bfc2a2945d183243145f88531159a270464f8ae88abb12fc0b881cf0396287424d81ef06b60ffc2d28519080e129c0ca81591d6e4fec2ae8283000a136426884e10ac60e9429e868322160ccc3104eb7852e0f746084a1d893616941e58a1902e20d6c28c8a1d032a3046302931c943b00ec7dc850909a2443250cc1ef094e06bc7ee814d0ce6131a32ed03f035d0f2e1ff81cd0e5619741e5800f07491cae2d2849b03de06bc28c84591d6d0f2e24d85a5039a07bc0d7865d0232482439584c70cda18141e5841b1dda3b9c2128edc8e57126c90485a5039a07bc0d7865d0106101c0a6814f0e560fa450e826104ae147c8e4472b83de126c2d281cd035e053c0a6811b0cba020c040801b02323ee428283dd099e098414b87bf14311976204851901a6015c2d2872b0cba0134608945507ba0a5a78ecf51281a34ca608c055039a013424d85a503de06bc395865d0236101c0a78c11052d39ee1d78ec4982316147dc8c108e57126c0f785a5039a06bc3958e1fa5b6053c1c4472b8e560d82608c257143b151467f4a1983de126c2d281af0236101c1f4914d0a0a095ca2e8e0518211cae32e81ef093616940e681af080e0d6c1ac8a190e5628741e691fd0c924c141aa89fd083a015c9044a1d880e126c2d2835b143219740f781cd035e046c08c81d7094e28747dc8505099e135c2848f37009e27f4702920900aa517412d8c1195162a3c5488a1515112876203849b03de16940e681af06b62864395811903ae129c1f494970b0e472479b84d7009e33fa395c11b0232075c0e681ef094e136426884e5009e27f402b853d238519760f7849b0b4a07340d7811b0a3215741ad9395238213442b2914c8abb09ec1419255052613448a6451989361694203872b0232046c28c855d01a219722aec72b0aba04f40f78379094e42aa42fd16d055e16ac99745a9872a39ea2aec1ef09361464103872b023604642ae85a5080e129c96d84c70ce20ffc32e885f207628741c9801b0b51)))) (q (q (q (ReplayFast.packedGroup 6 0x7643ba4a17942e265434a899c942f1a3c3488990906313542718393072e0d740d38a1683b320c41ae8f3903da139c00a801b09c6137486b85a10d3a0d6480982810c964ce49a48fc5045e07340ec94f8a1af0d7426a84e30b0e139c1c983970c122eec0d383e890630d7441884e709aa18040d38bbb87264c72487d0a504a24ce2418c4d509c60e4c1cb83e9223a161a3bac4b30eea006c00680b51062243c5dd8f47081a135426e869d0b0651a25ddc7750036003405a8831121e07741ab8285011a3d1c14c84e7003e138c1c58407052246340c0864b29fa217442c88670aa621b2487d12b06ae02344878bbb126a40b43b6901d23d24b5ca7b4bbba2fa07745dd88f921ae120c96b86c3203a1c443b6919d21661a4448950d7872e0e644c688f10cda11ca5ddc169050a0e2c9fa902d1ff612dc5dd82010b2d243e8be81dd06ae0234494890b13324fd48a386c30e2247dc15a88e49063006c0068775016a20c41ab917d104a20a4421884705f62082418cf470eea135426e83e510621a74a344831902e003400a84d509ba537c2064775802a13542718393001a0e544878df321ae211c3ba85870b8201c467f47759e8e20c42b48583107e163c34485b50f261dcca7d883b03ca1dd485954fb8b06205c00a84d509ba0034a6fc389066201c42a084eb28b9435e6f9890f03ba435c43694df0b06219c344835710b218f40b485a910a5537e436856909aa138c1cb83990b0e101c43191d11bd6218431a8472a1af37cc487801509ba003486b85c100e25174a69822ea1af07746f98569121e3d1c273801f09aa006c271858706ae0a4c8c6864b030253f4a7d90d729bd53f600a84d509ba0034253838903f21a7c038854128ba08bc9a494f8a31b0e5c1cc918d08e6073433b8fc4a9bf07741ca839912ca266449484a5017a163c344836d02d216d43c987890e8a070490992dd023e183421e94dea1af435c4b791d112c153ee4d088ed125a12dc4c850d78b1e435c2478483131953e618382a6a9ef24940b2918ca9eb18f46f554f18126082c6a1490f87260e5c1f4890f223a13542718586921f53c48be83571be6160c487892d134223b417d899ca9e740b425b8596a9e33d1c2d7912b081953b605e858f20bd4fd61ab93f4a9c7538c244848f1305538e41d8481106d4fd68be93f5104220a441282fb10854fd624789291216239417d89948eeb1244245883a8e7f442439f8774a23704b42284cc9872a0e64308860f1202474c49e451984c63fea259c5190fee0e4c1cb8399080e25240f294ed19920fa404684b3110602cc416895929c6123c3b6901d228e4fd2259c519080e25241cb839329da1fdc7a3893919920fa4046801b001a0a1405a8f39128211fc0f2911b096533260f285690b06220c4ac868b29c61db43cb8cc9105a3ce44a08481234d33262478cc8a9c740b48f994e2a9df3ce44a04cc983ca1a2c859876d203a0e5c1cc910d199237ac0b289410c6a11eaa76d4ed0a32256420389490fee079424c89410c7650a44aa54ed89ce007c26a8393001a0e6408e94eb8c0e40aa9fac91921f225049fa9200a2371dc435d91ee8bdb019465c45a9822a17f49c8455382d218f41b686890b1e02f42528491228e446c89e86c30ade1c4439e86d30bda43a488492dd0a26154a24bc4971e71146628c80610b5114663fb894d1e8e24e405e8519129253a60f280dd0d761dc474645199e8e24e42c780bd0a32037435e87931662255228cc1dd0a3220b2a73c4991e713d1e2d58f46a9cb246431d90f91281538e4a08f3910593d1e1ca839701a20ff26edc39307323d326e9c3930732376c7a3842d1ba5376e1ca839929c20eb47af842b1bb553867c1842b1bd93d367be8f4d08523e32a6fc45712ed537633a94529e7305d48c64d1f87260e547a98d1f07623ce2a6dd1ef2272452a7cfc0d11f3d53665438a91064e2a02a6bc1e9238d53568ff8fc4a9a707cc34e833120254e8e0f493a295b7100466f4a35946a2b6aa68d18925da0aba236c68308da533e2ef841ea99b49541f454cb8626502e292861f24894e7e198907aa64f1844993510f82f6502a397c6950a621cba711c1e10906388a71dc5370e5d37ae24781e1221d36462b183490505155e6c88e3a8aab15542ab86829b7f4df49cf4d979bd6365c16c8dbea99316142bf84eca8db19bc8094e53a08a13b42ad8fc49c7351b47298e3909de38daa63ce490c4e39327c9cf931f1d53160f48bd902b952d627094b4a98726f419089b8a9832b2c1908ab4a97f3fe47ef54bd818a0abaa5dc3231715472e9c0876f0e5a472a9c5c1e5271552e60958e40a667187c9994f019d460b5c6dc4e3b9e0238eaa5bc1f313a152d613987c2a9670fcc66f54b189b652be269853c88cf119c20f54ad891a4272a10d4211fbd496e268925aa1ff07cc87f51538956454aa34c543214942ae26d84d30a8517469de8248836b03dc08e813d2155037e01c85d081b303640da80de8e571a3c39087230f3e1e3c3958630887342cc21c874d0ed91196859916308c94f8616d8e1aa153133c85450d5a1aa42c213dc27b01024f8272fc235046e33ea675cceb1cbd4a6e2c8869525363a326e2d4691b8952ae2f88aaea9534dac8e942bd8a66092a07ac0f50579517e33d945f0625529e2c78b50a94b19d422b54a389be) (ReplayFast.packedGroup 6 0xe641cb84b321f225040b589590c7607644a4868b03c216a2259c165081205940c6801b1232256441684b7129107de414884705f6209200dc4e7003e12cc1ab82cd03ee03141bc801509aa006c26e8397073217b430184eb045e425c98f82af04c619c433f867726560a447fe813f0296076c0c091e508e611f43f387a704911f9ea508393072a364c2ab83ad19cd1e9e41088f91f4e2332275c0c511e244c4338829121d912ce259911d066a01bc9798260896712cc87680c5055e0d9c00a84dd045e0d042f644b383ee19c427582a50b4223c4338932b294204fc25944eb8ce24cac0628379002a1374154935d055a46b42f644b387260e5467f41d9881205920c6c165031a3d1c49c8959096625342c794e7128207642b484091292120495b41d982ca06340ec80a906b624644ac84b3129a1a247a389390b1e18f41b684a5072610244a484e3a1061dec24dccc912a907660b2840b02ca06344418959129a15c47a389390b1e1354271858703b211f424d92b7129112ce205816483b302ac6f9418d86ba063427384d50036138c3018359050243944188bba831b0d740c680c50036138c8f581d921da0d6414041d983d619ec338867f0cee4cac182819b054d0636062801b09c613741ae91eb06b20a04876867126564b240d68ffc82cb12cc0ec8165031a13ac26a84e70c120e4c1cc81ab20551c5e2a781fe89d713ac38b87a68f73052c67347a7908e205c41f882109ce135442194a10c0614cc2f98ef68e2f0cd4410847d108e0e2441d8843063a4e62275c2ed0e2e13ac88e881689d71a7427181ed06ba0d64983933909d60f844874717802a138c26e8233045e1fec00a84dd046608bc7e88821080e20ec0e39307062e11f44219399108d0b9e34782e6831b0594259818d03b10b9e05e858f0a66416a0c6c2e70036138c0c68717035a0d641ae82810f4e0f8470247a7866221ea38bc1ed09aa138c983835d0b0e139c00f801b09c606b41ac8281059a38142f6887a831b139c00f8825104207cc8be8331260e205c0c6870d86ae0ae616685ec831b20fc423847d09aa138c40d8587041615c4813883b0976392a0b2c4b303b206341ab82e71e8e0ae405e896f123a059446a82fb12d50ae60c6835705ce11f415c81648d973c0470d416583ba139c00f82cd02ca17b44898915119223f4343863d0b5117b60f98331025651b41884165803e0e5c1cc816502d605a449288fd08f60cc409591a285733d1c2f68357002a13741cb839905da0dbc15c816502d605a44928935123a11ec31a866d0cee233449888f10d0e1844824831d0be608bc3d987ad05561e7c36982930c56163c29590a5125917b61ca8399093e128c252896512ba116488d42b985da0d5c0ee801509ba17b43bb87a70572047c09286cb0e1a1f9c11787f28e1b1fbc38682fb205a2392386d02d13291b2e49a88cd1262165618e861126a10ae61b786a703821b0c3868717057240d446642b9857223e44d2831d26a90ae63dc836f1e8e0a641c5863d228e43a48fb82b50572235412486870c2248347f1866b0b2a3f4a2f6c36f06ae077436586c5023e04942f6801505da137411784d5001a005426e80710a86517442c93bd10a51fce00a84d509ba003443680710a8651723f7c125023e1fac46c892105f625ea3f5c3950732116422845ed8fce17b41ca8399225623c43f589768fcf0e541cc897f0fd623c22f6c395073223c4337845711b212dc490418d85ce07747a384e709aa138c26e839507320634443889f094a02f42f6917d10f60dbc8958893205a1dac3f386a7023e0494478888b0fd719bc22b47e7872e0e640b58169111e43e443f45ed85ce3d1c0c68887017a227c0ee84e709aa138c26e884b0bda212c7a38887017a077481687710d76441a2f6c893080e225c2c7868922ad06360c1801b001a02d41738f47031a101c3f385ed10c646ec10588e48bdb024c0c1801b001a02d400a80710bda32e40498065236e21b22f6c5ed10b91f9e88e818d85ce024c0c1801b001a02d40ee847d1e8e135427185870fce06346b0857112de02f406d86bb0ee242c48958998831b024c0c18397073226840c6898721f20d9a0c6c1dd02d6063480e876d25aa44ac4c847e785ce060c00d800d016a1354271858701261f9c6a18d610ae221b410588f88fcf219ca7888ec8fc742fc96b47df9216474c4bb42e78fc6201c20382e70fce126c3ef47e7902600340c187e71016139c00f84d509c615c42c387eb023a182408a8df485cf1f8c4038389062e0d741ab87df0fe61fac40985fd05ce0cc43f747e38fc61f7c79d881306ae1fcc25b87ea9e771f8c1b38f3b0eda1f8c3ef902d10253cee3f187df0fce0e641cb90f9100605ac00d800d016a078423e901d0f2e062c96988130d1618ec32a86530ad20a343f582db1c0a0d0470347ff8ae248323f1c47d0fc61ffc4074e518d2212c23ffc3591e76204a3fdc35d06b24ce23f1c80f0fd60e541cc91d30ffe183c348917d0fc60ca4a69880b0a664ab425841d9896607643fd94d31026203c3fd8407100e139c00f84d5072e0e6479d90f906b2200ca7187df0fd60b2c30181e10be6446472882d71e193cee3f787f305f61faa3fdcf47101e4bcc40585310ff60e543ba83a10ffe4824206477587260e541cc8f691e76108c7b041d98966)) (q (ReplayFast.packedGroup 6 0x7644968c1311511dd60ec848b1ca21db43cb86910c76194a3b0c45f002a07641cb839912de24744b2868721f2122c72889610eda18ec3ec45b5882212ce21f81b92179117e27384d50c0200540ec83970732101c1ff896925e625bc48e85310be243e47c889610976117a0fbc393072e0e647a08f7308523dda00ac1f703de00520fbc1d90b6a139c19c801f059a20840fb85ed06c5005625985b506720764273801f002a20ec3b0818d059a20842f681f6802b12cc3ba8f390ff6260c24280148ff7076425986870c7a17c424590328eeb11f424c81d909661dd400a47d98f2e194a3bac47d0c7a17c434390328ec318f40f39428802b12cc0ec801512160bec472465b87161d8432d4015872a0e648e9881b03b212cc343863d09ce1354300836d072e17c400a89770fbe260c32d84110e623dd47b1877b07da1c0c4b284011321005625981d90be20e541cc91d305da1a1c31e877512e605b400a94290ca6079c3d6801b0e222f04405401588b600523bac81b096607647ad860f0be21a1c31e94290ca607940f387ad1006006c9098403116616644b044b38b6a07641ca8399108e12cc8e9897f03de26647ad94e7131912ce2da884729ce16d442384b303de2662259c98d094224542da88470fb20764259836d0d2211fc728876b0eee1b4c3ba872700360c847cd47758eea230a3ecc397073218d431f928113191dd62cc859112de10044d04651894a201a2dac4e709aa18041c983992056060c443438b8822407a1b5c3950732183c30887fa83b31dd440781d9142e267432887710f1e16d40ec899d06d615c44d2436b8eea265424f880f0ed6076450b899d0ca20dac3ec86d30c1a0e541cc838a8fb31f644c4863b13490dae1b58371003622fa407c775132a1f644c4847f03b2285c25847d98fb2539c42147d98eea26544d28399072e43e4498863d06da07644ce8651142e127c1ca81e120e61dac8b286d30ae218341c5d453002907663ba89950fb20e2c1cb83990b5e203c87c8931134a18f4345888b0932210c0f0907302d21dac8b285a91b821c440ec90e891171dd44ca880f134a122c27384d50c020e641cb839508e653746ed4887803e003408e480f93122694205863b0eea265423f880f03ca470c8c94775880e139c26a92f30c0226944438989092e210c248849507260e541cc93e71bb6374c0a68d2f1a3e0ecc1d78774910f0ffc4b5839507321de44bd83a108223d7425d8f5f090e07bc421488386564cb243fc321265921ee29b8323282121b629885b2815307ac05486d090cf0eb46d444b3872a0e6430784b290c739fc70482891d6521761938f9a8e1b139c00f870c90b30e5c1cc86d3242618ec3f54853872e0e6431e863b119a43e446e484b9cfe38241438d50907f0e5c1cc86d3242618ec45490f9116520c62cc93d0905b19bc3e247df872a0e6430786110fbd206e25184a112e5205e3488395073218b496884b38c2212ca405c395073222948e988ae900f166493947fb92e6474c48347f7839605723f9c36b06e2006c45d47ef8742436a3f5c98321f224a23f3c29706ae0a0a3d3c6970b6d1c0e2c7859112ca3d1c45d46e183c2163c98d46c5a2c2305228bc5171c251506a328e128a2f3a1c1438d5a83a3074434144dd851a359a10dc4ff26f103d617780f50e061b8427540158d8a139c26a80150296181c27140159d5a0e4c1ca944b0f4e1b14273801f072a384c76484ff006a005411982530422398436a804b0a2e1b7c10d82ed05de0b2c74f40158d8a005426a84dd001a01c4205854083fb07f4016807722911e9e1c98ebc87cf00a427c83e704211df63458dc08d8b0e4c1ca94548cff13fc10846518b22163c4b58f47117d13ae28b941e89c70e4c1cc909a896724548e9897e893715a4a3841d98516165a0c6c18d12b106ce858929d25ee1dc435d83b101b906360ec81b312920634416847d090253ba0ecc1b312921a2c25987f703ca42cc3b581b31292006c456868b093e13ac1b881d909361b4a259c4b30ad206cc4a4868b093e13ac00d88ad06e20e4c328840b129a164420184e3127119460c680ab105912ce0d98949031a20b43288f391282120434584eb096519460d989490d1613ac23e865108fa06cc4a4868b0f6e1dcc25846518ca217f446844b3a17212c20d9c18d03de20b20c6c4b3129206340ee84090fed06360d989550d0e13ac0ec801b115a0dc466484b3129219fc3be871323ee0acc3358169031a0e5c1cc86c5023e1f9c49e812512021e9c4a0849508e619d489983150666427a3d3c01b115a0dc44aa8cc90d0e13ac0ec84b3129219fc33581b302d2063436287a70fce0ce424493b68f4f12cc1ff89488cff129433f41b3896625240d9893d0ef304b43f541b38fde06cc3d389550d0e076400d88ad06e213ac6648399072e246487c894109421de43ac8a128fdf13ac1cc8397123243e44a0816b12aa1a1c664801b115a0dc40ec84a10cd612cc4a4818d0d8a1f9c9da893c8fcf047c3f547a78966252433fc3ff127113ae1cb83990c7a5392259c1d912aa1a1c664801b115a0dc41cb8399093e078424790b30ed61dcc3bd921329c9076600d88ad0b2216644a684011271063600d88ad017602fc3fb84031271059624781e10d1643848b190b2803705940c6801b11a205940c6801b105a) (ReplayFast.packedGroup 6 0x4f8470348979b1a08e46da4893841208144478e0305ae399a447c209040a0b8c6fc488b8a661caa443c5fd0916194a43dc537266907460e781d08efb07843be418d83c206323d3c5910f4d2186308887a90b3079c805485383c636ea423c0bd21dd017e066805e9043018478742a5854a2082161c4e9058519fe01a867e90871a64a0e483fa5ce314241dc331296d20de0f1940890531a64a3c4825801a0a6409a90a09043157c7f0481d864e4fba161c619058508061009260803f007c6fb8e090476335a40dc1351196099443a481786420922409c817091e204a40bc835090220e2409c4891301203e31a863b0c7a4f6a405c71d20421c941b880bb03c6173c17c81c0867b1a3460a91450fb909a619e8269067d201e307889a900700bc91a47fd90ea226417d887c8fbf0814a4f945c8fb305a42d447d390460bde1048205273d09a613482f68dcf04d412488e9118e14cc10c900d0dce092a32dc08d101504d63ef8205040e4c7c09a46599bfe39aa31fd07b10a9131e29985b6861f02cc9f841358fbe0c3c09a84c70819154e2c38e04898f0814103901088ef02f475b44638412081c981439783c61a5c1cb443d817a1f621b6c32b0a660e62187c0d10b56408a09ac1ef0fbe483c10382050552071c0e686770ce24624274801d0032139409a83cd092a11dc263845920a104d63ef93a5241e08148c4820720220aa405b867b2356074c0e6867709d20074009813508f2107c187836d0ff220243f694a70ff90db63ef920f040e081415481350026462433b81cd262611e405b867b235608241aa858906da128c21e81dd0aa6240c48d895f06de18540928169090e18fc231906a8aa713a400e841f16a224142438a1a887b20bc5a8882286db1f7c90782052312081c80882a9016e19ec8d581350cee073400981d309d2007423c841f061e08241aa858912b620cc4b8848706da20cc0ee87df040a081c80889790fa6082415481cd241e19dc1aa891f2312256c9d280190016023405a82850aa625f209ac7df241e08148c48207055202dc33d91ab0b1212ec09a436d90060db44118827106a196c422436d86da248c47d892b12660dbc30a868927690db6403856906da24344c2865b133d0db60ee836d1316196447a436d82d20db40ee84a50c7a1a2490687b70f5a1d140e086d3087a4b72403c2071c0a4fc4446889d10f2196e30a865a900725f448f883312f225c431d868902d207742d488d6861f19ec187413587c613a400e84df040e0f8424a8e0527e2107c09a8879110a2d4444447df900607bc45b88a1100e1f7c99688aa901715a49f84803918220743ef88a1100622c424b836290071f7c45581df10061c7c3cb84890c76412445e48078fbe22ac19388bc90071f7c4558209040a1e8418b831920f6228a3ffc4e909ae181a3fdc08d27e11f7e10482050fbe4e7c45147f3a93e327a3efc8bd0fbe229c45082fb11811fae34487fe8fbf2304450820906b22074274801d09ae002c304811d022a17f47808d9c892f05fc24b47d98d263ada00ac01523e11de628f825320b11dd6221916c8ec3502c3e2470d8b42517a381c4ff09e2385a326c03b00e1139e43580651021138e2438491091a305a26ac1e103be077450544978412081c324835488bf077c0ee87f487db00340e980cb019e058406f815c87331a5c94f4397a25e50221cac3b11e210e4e68a83ad1a350e2e1d783b31e410dae0a68260857318541c541f78b8233fa0ecc3fd0819063624693bc803f397c675401b87663a5a00acfb30825003600a81d9072a0e5c1cc845f031a003449a899921f2263400d897f0822101c4d092f30a620e847b0401b801a06343bc8998801b005400f800d0922006c0fb801f001a12440f7883683ef1214006401f803e07642f88687031a117c25284e709aa180400a8395072e0e6449487f30fbe43e44c1848522160ae43d6885907da07dc1f08f7a803f063400a83970732003424287eb001a1214326849103b217c4343845f094a139c26a8601002a101c979801b06d6261c2c7853119624ac200dc397073243e424b8828801b006c0ec85f109ce1354300801f072600341cc81ef023a138c25d906c8ccb12ec7b5401b83b217c4343818d08be129400a8397073224a43f987df21f2260c31d86530f661eb43cf88591ba2166445d801b064e239215ccf6b07c23dc20c6c18d03b21c0c2458e510eda1e5c8f2869110a6194a0c6c1d90e06122c72887770e4e1dbc3cf91e5002a0e5c1cc885d031a0ae42ca88fd21f2241c900835910490ae60ec8703091639443bb872710ba0634273801f072e0e6433290f9057119960ec8703091639443bb872710ba063400d87710f1e1db43cb876f0f3e1dac8f2869108be129432986610cc6199431d883f0e1a374419488608e1b447438689870f76223a381d1e5095e139c26a8601002a07641ca8397073224d487c898d08fe39443b7879f102e23e418e8327122a06348e9897f06b2104424e8f8488bf076422f87030be225bc3ec89988e07117c00a81d9072e0e643b0877512521fcc3ef8999080243e4343899113061c0c29884a10c763f0a3bac7610eea1f667a381d91186100c2008813134214c494d477583b21a443b08f47072e0e642458e510ede1dc43cf878f0eea10043ec90f906d6503c4c347d9802a))) (q (q (ReplayFast.packedGroup 6 0x12e1428135017607941339099021a0d5c465891b12661664247902d28261dac3b690210e7a40748a8877f236e409404780910f9a04d40fd804b00061bcc81e914a821b079424f813501760dc43e78937122e166424b893f12ae233c0b58483205a1a2c407810d23a1099e413849706ae2114415881321090626088804900260adc09a81891122249c41c8093092e07748a08981132e1adc0b5881303ff407488641898032004c00580b50222012410381e5031220644138497106a211424d91d08313079409a81890362024c8a086b70d7640743b8902d03fe246ca6d881b091a04540c741ff892e262a0d8c87d092e22320c4c1e5093e04d405d837102d6120c0c488850f92166444e8875205a1a2c8e8863b021b504c900876b11f2388c2a786d30bf604320c4c1e5026a024c3f191408223012400982b7026a0dc43ee87f90f8e20143f881e1094a02fc2cc8497100205ac24181890fca20443f4902d0d16474431d941324021dac47c8e230ae615b4369810d8bde223c1dd8111021a144c0ff4189892e2004241816b06ae1fd440887e90d32427490082e11c45012600982b700921f7415a8804809306c41428013067a04d41b881fb0176118c24f81e50a2a160c9f8808d01b61ad435b86bb20421cf480e8771067605a4187902d25ae1a9c0c4896d0fb60444086915121b6452c02482670b910cee1bd8135105e0cec7ea87d28a2b004c95444e7826a02ec18c837d0e4a1af43fd80da88c70adc19e81b112c6004c41c87d5132e238446d8046867720ac88e8814861f07ec47a87cb22850ad63f484b7102106c6009833906cd004e19e82b7026a0c3c1ae83590026204444e893312da265c13281e522961bf435e904d223a139a009c30f06b20d7415b8019026a0a6400980d30362118c4b18891124e2384132914b0df61c4c19d82b505ee2422231c35906ba07b41b98209040a118c48d8651123e4ccc47d86550a2a184449746558c76248c0ba8fbc8ca30d641ae846312361a2c09a81e51061145609a85990d16127c1b886d30ed647b2231c4632196234a231c63d0d16127c09a8371041208142cc84630dfa1dec8a582650ca2222499985148ca313a426b84e509be201a231c68b0ee647b20d8c1350ff220143f287f10d1618f4132914b0dfa1bec3b98713178206c425c430f867a0adc18788050fea42142458810861f0c3c4ab8bcb132d0c3e09a8209040a0c3c23081e50d1643d449b88ff266620c449d4461826a0824102894512c624243469333182a25d439287450fdd0c3e09a8371061e25144b1868d094a16648948c150e4a1c7438f874520421e5c8a8914b0ca2249c1ad8463092e224431a898105161b4c8d3846110151946909861113250c3e87a81e5026a24dc187891706b6125c440893f23e647443b5877120421aec8a5828b23dd0c3e19c83610b060c3a28ac89d0ffa21e219ec2b7067a20f409a8967131e267c345851512960d741ac8895125623a431e826522961bec3cb88868a2b263c87a899e867b202415b898f12ce267c8db848f0126421444a894b06ae23a425b892a856f006409a82990026034c0f784072806259c4cf8809107a077409a84a706e213a400e801909ca0cf41b981f90d3e1454495863d02d20adc0c0864b03b61a0c08f860d0ca21a1c4cd42b783f20dcc474899f094e13a426b800b092a4b6c30481b52305011e0b481dd094a04d405d837103f6036c36686b50d6e4084388873d203a452c81291f722a2451c0c48267008e0adc24481110b931a9439a80788a2b077409a849706ae261444a816b0912024c88690bf22810cf6474899f101220f40ee81350b3212943eb837106c6252c24b868d067a261489487250e3a1c7c31d8489011e024436487310e8a40843cb86d30ca619543bf8fe3220a436c81285150b921c5a46dc08d2845233e09a8599094a207c0ee88f506e20da41b188cf050a0ce424b868d228a236c392871d0e3e18ec2448bcf0e621d1481086d30f2e194c27a910521b6452c28985c9040124b616f8248925307bc402492583de2512490c24d124d2476452815a8deb12640ba86f49233016c9744915864e078c1cc49138126449a487c04f035d242e46381ae920f02242b2827e8deb07ac37a4905819e0082481c1e5285124061aa81db054242b23ecc63d0fb123f60b590bd24ae4dca47cc16b03c211923c1c1e521690d2e1a583628e931d243c1429f8b320a7a476d42119be4dea290c52114311d3631784370e9a1e723d0c327284a1e82006c00d298923960068e5291bb0034a6448d9801a463a46bc00d2969037e00680de91ab00349eb4641801a1902468c00d2761233600693ce9193003456c48c7801a4572461c00d17b123060069116917f0034a2848bd801a37ea045c00d0115168e00685a28953003425445e5801a179245dc00d22b522de00691f8916700348bb48b1801a47ea457c00d13f922b6006900891570034822404f801a013a3dfc00d0f7d22a6006907c8f8700343e148a7801a3eba452c00d1f59228e0068fb08043003401044ed801a13b2450c531240d227e2d886670c5115de327857691370814a2e84d711360e74705489b8ffe386c102945d086a519c0a68d8c912f0814a2e8c9f1136052c44b489b840a517464f814b1b3d224e08587ff0412224c67382391133) (ReplayFast.packedGroup 6 0x1f6e0f880c503b518ce46886328faf14142a147d586823fe23e9c56b0e7e4c4a3e8c4910a8d1f3e02c805503b51f3629194d526bd1f2e0c981da8f931f243e58de5085e373a3e5c423084a375a3e4cde11bdd1f1e04281da8f8318f489047bb817a163c8ab47b99c361e5677b82451a1918063008a050bab174c2ea85bf0b8a15aa3bdcab9153e09241908aa2894f129c480473f894e2462290c4a70a41006625380188e6b129c4874717894e4b62389c4a71b7d1556253855488db129c23646fb894e533a379c4a729ad0036253800c836b129c0da46e7894e4a0a13dc4a704f51b3625393928d93129ca2046b7894e46e235ac4a725c51aae25386aa8d4f129c46146a5894e4df22efc4a70bbd1a66253914c8d07129c50e465b894e32d232ac4a721b9194e25392fc8ca3129c7ee463f894e4bea30ac4a7229d181e25391c68bf7129c45645ef894e4732027c4a7009d0a9e25382a68bb7129c7ec45cd894e415a2e4c4a70f8116a625390028ae7129c7e6456d894e3f2a07bc4a701ed15ae253868283b7129c0ed45539e0a51822a3c687274114fe0f4841702b91456195909c8a27129c48c83a68957136c2ed8315280e1e2a253c4a70956116c63b44e780a2094c87944e59fda00b491e449789b6125a24dc16b1c45125e269853e88c7163c950446197460e845d0445f81f64bfa210c0390239104e5d28ba709022eb21ddc28924e10df6281913e867b10841e6433b8a6214d451d430f8a0642ac30342f9891611fc59c42f7801e01c215bcae50be62b8a15ac5fd0922194a0d8c7b70e621ecc3ac85b4826b185480f410d98324c5200cc08502a251aa005d35f2331000e005800308020ffc3f4813503ca078c0ee810d003206c209ac00b026a23a2133c093236904d600588e1026a1644005943f0491002e0058401000509360f2869109721dc4100c6bb1f5507ee307935a8363079449240498412081431f400b8ffe002c404880d009206c43f0949f03f506c6024800b101220343ff8209040a528c12d814b2809012600584d709be2c1410287f30fc1002e104820500160124488907b066621a4a4f8893112d01260d887ff026a0824102804920f60c5c199949f0402216c43281e306fa1644391878f16610806104820528ba226c0a585f91e0107ee10482050a661ee4a2e4049809206c6005813505ee24342c881b112120794a1f41b185ee0814895949f10aa4054a2e400b84021ffc09a8209001608640fd81b1066a21a4a4f824d1c36381c16d8e13029e3632126c1fb03620cd4104824d05b24bc477b424d9d460b8c74f814f1b4907ee005820903f508061768048817f350c6a782d91ac501263ff800b0092137c26b853d026a02ec3ff82990412081412d941b00c20c5c0a58ce7017e078c878837c83f70bbc75182df1c0d012609a80bb0402086447f890d03c607ec2c88049237a1e54908828b10f1080609a80bb10b621940f181fb0b2201248de879524220a2c424400b8412081400541fb864a0c6442a41b18412044675a8e0905b23a72086c1e503ba20e205fc9510a62252a00cc019131d012e0f280da808f02ec3c14013891223f2005ce5d1bee0b6473240038006004c25792be800704d40098591008e02ec0058003128a265c77e92110ad215c404693f11121000e0058135008e02ec00980030b2207bc41588451dfa48442b48571011a4fc440c400b8006004c09a8019001625b4417835d06b22214126891a803304d44cb883906ba0d6449088908017004c023800303de04d405d8591108a002c1ab8827103e006439e87891662210200cc209040a4194419933310460bec420400b8b5e135c00c84e5040e002c05a85531031011e00189290fb9000e09a80130b22000c02387f90fe22044344804b0fd20bdc3f682fb1019012e0b48135017e1294104820508be1fd41c187250e3a494c8109213023e0a7430682f9062a1fb2023c003008e060c1b34049826a02ec2c88048808f077400980030096011c4b6891b11a61a243ec404783ba011c4cb912b10d616bc102949f1346423c1734047894a077409a859106e208241028689021a04440b4863d22561f544708047011a4fc42b4925f23be151c3c9860d24a6047c17c8315121106266dc8da505b23632088d12b124d04362d7810d10ae40543ef410d826a1a240ee80bb0b5e04343ec884e821b527c1028c8d211e327c3ec83310dcd012e001922280933bf432d92108007004c001881100920d5c4ab8bb512d90126001889d000620440ee8135092e024c8a086b7203a262c8ac88f48007000c3f48003030604d400985910176417c43a8357119e234a001c0130d12125c19c81350b22000c02480bb03ba417c0d8816b0c7616a2024c689026a20043f2863b091215c481787ba8007004c3448497067204d42c88371050a0d5c22f80030ff220043fa84a5017e05ac31d8489179e0e0c39f856f0e4a1c74398874520421b4c85e90db2296144c0244003892e000c244893f176a257a001c689092e0ce4001893f101e05ac2d440498b9a0802001c13501761a242c881fb1dfa484460a856b011e0244392871d0d921af43a290210efe104c818829d008a3d943798003071a4b743e84013856e004c02481110312012c4938839092e0d5c0ee8981128a265c470863b08c2204c5d5856909cd)) (q (ReplayFast.packedGroup 6 0x19760f4865c844f3f7c11393ae9993382c761828d1aa5331e6c68db7051a34fa2b3c40b0006159a453cec51c160b8c6d442f7800e0bda188c3112772229a4abc9570a85330614b8cbf050523f621388fd1e9532fe1a08296926324c46024bc78d0e2f1a460d3b9118132f67aa8f6b075e34da65ac6110f4132c608181da991b0f6411a8c5098ef05dc0754c19802e05ec9624a6f94ee0c8c5374c178ef62ad49968ab3959e2acc55e8ad105f62a8a55fcba7171e0924a228a66956b2ad45728aa915c60bec55f4131858e04c41644b5797022d5c5bf8b4d05f62d8260ac6870be618aa451c8a308a5159e45485669827021414148fba0da23ec84987c897ff1a0414b4bd98bde1bea076c0ed01ca076a30dc61b0ad52f3e037825a904f042c4134bc18b4208aa5ddc329160a2c925a8c34505912d3e8cc833696731f3c11642199626086457b4b358d2217e483a90728d9b1f7c45686cc960b0c94195824895b34cb459e4abb8d260dfa4a2c67512892ae62f7841e94f705dc45d4a2f99de2c9418f8b1693430dd44d04a1da6be532a50dce271e52091468b4a19a3fa10744a045cd87b217324fed2ef13f9285e583932d16011486290892493fb4d7c8fa83a28017002c99949a5890a2cd24d1ce81076633ca4d0c7f110b5267e7218e6e932f265c777499d891a122c51e499b8aa6478a4ccc5b9083d265e68383b11d9508e67348e2504723c624cac23d048637f24c9c2351cf926466b18e1b050e3a3a4c7c37503b51dee55c877a931b00f4329498b947628bc1908a32875711fc53d405b80b604b41d54989810e23341e648bd917a22fa4c3c8a5004203dc0ae49858ac609f24c1caa7153e2a549ba8aa4930330d463f828d18a10d4e1bb81370c3e076c1a9856a88e339241238ce08397072c22b8471083d1dee3bd8249065652ea4bfcabb15a20c8457544dd9e561374713497d8766342a4bdd0fb1d8525e6411944d21f60ebca2c497798d630941d98c7c92eb335c70683af1c1525ce70b8e0d075a382a4b8c285214e25c2433cdb510ce36aa4b8cc63238a30d2278c4f109de3b0a4b7c0331b1925b627c8cec92d71a94965496983e64c1a4b3c8ad22651fa63f48aae92bf05344af457b83a615ec1574965810a4cfa4b1c1ef06d107b60f6930692c311342b545678ace13b24afc14f04ad25764aa825692b702141404959829e155a4abd07f23e922f601e815e8c631a3c3184733814e027c45e450f969e2e445d99375177113ee27d84ff0a1e395a301c5030d32180a2abcd930aae0ebc39949558a3e196a4a8c42f1b8525366608d711aed252ea4b8fc69293147470e464386ea15ac2d48642928b159c4684895912a09ea49bc563126d25063249360927f1a6481c493d82e624ca49dc4750c9524e67ef916c926f0d2413e49358bbe4142499c155029e06ba498cba70be6300a497c1c903ae03ba495c4cf0cb524a6a5f8fd6924f36043138d82924b1cfc1d44923802e034a490c7cf045107ae0f581ae923f19d41a2831492371844a164919a49a071c48c40eb81d6038c0ed4919a72a136432d4917915a15aa488c675068a0c42155c37905563f1402a8900910b003c44248ff91fe32fc1d98d78921f1cfc1d2490d87523472484c443265d240e1f092da9203173411748ff9ade35cc1d88cbc91fb10c43e448fb8f9210d483646438c8613b2442c0051109186e8a9861b09d920d641a8c0291eb1844474c31d25151fce6cb87f31c423932470c4e10501236e0f289030cc24a32323c48517f10d5623f848b17fd0b1616283550c8e13b2469c1f30ca5233e6bd8d75075e331a465c8cb086210cc78d48cb9e2e10d479848c9885e3722461c521074d22b630e861909d92276466847891370cd413048998aae1ccc1d98ce6912f0d1c1af4895868e076a449c401074d224604080d2911f3db479e8d23075a34a200dccf5111e006c67b488f875a0ebc67c488d88860e92444c13d0292076a443c07d0169155610b83d90c2a0c2c2aa84ec910b0044464405980fe01648bc488180a6337ca68405980fe176c0ce80590bf521f60f48fbc90f303ec406487582a204fc352486ba3820066040801890d3054409f81da90cb10041d1485b82a605040ed4857918e076a42ac0fb004121260b5863b2279209e4138898908b21146a384ef1a89211627984f91b0d210616e82e11c3515863208560907b22947f2483989c20b2241ac31d17a120ce99d8afd102e2c02417c9cd13960c844ec47ef8c8211ca36cc7ef1459083636c820c90570d1c14b482785c63c02411ce831d9d207e70a8e8905123bc240dc4fd00624a4a40cd1db1d6520560168cd3005a4a12272c28d09c9204e146854f292506462a781909023021c0418650901f1a7487f480d8c2a0b2a405c7c50a36150a2b0c5610799202623881d08fcb1f944e44807a8e60e02402c64108f1200620385448ffb3bac8ea8d5b1daa3b9c7098eed005a49aa3fdce131b620b5c74f44e580ee13923fac29706c60d243fa47f986e61a7431f47f58ad60dd41b147f39b2e0b8c16b8f088fdf2a545528aaf0fde2aa23f8c17b02ee00823f7d44720591fb68e1848b1f191fa655493d9153d1f96583886115f91f8e2c88b3081c307a403388b703b6030407088af035d1f860e391368fbf0ddc09581da8fbb1a440f280651c75) (q (ReplayFast.packedGroup 6 0x20d641a8319064e2f6a72cc40708b522b645687c48f8f02043e34e5780124ca2721c54f22050c6e721831b04920c8c57e4e53a72a2252058c0b101422292712c13d07271a948bc438b81f61ad2123c24707160e4a678c1e3282911b6222846c847733c411f828b04752c9e593932d167d24361a7890c9b872abc5508aa9109a21447128a2c9a2f357c1d98cb89a2726fc84e89bc937726fc4d389c529ea26ea674c9bd265a26fa464c8cb1b8623246e64395939a4cb44ea42479e320e54689423b99d2091c11d8e5a84cb28ac1328a308ac3159404485610c35202e40592031a2e394c8b68d1c9ca72b6c8cb4d179016480c4b487c50ef6202c7948d1707663c52719c5cf04760372493c2df1e39202e4b489270a0a3ab4405877a924f25a4756877b124e515269ccaa9155e28b47fd8aa0924f10042ed48d98b422362405d07f101517ee5718acb064e2aa202cc5fb124e266c02c8389150e2a4481d8e4103ea1f7c72c4a2f945e34e26fdc535168135fe1ed92da8bf717ec6bf83dd079535fe2fd8d4b8b8215122fdc059071240ec72081f50fbe38cc02c81f502c204a4720815f24ce17ec2a0492790020162486c5630c9523a62e68b388bb7337c6a5405980b2399c02c836889bb0104329405992d213740f981610252406c02c83dd292e243226ecdfb02be176c26e81a723aa22f65468bcb150d1fb6546932d150d13762ed815f1f3a01646fd81a703560d643028ab50fda13746bf848b15d5176e47485db1ca622f22edc8e91bf6176c5468a29150e249c4d945db800615042ed91d4924f123483348e982be39a402c8e411bf6042c80388e90e1e394c0468541151a28a49b78a9291d3249c5468a91145223a45414927924e1814a1b48e9952618440f088e91501249e5718a3b15ce270c5358aea89bb13744938f92917b37ec827812b1cad176e720815f0bb601fc0f888bc9cd3100402c920312d239a46fd8e6f19be465c8ea8e6a9cdf1f147198e469cd74cf47644e47951a2a44543887f150535fe7c58e47051a35fa734c0591cbd399e7ce8e4c9cbf0f7c1e54913817a244a72ec51d07f901662a285c100b139363bd8eac80b315147268dfb0b5e01647438eeb1c2639746ad40599c9a39048688e5f29323e74205815f254601643e2851b07520f7ca2a4e5f9c9639346fd8e569cbb15446754e579cae2a445438e5995060c847564e578ef6218a726ce4d0a89394e1038e4102be1c3c827803d00fe2292726c5c102be390420585db1c9614ac6fd8e4d1f3a394c8ea8a91150e2a2c514860f103b20745404e53a932466420091909c9b057c720840b0bb6392c2958dfb1c662a345488a87266e2a0a2edc207007a01fc91688a50bb5392e0f9948c9c872a44541831d150139060e390ba8fdb1fb45494e3da986270a71dc51d124938ce3bd881880b3102c951805921a243ca5ddcb0517762c0258bcd7b06bd0c6e194831b162d389e16a82489c4b165c8164dfb9bf63ab2711ca8d151e2a2474a8a289c43263c0ed4dff915a0c4a6a5d37b07464bbc2928312924f531c1468926996f16ac65b4a1b88164a8c4494471943611c41218dfe99c333841d88e3c996f0344158423f847e32dc123823b1a9535a6282906e9a93001c7dc413382661be265dc5b926d508fe6b48cbb047e35221a6c34d0301381e16f8e129bff09046984dfd85663f7a6fdcd050482384a6fcc5d926b137d60ca87ce889f45b47eb8fa9089e11442938e409be7164472c4de585aa381a6f0c8fb059937769ff8c1a8757138c24583aa9a6f138469b4ddba3b22b8a6ebc68b25792dd65ba8eb69ba741a4719401394ce2efc5d380131791373e2c792f69b930c041a181da834b06940cd81da858b05dc1624d81834606640ed4cb1908223f6a1b824891f703fc65847c991f61f2421988fc9a3f347c6c04dc18ac60a5a6cbcd97052d36fe551932d15512f66156931e931f20245ec4103820603fc4c782c89b770b8c7094841908238246d382e31d6936ae6d38eb505b63a726bdc3411c09346e9a98d7b1a35348e7048da705ae3a72019cd23006600bc69f48419082363416f8db89b4b383c1718dac9b07360c70b4d9784de0d8a370ca2d154a2aac3708aa89b2732fc1664d839b6a0b8c77b4189904e062268fc5371a3e301a6c0cd1f159935ee9a98ddd08623e5a5d5c6631755245e1bb89169af3414484d4d77a19e412c7cf4d7584ee060230ec61d0f1535ce2b594bd1b2135c602993129adf108c7c04d679d6a369c21a8ea49a8f14241ce4d459dda3af42178ee69a6f134c2c34a7f9a6e28a219dc33b14fe14dc51c4d37951a2a4ca7a8a849a5f28e45748ae129ea2b02694c8ab055d348e6a9802b1b51347e29a8531159d346e7ac84331ea5345670d84291c2133e681b85cc855b48640289217018a0ab23c8cdb51c2e0b5c75046a98f221aa403c4059a49a016247cc48311f133de248939a923304ac9ee41b1890a06c21f6c1c707d9239667988e48d4f07a435345e385422462255c5e309550eee27c83ba91431a3c45048d9a41e236246bc4d111ad33d634b90d88f8733cc3e14c8d991a319a5a8c5e116a11f6e1bc87da825f04bc889405f8252017a679d3a50005173610b85cc899b1fcc26646c583ba1b120fec38f03f933be34791e099db1a3c8644ceb851a524a669c61f26cd) (ReplayFast.packedGroup 6 0x1802086c10d19fd089e113937a94f33e647b748d386e6234a1d5c3ab14f1120e56f848315c50b0e161822311b938862f88a50841b00b41064e1f95e64cb457b48e5a92e34dc4724df78fd209226f5cd3d1e35379e5808b07295a290251bca371cc907462d580d103a108ee222823a91830ccc4e848ab91563f12112d1b1044a19ec4604dbb98364cb46034d258cde34926cfc1e513e934ce0f2939c877f3efc1df4d2f91f60b1a65dccbb1ff1345e1718cd68c9b01443264cef9f523e7c74b4c7787ba0aa255fd359035d28de6cf82e31bed26ee76f8db3085a3bca4a4cde71f1a10b47be493ba8f634ca499c8b30461245e93c84db2359226625f86a0888f111c2228e2086070c0c1a2856a85530aa40ab8898921f0dd416348998c0a0aa4366c14b16511aae1ab82c886a30d8c1ba835087f736ec6d8420f8bfe083a154c2a908120fea31aced11cf634321fdc63507c20fea256c4ad121d1a0e68b8d528c6b0f2c0a7814305520f940f883cb19fe24bc98c80ef0e7e12b42c28f37074a136c22194ea8b770dd463b43fb85520a5498c892f0a0214ac2b483170a8a14f42dd851d07f6143c355863526960ccc499814f21522d442ab8abf265a2eb46f58a628a1f0e1c35043fb838a24bc4a481f12696056c85486a11cfa2f5a154c2a90a0214f426d903907c235141c2c14f26390aa667f858505510d460ed834b0ad50aa61548293000615a418b857f07c20f4c2d68f191e1251741a8837306ae0e141c3835d127e1b341ff92db122e0fec70f845911322a7c28786830491245e48b89fd0bc23fe4972893a8d9b28dc79089bb1a5e353c2988cef1dee4e2c15b43518b5a0cdc1e581550d9a0ffc25f845906a11b36001840d0d420fe436649fda66627f278ccf0105530a4c2c282a919fd1b3636683368d071844341485fa19e3c62066c85f019a03441d24f21a9223bba78cc2a919be133c9b64f159c36399411b8d0c9e2323448cb4f0f80ae034a502c501140928f6a2e82ff031128de5168aa9155e53d45504a31946228f48658a369a9f2bac571848f1475172e2e58d4e9e130aa49af462d8d2218b2491cff30ca6248c08e49618bbe258275dcebb1d8a109475f4f0587a63e7a780c25b0666493a154d0cf19be1f0ca4e82a881371444012809b246937d610b822907b237d47f94efd904a3f12759ce151dde0914683461ba08219f430d4e9d91621c3a341c5310b664c84318435186ee0e8c4fe868325de0e9426d805706a10c06180830303a30d440e881da9d2f4d7c114822b00aa0ff2741c5311ce9241606589048343521419b41978342065c0ed4961a0ba11a44b08e7c9cff13f42ff821486a3076c1a88de099f333e411643fb858e1c5c16488fb07f64f0273ec5df20a539be8eb8ae89cd73e1c7354bd797ae3d32735cf49084a3d62734cf971ea610a47c14d6f9fb64bd25ebcd6f085e2f5a6b7cd6f1ea111fe23f848b1785399e7eb83368c3704b4229866f0c35391e723848d091629b2723ca6709222f2271ec5330b653806299900e94fb05d423a46478c8e301253cca7d090a29e20ecc3d303b1186e33a867b0c35349633a867b0cfa186a081c10305952f5e2128f448d4f08943534bbb97765362353c12b0d4e4152538c4cf09b2136c95989668a43148455149cf92d20d823bec19520c114865e58aa884bf273c8488de30852375212ecd251c023cfc1d88f588477190423d412f825e08ec12f89690ef908ee11d81e9025e29c412e8059027a38ac0ca89690ef60d841bb937b0f8a247c337852119fd29c60af823b247607a483087e11f7a3962537c083115d262e5eb8c0a863f0c7c4c54a018bb61dea4bfc9690ef5207690187c4847704bc12f896904761df62c1881c847f124451b423b880e04bc12f89690816000c715823b0b0215f44568a2f19aa38f43be897e847704bc4b48e2b04be399c20592030f8a28bc500823f1f320c7c11d8093091e2f2c508431f94de0cac18f8a709c7b28bc71e80931315099e0f282669403102c4c58e3d1c8e25fc049877c847708fc11d8365068241ec7cc908514de024c5008323141d399e1f2812f04be25a440ed2030f8a1dec0978e2a8efb262c71e8f6f09aa099c0dd877c825f101c733812f08b64dec40e896906b6007c12b8c169ccf04bc0f49267203240ec71d9454825f095c0974e5b906a09245d38321171d219622d8eac90171a4499186910c511ade09686b681030204444412f9016170440e896906c621940974bdb84de4042097cbdb20f604bc6598cbe99e30fe42894865880233c2405d23b12d216fc2e2860310162f6c00f89d103ea513c2fd884117962a8a405d23b0b7e171430185c1101614744328443205533c67f98fc097b71deca274b179d7e341c1d78eca903b25a42e0852b0816207400f8257101642ac8578b1726f6396258bcfa50ef63a747048eb505b2092454f8aa319e226da40ec81d20c248ec3f0887d1cb2057a40ec9690b82102c40e8bdb003e095c405877b027a05241bb907b07262c5ca6c4bdb82be20745ed896904ae1dea5edd37b13a207d422d4b1396422cf41908b12903b25a42e0852b0816007c12b880b17b604f40a48e5b06ee41ec3e28393162e18345438a91103a28a272dc40b18ce0e4c40c84071c8d2f6e2e082571016369c752842b1d56513c22184012901)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c29394530962010c154846f052e118c1f444b187ba0f3c7dc829700122664141431f855a031c205845b01c60cd40a780c50182075c0e981cd003601bc5e794a329360c7c02182a908de0a5c66083e90212118e20a92a6863f102ca4d83dd0a0a4fdc14b88d1113235ca156d29900350a1e95d8fb91c0a13449ca40eb83e212a455c401b803601bc20585450812006c0ab806f01d60a1c1b9921905590a1e2018286855b102c68c8f39145e3ac2143c01b081601bc0758d1908b605040ab828701da039418f42878816327c71140eb8036116c0a6814102ae0a1c995866f00d603a44b880ed01d603940f8840b0806118c1028cdf02f612a422b82ad26d617b2231c9711a56225470283e117d64c72143c403003601ac074814112e203b4075845b01ca055c037840b050e0c7e1028cdf02f612a4156829fa9523f7a143c45b029a055c64f8f39050e04349b4831f14f242642468ac51a3e118a143d317088642a481540eb87ba3ee470284d112c9029e4ae8260803703ac053801b01c60e240f893bf007a234a053c01b07be102c053854501d610241f184031c5633fc79085db1e7a29e2075c40901d6006c14383310816029c2a2831707be346414f84b128b90a7e5488a8114522cd454640eb8036050c143840b014e15141b980eb0662038c18b83df07ca0a7c258cfa902190a7e1b981f11a562254a24897b0766516a143c0a7066e006c0a1814f011a0f7c93a80eb0816151420483e30806116c98e8df92666337c67f40a7814e095c10b83d90036038c9e481f1131a1cca053c01b0816029ca5890af0aba053c00d821f87c64c72053c2610286096c19a8287043e006c0f8821707b21a9410280a7004216ec1af428780363c041ef8cfe80371024258840b053e15140e281f101de056406380c500364e5426c84d11e6e488467f401b83e212c4205829f0a8a071407780c30182266c0ac80c7016e1d2c00d860513360a1ca4b8f368037102c06a8e051c72006c5468a8914522a3c1cf848d03c21a546e7474b8a8a48c41ed83dd0082381453d88551a322a34514848d1c9d12c6205829f0a8a07c407780c509624e5426c8317018e3cdc08681f101de031c06284b1272a136479b840b053e151406180c1250e51742688907040e4c641ed8805146a265a258c40b053e15140a784b10e9638143a9c3e118211d2e2588317053e07c407780c708163a5408687cd28b912c60a78317053e102c1ee8e051a321c1c30284b08e0f102c68c831703e203bc06283311e563c1c65b945d151a2cd454844b19b06379a14fc1f101de0314205829f272a1364268853d04c207c4077829f018a4e5426c840b09a214f419985e304b50a7e2048f4503e203bc06181c502b2042c22d8233018e031498c892f0816035413082570a563f0491f94b1293642bc10b851f12aa4fb48e48fdf11da187c8e98e050566103c9b590010d0a058c65e847d053e09245838a41161a17c483b866122410a7e5a288cf086e1d2c3a9874f20421c1c3b782e909623444595829f15ed32f67a08cbd1e8f470c5a28b0c9e833d04246848b14a13d1619a836889f73f04780416389f6058a7a0cb3f0922292a79fcae1159a426451c4f3d891a0c7a79dcb07148242645804e9595122a345148a8f1a323a5279cd37b08b50a1e1438d0f15013ca68438a809e3f192478f4b1b86422c6a4c0c53113013c7e8b991fc90f7184443d4f0784923ca45404f039a4a115a77dcdb50766332a542ca85150139cea2a92250795027e04f80a711492c5ea268b170c9e18d25eec319064e2f7240bc817172139be91280cd1e01372e2a288fc8037337447f8d110035346668c931085b70cec7998dcb05b63bea6fdc2351ce534669d38dfa850f337400d828711fd343e1238cdd05be09725f4c249156a4cd4516433b8676343c29a8537183e2fa425b8c1a9a1f2ad473784b7272e2b0a65bca3f1452292c5279327148511be2058e9d040e0da41548296867b096c1028e9c856345b41588cb7265d0416082808708de0cf21a6c3770fbe23ec1a646459e5a34641d88f1e85b324ec16c8f071c910b6667082d91a1e0ec4781434d810a0d32239d1fd20960a0432284729e0f0b647834e4f9c9e3e5c16c8f0a9e570dcc98c8ffd12413ca65768afd264e2c1a41cccbf1072330255dcae315962b8455d872b8a621caa6ddc5370a6a36ea6edd32d1bb529ee86294491501256e8628f7f1f2210b46f442ad80de485c82c82ad0fb613644ad417b82f629ea78dc37507ba20ac0764f19955a0f7c8984f09a7fa29da10cc21915193b7e5048a0b09022842381c7031c1613cc7604ed1a8ea385a68bc21d2311243e6658d171a192036487880c9d2f3bb474f82d91c2539ee21784231dc93076580909d160d2a4e4df848b13892a165428a9315060bec5484c0d8bf23072251c49f094612946064d299a5222b2572c78b14e2485a11fc99d047e2b92559cab30ef6427455a4e6b87ba39a62c182a89b3f367c5d34d298aaa259a5dfcedf08523bca56fc2a1112126067358e6888eb0f841e9847488ff11fc5e48485177d0b166798d28803b0074162497192e226022f1c1cd0bc5235e67988d690ab082442a47f581d21fd2134c66104d1129e1ba84a6928b19ec4a241cb8cea072a435d0a710d5212624488488aab08242aa46018a06) (ReplayFast.packedGroup 6 0x2940ab806f001607bc000837506ee0dcc6468c16814b002c055892f0003002c0558000813f06542b640018816027c2a2806f013e002c205930f0182030c00094a3115d0006005806f261e03040619319018e07140f886d10466027c0c1840b01aa49dc3f088c103d618147e08317269611f425d83db29360f840b193f3272a381460e8557168a3ffc46780011ba5027e00580ab013e002c07280a5032a1942052c09f014a002c1ce83db09ae105c07040a5814a02a63028b28814b002c04f80e50282216c0d288b709ae13a4304931c813f027c00580a502360464054922109ae3a72054c0a90016029408c811b0ffe3a72054c00b014a046408d80a900164c3c74e80c709be3cda054c0ad0152002c052811902363a74102820928ba0b6442740ad8016029408c811b067902a600580a50232046c0a78403261e22c419e8205163a327c687884e814b07c4a1c800b03e2029483093bf097607aa052c0a9014a050c18b800b03e2102c9879319018e07ac25d850f0dea0f6c22d80c506b2043428984490159031618b833706c2043430f831e81530294005840b06b602a41ae83371132002c0f8930f2632030c06381eb09761bd422d8cf92666187c7fc91d30a2602b681b87d2814b07c4368831700164c3c98c80c3018e07ac1ed84fb0219027e055800a80d70c3430e913280cf13e48738c268037085c12d400b803631d403380e500d607c4329800b00ce006c037840b0c0a21046e540678016006c052805903e2058403393c9013d029605680678016006ca37400b803607c40058067243a14141ef92212871019e00581d7003607c4205806701ca052c09f839d03b6134c26b850b01d605ec6f087f312b5019e00581f100ce0f7c1568041014a03bc1ef80c5050d029600581d700ce0f7c2018409055a1c1c18b801b03e248842679231008213743608de71e6e0b62033c00b0036019c06080c3018e2ab4071804110aa0f74910923107b60f3c2678f3705b21ff2033c0ad0e1d002e0eb840b0a8a029409f80ed01ca03a400581d700360b6c198813f0296019c0f8840b27c60d7ca2587fb1f52534486288951da10d7e2058d191dd10b6e0eb800b014a04fc076806700360d7c0bd817f02ee512c26f84e9083e399c1d440a58816075c2a2801b0795002e005840b055203a49f880e503e204fc0ed814b00360a5c04288bb0bde0276302909a8017006c0f8800b01c60274052898d123a481481f84df124a5152005c00b0816075c2a2400b8e1e0ab47f981f10da2102c15481d70036073406080c7052e3644005838711863472005c13b003607c419b800b095a3472156c1f1003650e2005cfd70faa002a0ebc1d707be006c0eb81f101c62634037815b240a04a4737945483af0ab40f8806f0da2006c9e693191e3248fc0eb9220855b100c00d806f03e244c436880c309f651520ebc92b04b5029e2418a3a809317e4a55401b8036029c0eb80ad0806102422d82ad025a102c2a281f100920b6c1bb8f390bb63f7c8e98205053e041c3d788bb13350b6e00d80a703ae02b4201840908b60ab4024840b0a8a0b6c90b8c9e85b7029c0eb840b0a8a266a156c12d03e20de436880c519e612a4440829f17b209c445d85ef08ae19bc33a867b0b9252f2024c40908b604b40eb80a708de039415682ed06ee287402484a9053d0ab623780e5029a102422d812d003602b40eb80a7055a0f849f882db06e612a424e42db88de01ac03380a701ca006c05681d70812116c096814d055a0f849f889a108fa2aca156d2170812102c2a282ad06e603b4302835727c62ad44ce852705b62fc46f782d31e190ab62048403015a102c25885450ef618141568d1a8963102c1ee8f1b073a0a5c26893eb182603b433e86730fe911be204845b0806006c056840b014e15140eb81f1263203bc49793bf0182030c2378f390bb63f7c59c885509b242a40208cc11a1e15a472390c50dc111be00d80ad0812075c98c845b0806102c053854501aa11bc1ed83d107c212c49958605093a19b423d844311fe33744478d0f09ca1b62258c0ad07c20f6c201840b113212c2237c0a7003602b40f880ef018608a420481d7277e042c22d8403081611bc99586850c0a0d5c0988ab5133a149c5188bf121123cc473c8f0d02d20bbc55845278a8a431454f8f2d1cee0bbc785446f815a07c407780c126321024201840b0a8a11bc7158f21133a29e2258c1f101de030c060892f0816151414b8d910ef6230c123446fa77e0f741e79221052e133c6c8877b1e6e11e451a864483af18140eb446380ee4d0a19dcd1f1b76376a0ebc01b081631dc0eb431fa3fe247c3e941d782ae006c05681f101de0304204845b125e100c0a181d70fb6102c0538545029e0c5c14b8d91063e143c474945d06760cc43f383570262157c673856b0c1a2fa219dcdbf19ce0d041b1431f862e029c00d840b055a0cc41ab833b21890ab66dd8f3f1a3e2e7455d41d7839a055c0f8801b015a03ba053c2ad018a03040eb81d3039a006c03781f108160c7c0ac840908b6098412b80a72936147c7ef8fc701f632cc660431f88120ab40718333066a031406081d3039a01bc22d831f07b60f840a7801b008611bc41c8109082a127218fc2ad018e102c22d80e306660cd40a780c50186030400d806f063e08c466f84cf09b2)) (q (ReplayFast.packedGroup 6 0x2f4252861106de019404b87a50f361c6c35e81c120421c4436983b701ae048c0908fd5067e164c017808f04d5165e3ee886127160e345ca8b8914be23142cb47f9935a27c44db887b13f10c060328dc2855722ec205830107c644743668969055642ac8578373028e4c72180c9690d9a447485590af11760aac7d08cc9086a47540a78cc68557141418085430ff20d2415548bb81a60924a698afd0816272488e8a8110c2101c583487988023f044bc427d84fa0a042bd87c686034c14282854320fe1fe499c898505570f7c70240d386e61a742df80d312d2053ca69887906e61a742df86031d2d034e1b9869d0b7e4474a69896903e6102c45d871716a2203418086150682306400882ab0802034a45dc3730d3a16fc30181888d9b170436685bd12d2230c407814b07ba0dcc34e893f16511b3636685bd06e61a742e0893f12d24474a69840b07ba22ec4078bf101c922ee1e585ff11751b362de83730d3a170449f896907ba232c36683ca9197203c88e8aaf049217c407248c3a9a64474a2e8fa912d20c5c1ee810c9177052c0c442d999ca0b6245bcd99116e36742138e44916f10942198d9486770cec75848b197260982292c55b0526523c729445388a6114429283a6915307a448548959bf638da025d21b0095223e22d815c910309241918b8e832300044e3406780ee309c0c8854f051a07ac244806690bb2214038484f85a23a8a3ffc3330591173612c85cd28351ff6624842b18e51fee0e681c7035d1fd67ef855526f51f6e6ec8e5d0a7906a60d48deb1e6106a60d48f2508523c5a0d4cd3d084a3c4a037c7db07be31ac0378c83085231cc0d492628fb70f7c635806f190610bc63c46e5907e052c646406f80de1f6c3728c668fb701bc1bb83730ef51b961bb86e507b2085c33e8373034101be03787d5829e31d2037c06f18651f4e70a8d5d051a3bc217cc2f9134a2cfa3e6c249172a0c845d647af844622b23d3d3f90a06175c454474b8002000c05847339fd61cb603b92368e1f0004001804f117d1c1e26892208df3265411c43018c2a0c0237ac8cd083d1066000841f083241740e292048dc317a49d946d98d22019489d40999fda1b6c35886d51f7e00b42a780770786026422e92c08da3071c0e9815c8d6709446b446738a8a41fc097466d805a0b7c12185090996440a120c4fd00520b7c12082128ca70004a4546458a3a52bc914462d80a20aea30ec05100e10e4e0a483928c13000408c8e56872700047124087810e216a0d1c1a319e23602073c037269e0bdc0738654828f069c0a3813b072517fe0e2880c8bab1f3c8c545c9a6f64d7ca1045c7972e44545d245bb82324c32272c6930c5508ae11586f90b8d10f65dd8b030492272458084e508790ac61588f9e8adb232c6e389511b99157e75d8e7b177d155e2ed91d283d700b492481ea8a4f00b40148cb88a1313f416f85ff042513ee91a86b324e113a634e90a489cb27240328a8089bb085c1ec8d030cb5135e284850709670f846a243018602040a258c26100b112b67ff91fd23490df68c491908137026c525837d080e2932241c7a50eba1cc4259437d8906293c347853106f9120e04d8a4b0b1e120a1bec09b14960df400089a90b6e1e343c98745149e12c452380bd20ca292471084ac8963026c1ff8a4a895b1cb43cf83b50c520e7c3068e34895317ac27a8fee88df085c8c4437d80c200044d4809b14960df452680651452293c2378a4916160c5c19a8449148911be1be8a4d149e026c2378a4a89070ffc523446f87fe285452344498e5620da1bec00113520194514806114a200044d4911d148a078c04d8a4b06fa2c2c1998a4f148632d4520437d949e292488e8a45000226a48e78a408137026c526844906fa534c52244498892290a1bed32d149e0c9c520409b949e00044d481e527021ddc3938a510892290c52085f310ba291404d917d145214cc73a409b800226a40f2938108921dc435d876b204228fc1be8591206202ec94d85cf0136036a224ca51149e00044d481e511ea29021becfab147d0d7e1af86951b790d7e570868f15c50cf616382c9002e238218fd4330f4d083e27e820e861b3a94757842f1d690b6e20589c308160c3418b896905b626f2186c40b136e102c20389bf0bf20c34a6989b90c2218b43d2877315263942186c40b080e33a216dc327136d0ab6007800700e300040384287850e052c1e5428782963af47098c75050e19fc36b94550f0214743008eed1a8a10a476e82ad18ea180477684291dba03f48e48eeb2962119c76a91c326110ab62e285bf12c10a962ea90ae850f3af463a823328ae0df47768d450852515476e852312c217142a24209834e00f403f8291000202d2080d05120a604040ae41f180d240ea0f5c02d0421075e10388a503ad020608d8119040e0084463808083af0a0413f88250de50716004801100e105ee5778b0f002a272a0b1c04d01a503be0668cfe81db350c65c82451abd038e0718b3a81d714d460f40e9a6be27f2072cec51a1a0ecc77b40e3a65a2c8a070c97d1d8503562c88e28818f158c13f40c58cce4d8a061c937054a15aa060cad9164902b659484bb263902ae30a890d0ad5029677d8da8801713d42778ef68003000400580a500df053463a400b800207540f8800b02b601bc92c815c8017) (ReplayFast.packedGroup 6 0x2060378080813f01bc04f40ab80de02aa40fc06f1a5d0c0e0378302901f01bc59c41d180de0742223c06f088d1ff60378e7c832f01bc0cb47f980de248a135c06f04d50e2e037838a8d6f01bc35b460380de180a103c06f040d1f9e03788e88fbb01bc49a47d580de37823e7c06f1c751f2e03788fa834b01bc0d2479b80de360239fc06f130d1cd603789248e3b01bc49f471780de2552389c06f11111c2e037885a8df701bc48046e780de2482372c06f10f91b4e03787ce8c0301bc30046cd80de1cfa00cc06f00311b2603787348d8f01bc38b46b580de1c4a352c06f0df506d603781b48d4701bc373427b80de09ea34cc06f22a519f603786c88cf301bc35a465b80de1a922efc06f0bbd195603786988ca301bc32d464780de195231fc06f1f79187603786508c2b01bc31f45ef80de18522f2c06f0bdd013e037804e8ae701bc2b940f780de03da2b5c06f0ad5076e03781da8baf014c15d44e385b609621d5c4e30755115e0f7809a86f310c41bc43a780de16ec22b81db28560e9a2ddc1d3282d167603787c705050b1600392c281930324162459780721b022c9c3c51f3d0316a1f853101890bf6390871d0e161c44a1882fc8abb01bc3e3898689f701bc0f48856890f01bc0af806d130d0f6605b8e30801b04ac00642298fbe08a21dfd45d193e055ca33438f8076194a1c6c05b066d0de62178db886ef07ac33f86d5090e0efa1bac06f1ca50dce0348158805b00b427c84fa83fb28e40498a8e83ab01a403687f08393189c6dc41a1a442134c91440f3871e01dc957406f80de1814641406f81e631cc92083d900de31d40e48c67042e19f41b9815704b60682079c1d5085a3122037c1d5189201bc632924103f901be0ea8c4901e601bc0fec42d18e501be1ec8c750392319c0ab8c25008a31440ea8c4906ee206c36a806f0a0a0b8c27e803106ea0de42ae8fb9186a25c400281fd244e31c46379255071a1a8c631437780de487441f41d583921f5463341c986ee31f42c9831700de07540e4921d02b1164e91f806e86ef0dd41bb859718ca48e42cb8c6518c2164c624459780de165c9188c830c4e389a2cbcc4921be164c90f806e8b274974641406f98d601bc1ec859718ce08f4295821706ee314412c8c750b26053462482dd085631cc9208c6505de2a7a2cbc593029601bc295859318d619e462484350ffa31d464190a9248d164e037852b12ed158673482968a4b0004206450d80d201b4010406f80de31f46248c6b086a320c91787fc80df0de40e481d50a1a31fc2928c6300de30d46358c5109fe1b94017897104221b6c358880303060dd41b983628a1b31ac62884ff0dca01bc61a897102160dd41bc83730a1a318c92a8c71244607aa286c4ff005e084436d86d70f021ac436a86ef1a22143440145138002280a286c1dd1fd24c0493d880324e2124434490950d8e403a26fc5d7245104ce28f8132899b17648aa44c79a4a228a236c001136d0ede1f48401254d0e4e4a48433084e3e0214ec59105390bae34784c685d30bac174831722e90dbe01d861c839f004400480708263073c098406789f2019a1b3c06f0725051e037814686ab13dc7f542b181a20ac2063c0c7223d0c0609385ba85b7015456f4229845e136c10284cf115608a20cec03d016a067403787ca8557079c0008d32840f081c2b0426b88da24d2098c1c3131d048e1aa8646824301bc4b540d789be29c2069c0011365030e2ed919880b7534c0f9805b026200ec1b9911d08161b34069865527c61c246b88969027e052c40780d71782167c901869d214a487c091812101861332098c6cd01a61c2402d8d71101e512a091c37308161a940b181db27c618140c494671305016e20380d708b6016a090c35717fd016e06986cd0e1216742cf81f30242056c02d91e68243035ca69911d0d9a034c4b481f302761c245e0859f0b121a74852837302420d5c340829707be4cbc68e4121a8ba0b6c90190a50816030c4b58e0515062a249d48a8a81af534c88e86cd01a61c245e092030d3a429406b835d06b24f540918d71024251fc82080fd258e3814a2e8a8482431b340698709024635c406b835925d6534c88e8bc10b3e25a418b81208247034c36680d706b21c2497594d3223a2f042cf920312d20c5c8cb880f0243053c302813128ba06246fb82da81af1b34069870925d604b4a69911d1782480c34e90a512d207cc1b9812106ae030c30280d7232e115c407814f1ffe250424e945d1e5228d440f40d7824207cc88e86cd01a61c24901859d06ae18141b9812d0d3a429406194d31782167c4b48d7101ae053c2898a1b27c6517470281891501035e36680d30e1235c40f992030b3e035a090c6cd01a61c240f992eb29a6167c2cd859d240625a418b8131268e035c0a7812128a6048c08690870bae2352091c6cd01a6534c88e870917821a748528969062e102c2d7824906ce0a143fc8dc30602165c29b8b8f27062d32090c6cd01a61c242cf89090d9a034c384859f25da003c09086050a1a0d9c384859b0d3a42943f341218d9a034c384840b000618142f240d7a32e48147f992ec81a7101c155835d06ae0a14069911d0b5e370c20594d3223a25a418b80d304920aac1ae84010ff20d5c142852b0b5e165c5e488e3171e237c5d88a6717321a1c31e816903ba))) (q (q (ReplayFast.packedGroup 6 0x1e1412a86dd1d5a19fc16f8ebd24623bb2044c5490a9e154476a8e87011209cc12b9221050d09ce01c8633098e014c06f420791a647520a2c1450ab9040e3d38602803b0a9400e820702064c7200ec103003a257a11dd2cf086636a20c0c3e3198d02be0578042820712ec103810304761804139812f0302359a139c60107c616fc2e2814f223a116c29d85c10a72102c0018273088a177c2b5864309da37041b04273840e40aa11dc45b025a081c0818317025e060482a9061093a102c00185390a7619042e285bf07a208ec2b5426b829e40aa110c7490ae9081e1038103046616bc11083db07be0f3c1358ce31986204c696426b8b821f4c11985af1dae153c1f38e1484a734042a78cb919d6335a110c3db0b823bc4103d23f0a763ee400482a508fa14ec29c840b000617142df820704d61f743528805088a2022103c47d10b5072e2f78d928207396488e81030b7e171429d85390816000c0e584450c860d820e5c14d243a181481541038b82072c08182968397054c72c8253029a181490e85bf0b8a14ec29c840b00060d540e585df088e13b446b819c83970f8c3e441038a7214ec2e285bf0282396403680690816000c0a987c70042094c12a937b029a44740e584ed11ae09dc2b181030ad611141808362839744742df85c50bbe17bc34c810906020d2a081c40b000614e429d85c50bde13b42e0880d0d8e040c00b85a904ee25141fa8162833b10040b14197918e1ad20c0c5bf0d5a00742008cdf223a04f491f853b227e094c2e085390466102c00185af0b8a12ec234845b07a2514c7818557128a0b6c389819703020a1444b41818a9206740c0944e833b09cc7f98230803b100466f801d0d5a447491f853b227e094c2e08539046617142df8407054a0fa420580030b5e116c35b820709da0a5c702854907920c3414f8181a676234207bc29710561df43e38180803b14ec89f86ad0292101c22d822108160674059813d0cb600f42e08539000617142df83e307aa100466f86b709da007438980f7088e072c3f78d750acd007600181cd00aa0b6c402893310aa251400e905d074d067609e81490cb6000c1b3819d00aa22ba110c03d044204dc7ef865b10a923560fa87de91a70a14360917b0a811ab691f825315b65152126c9c9160e093457646038b8a180a264c07703d61e1c26486ac80ff01fc8d748d1a89a30844ba42bf802e0afc14147ab8e261c2c021479b8e16512a3b3c13b027204f402c402f805e41aa39bc02f1f851cb60179212838300bc0e0466b805e19aa394c1a71c091b060d391d4806b00d44b78e0a806b00d40188da88cd3053c1b541d783d21f1c0eb431190aa0c4232fc1e9035e105c0e688ab20c1056e20b81e902b606bc0e688aa8cab000400180b10f35129608d84fa854f0a9c3f3409f833e027a251c72d1f9112860c482ff108108be369822e893f140c32a84ec834706640d1449387f21a8a11bc029046e08421aac07b00fa1c2a120c62d077d00be302802e837f1b9408d8904836f07bc7f9410599be474a017c02f020a06dc0df83db188106fe01781b7037e30bc2198c84837f00bc0db8c31037e308c0a68c3e837f00bc0db8105247e310c02088d1188a3214250849f079e0f6c61e8c4126fe193c39d87370dba1d9c39484931872060c36041b787be041601788d1190a06dc0df81051876326c64c8433192e312c62b83550daa09040a78c8886ab3efc1ea937f192504160df81b711a2321421784290f5632b46578cab18be0d5436a8fbf075e4dfc6508105194d0d56120814f191506fe0df8c29036e32646428433271a325a0dfc1b7190a10bc3d588d3195906de01783e3186d00be2518c85094a235446f802f195a32641e78c5f036e329a017c8df0946321401783db037e0f4464941bf894a315c0dbc3c10e761b7427a828d275900be33484a5036e06fc32f802f11c20f4465283c11ef20d5439d91570dba19fc62e48e1851a317246fc8df11c2321425d849f181a2f22470c8d518f519b6313866c91bf470c64248d5990a128c27a84a50c9e10bc212843311c2235464a83cf18b6237c65148e1885e193c27a84a5192e0f3c62e88df194923562518c850c9e11f427a808d094a235447188e9188e0f3c47048e9894a0f3c91084d32452316446f8c9c91c72344648810507d1235632784f518da0f3c25288d5188e238662688df851a3eea46ad23f18a612941468fbb195205341d88c2a89472344640410588860fcc1d284a3020a130436644698bbe1ff482e844508d215aa469c14d1859234664283e107ba31ec2178c6c8f5710bc21a8c4e86ab0f043d58354810f020c04348cf8c7a2f82465d0e328c523162ce8296912b0004001882504e22252461c1ad052d22ee0008003000a003c0948197107922ae000800300da01a427d48a38002000c1fc805309f5225645281da911314ac1df487d8b1e448a37dc6d30df521ee2f98f3290eb384c7758d5b1dce019c76a485b9376216c6d784251b7121a667d8eb107623a9a430c09b03be07744e64393872625246dc84251bbd216e4dd842708663b9237ccbb5154908e611c86f9112901be037887484fb01bc13e42a580de0a9242bc06f10d11c3e037870e902301bc40841a380de068a043c06f010d1f1e03787c681cf01bc07345d580de175241fc06f1b91) (ReplayFast.packedGroup 6 0xf411f841d000f001c01c830904c2095c28f8041000a08c47ef91330cde19ec23487fd1ce649f42af400780720c2412b803d047e00240038cbf058e364c10e85fe861300e4184899b1c9600e4184899b000a007c01e823f21e6107608d8d96861301041848703047e0a1401c803d00460024715868319fe132410886d51f7e14f46c98cbf0bb20b1c07285db05be0fac1f982490c4e10741e08ed88a7b0c2401c804119fe14f449c907a8a7b00e418480411c5600f411f829704c61dec08d8357071218140888d38861300e402080050612151429e812e861300f411f8297050a00e40208009000a151418490ab0b5e04bc6c990f3231604441378fdf155e48942f78b170976370a2f7c039008200140d58b17244e157a11fc039008208fc2f7823f0a0200e40258c86847f010401c823f0993382c66b83b31c2d08fe2c18023008200e41428261133600f4715868319fe0f4c0008601081a0fac11f818309923ae468083b31db108fe01c804119fe09844cd8e2b0c020f8411f8f208c030e241ff8a00822304441a98de51c3517fe2708cc08bdf140433945a980b64d2a2c9c1cd009e1b422bdc77323e5014e2508a36807f014c01f424d849a0922044c12d01121152235c51d2391015e221929508d6489c02b87128a17142c92145758a3a112a180c51d0601159e98e905d0abd158e4d689ff13e615768e187c08a930aac26a8a728a8718148e18db8877b0ef47e3453d82c243ca281c593081913fe28f8300833f06540cf81da893f1364268830088cf127c5e5846714ce07744fc449f93ea2ea45a5929b174d119e5e58b4d063e2f12157caed160e272494d8b088263105c82a40c987ba0f7c06485050b8a0f0c14b81311a923642098c3dd07be032428285bf0b8a0f0c14b8349247e487400e90ab20fe19d415781c703a60564831800912320e32064c01d21564c14282907f0b7e17141e18131126e0d2406441318a0a3ee4282801d20fe42ac3e190c70b7e17141e18675080e100420593e508b6514c098805b0dca0da21e1c61506010ef662a854484371a4c3468c1e80e700740398bf71ac60b7c6ad814f1aa101ce00e94b1294608cc91f8d5304361b547df80731ab60c0428f895e80e7354c28085031ac2358c214842f1ab635646ae80fd20ba48a4233845d08d635546ab854f07860ef41d7807307d632e4666804e887b1b749b84405907e1f521c5c56b068a19e21a9c2df109d0d3e28082608603150c00e853c859f45b412b427d8b82058413e82cf0b4222144598037003a42ac6c9805b243a052c2bd833712ae140c59442cf803a102c0e241098012042418087f106c509f613e940d02c2007402d85a1110a052c2e0840b0006171415682bb260a0b3c1a78281267235dc702851f087a127c250434f82c20b3c00e805b02960c5c205834f06a610f42028a1686a700742d08885057617048ea434f8b8a1684152830303110b3e00e838d02c109f60b0801d00b64c145a785c5003a05442d088851f824c9442f837d01a233bc1a9827c82c3171400e85a1059e058401c885c82c300747208fd10a3e52e40b081e90b420164892805b06c50c2628192310ce50b3e16784ff0612057c00e840b215607143688fd10ef23f7c6bc4309803a1684281907f0da20aba167c01d0b4217bc184834f00b239040af9125059d0d3e00e85a1081617fa184c5a1003a102c184885d0256071401c815d038e1da4868830b0ad60d3c33c4309803a16842058003260a0c24157812f03a614146ff43098b420c24185856b12220e2c0af453b81760374869915089471b3c92841eb89f20a340f5402b8056487c75a402b8bce0f7c1ee8819079e0f7c1ee8eb51b4e128c6b58f2300560f6c79781870f0e1ac436d87631c59128e1ed8eb509ea0f7c6d38d511d5e3aa401581870c9e128a29cc36f077d13fe90e815e89db000400144c78002000c26784d90f5d11a6a1e801d218508de27c8236888f48fc097444596a24f8c37d4223a6f6088c3fa442b886a3b0220ecef90c4e3bd21e4d13920990ea60f280c4874f085c1df41c383861fda1bbce6d1e650d2e20e937b1ffd0cfe11e8e0284ef4704042855b272a096442b825a84e70d6406b407789fe01dc1bb420d89ee1b6c36b86b10f02200c2489270824f007412d41038ed61dc438886bb067e06ec06e40df80a20efa058c605108102260008003025a4064820815d00a60bdc06f404d96762f2c591404b803a0982021c691009500fe02683fc803b0074709801d011248fc6d885c1003a447402180890a7600fc91f83cf0c0a47542d782330162482c36b87811dd625b47f58ed4816303d43f940898112007420580031b623af4594842b02063b72021c0890b8209cc0f48539003a102c0019277024e04a409683a900860954058865f0932106c04e404383d2060c11986050162010c8ea891d129a3c743aa8ccf00e60b8c10642738a76007491f803f073a0f6c32e40f586c632fc1b440898112007435682570b82102c103923f050d0226044801d0d5a14ec2e085390466102c0018255248a3bac7098e611d5a3b24139854f1daa2044034803910aa037c74f8edd05a203d2139c40b0b5e3bac70982071d5a308416f82d11dda46fc74f4089803a1ab429d85c10466102c00185af1dd6384c27c820701120f9c61085751a0a)) (q (ReplayFast.packedGroup 6 0xb404081ec8253020401681ed000207a40c9811b032a191c08c81ef25760df40ed81b50dca04a473941ed834e0a5a040c119023607bc000808111b2075e8c4840c810306ac0d3802d0526075c02481e9010204ec383859c810300b4040870727e502060c981e9001e1f1c040812b1c99075e02494cc809f22543e3812b0dcd01261ad802d8326046408d81e90002000c3b381d703da00b40b986f30c0a24141ac82190e521f1c16d804f003e029c02481a71f4108663028f4717763ad2016c1d703261d9c08c811b03d206540ed882504f61ca408c81930ece07b408d81e9032a076c412836104e60be40d381ab04f6075c0f7818305aa18147a38e911e6a39c47988d6d1c5e0864245802c85f3467c3e242d58232046c0c9876703d206540ed882503da0d84139908d105a0c6a0f6c1ab03d908ee02d840c83db053c0eb81930ece046408d81e903da181411d8825013d08ee11d87291e8e3bb211dc35904f507b60f681930002000c08c811b0ece07a40f781950476076a0f6c6050b5e053c0eb86c10232046c0c9876703d207bc0ca81db104a052c0eb8183034e0d847a38ef31c363be46b182f909f2149c2dc84a3120e3a3a0ebc2d503ae053c0a584d707ba06fc2c341d78326046408d876703d206540ed8001000624140f7840d0326046408d876703d206540ed8825139e075c6fa89110b861f9a0ebc1d7032604644e781ed05aa069c0d581ef0002000c189834b1ade0e543bd858111590e56757884b05f10c4e3028941022241ec23f877b1d5d09ce0ca819303d237d4139880e85ab07bc0c9811902361d9c0f4819503b6000400189050afa10320ebc1930ece046408d855b03ad06fe2e083ca83270004001811902360e5404f8905104a06540d381ab0276052c0a781bf03de07a412d82d503261b4c16d84db1c3a22bc829808314fa0c4c1ee8d1c8627181414b8e0505f23d1c7c640f781ee0c4a0f8c65103e208c22bad1c31d6914f60f381e5141d0c663e6898b06320c9c5ef451d87e60fa2252d16d025a12921cac395037e0982252c11902360004001805d19be24142524395829a06fc75686051dda50d4703824886fb000c11dc905081906fe0ca81e90002000c08c811b03de0074206890503b606fc38981290c3a418c73940e380b60da206ac0e301aa06040008545129651f424f815702aa0cd40a1836106d2181c0f7840d23120fe41ba897881c706042a283df07b6038a06ac1810a8a035411d83df01c70cd41b0893d06d103560c0800128fa151418b84bb081a462419a80e301aa030211dc18117ee0e120c0c2a5003a03240ab8317030208ec29e8cfc8477055c00e8181019208ec18b837d0a7a34321bec435085e053c6d9423b862e053c25d839519fa343421a8cca8303102c06485c104760df40ab851d0aea17bc7d087d3029e10d40c045efa59e087a1beccc907c63afa11dc157019214742ba85c108160df4664823b1d890df60ab80c90a3a15d424f89650ba20df421786348bb3192c2b545d185421a8a2bac5c110be25e228ec5d10b8238140ab80c90bb225e42ba851d034517662e08e0508164a8c43c45d1893e25949ca86a28a7b20041ca44c783ca1b621cac40b00b60e5403287ec81ab14ac18b8e1f164e03542f982af80020aba106c28b04190896002822487171a3c700437382520dca10dc69704350dde19984c6867f28f44cd430b82962b92170c17f1e3d0b56780826080d704ac0354205840a1a9a073c00101cd08e611e8235086a08e2133c80d06160e2a121c2d505c2363a11ec37704ce090c19f42359b4e08d4121823d1b1508d66cd82351b410b4e6dc8ea305a636aa26ec3dd029a1d4a20ec3e1263910262048ded1baa108c6f144098d5e10c4a704383a8763542133c9931ca9029e0538ae304ce07bc51d4267814e2b8c133840715cd099e0538ae315d6099c548840907fe270ca768ad484cf2bac0538ae304ce00040f7805b138628ec57381dd0d1209243ec83571585099e56780a715c607bc51d81df04ce2b9c34b841d070511be5d59080883b2b3c1338ae70d2e029c571840907fe270c8978ad484cf029c2038ae2814f10740538a9083ff099c81681bb03fe1db220ec46f15d628ec20e8ac3096e092220ec46f095e353c1ab9085159d029e29e84af09ba2b9c2378a3b0ba211f405385b921fa0ee456a841d0126433486991ee8ba31374573846f1476000430989c28a7b11bc51d81e1091a2b0c26e8ae70002270c858876d203a174226ec46f1476016c84c8ace88df14f4573846f0a7a2b9c26e81ec8a7b2bac29e8a91000246544e1453d86ba2b3c87a8aea88df2b3c2378aea89bb016c5758317278a2b3a237c40721ea2b8a20ec00113850c260d684ac850f11bc403419383d21372050c0b3014220f40f481930c121c3a07bd07b0c324aca039c07301ed087610e8b4716b6092210ecb5516960c745b840f797a62ea418e8c0680e72f7440b4023870643dc6ee400983be078c4d64007800e053c0208007050a0a1a003c0390612012c1308bf700720c2412b803d047e0a5c00382a100020984025828500820024002821d071207cc20683eb083a1eac09e845b01ee117428183c508860104823853d004634547054023846600f4011807304221b547df93568a7b3ae476984291db5107680d8e72843b) (q (ReplayFast.packedGroup 6 0x4d7c7d4916d044e3f5a080c23b0202160c13642738b460762136c10109b60d5c8548545196250dc9598111049108ee045810180b6525a07ec001120608ea045c29307a6090c13683e102024a3c14a835d285e022c7f38605084203f45eb426d848616141ce4101848648742c28583296211aca5181ff0afe0f840f98f1102022f5a121c34f11e21a7445842298b82252a110c1530f8e143210cd40d059d07fe00e8a04831f03c408b418d805a1082090cae9024206345664121824228e40f78ae1091600044e081e506b22b04555863d0bfa464a0c6c121147207bc57090f515d1048600089c103ba029c0ff8ac102422b8424684b50eda40740c68aaa8243029c0908acd0432029c0908acd031e2b5c30780011382077493785f9155507fe0c78ad7014e183c00089c103ba2aac2fc81ff02422b34193926e83ff029c55585f9022a063c56b800113820774570835f091a12d43b7876d0e9e1e5c21b840f08222ba456e82b521f2198c1dc83c507de2b4a0c7c18f02422b3405381ff04330c9c55541ff800227040ee818f02422b3457484910be22f1c330926e831f2ba45558ae1025a029c2fe8115091a00044e081dd11b612d4a14831d0ede1db431c8657156e1c1480e861f05d233ac0c741fd805a14fa0fcc48f03fd048605381830002270410c81fd03f207745748687092217c44248add1556181408a8db9092a1d9c0908d84843300044e081dd06ae2ba45558ac1014e1a1c3ec41ed800605040a9806d00d209ec3f888910e1506e65888b1b165d06d616d870a808702ec02141b189c20b04141419fa3225152037c06f235d065e016946280d701ac90b419583b6179437a4145807204e40a2416589f2336a094c3a3074a136c9c241258a36472208ec0fb005a047208fc5070b0d013608f809b03de013408f809b03de2cec1ac8b091632432c5a1411f968600044eb81dd032a2ccc08f8b3b205a1dbc3b887770eb21aec393914516462d0409481bd024a037458a806108b6401a094c19516662cec0b28b370c1e17c421f87c1081e2c6487c83c5032d047e5a081951666047c00089d70c1e0ffc5969331017a0e843ab875b0f2e1d0c3e8866307e1047e0fa800113ae065459981bd023e06e40928b151682183c0cf81291645067e343849103ba45149e186c50e4a0c5c08586bd22fd065e5098b2c832b065459d81ef01362c2408a8b410bf2065c3028db8832f065459d896316122d041c48335151e0cc42fc81ef1fe6052c3028f1523161ee20cacb4309162d0c0ca809b0002275c21d8b090d16079425c876d0f2e40743b7874f056a04542fe8cf70efe195c24d86370c7210e41c884f70441065600089d703ca065418b909d16460cc45a08d2716290656016800113ae0794096905500c244443b886bb01ba02dc3798b1921962c220c9cdab05a60b7c121413b865614cc1b683810cce4fea094c3310711046e81d8e4111a904662e7826d0535041e2158db4813f07bc5d3860503de24c47768605005a07bc4988db902520004001809f023600dc08c8acb00d2055c1aa8021020e04ec41a84a11e7104ee79381ad084e3cc2094c02d024718140c4411b83de027c08d812305222c82091c1ef180a046c13181e902322b2c01688c117a2300c04f808d174e1654094879d0f2e048a094cc03180a17c45e885950c0a1e746dc86f7174e0a3c16b8ea3093212b208dc1ef180607a408c8acb005a23045e88611013e046c3f08317174e04a460293510f3a1e5c09183091281048e6028bf9024618ec824412983de0464565802d174e07a44608bd118062f8c17d8c048237195404f411983de300c29b80011416019404f808d01b21ae43cf8c03174e24c4194862e81af000c0cb409f81ae1d9438c81ef174e027c01681e9023206bc9d1853f02e62fe45f19005233a0acc5e88fdf08b504660f78c0301ae1d7c3d68ba708fa3014824863b0231035e0f78c05023612640f78c03023611f45d3809f17f218ec82487b30f3e04a45f180d717e6183c0d840d783de0d6c590860518062e9c2fe809f0b2a2f4406b8fde825318ec82487ad0e220bec3d4900517a237f45f9411b83de2e9c2fe809f005a4e8c32f81231596300c30283291e61046624c8bf8813f07bc01681e9174e30142fe809f035e4e8c0b98bf90246233c5f186051b72300c2a387b70f5a1cc438893ab200a103c16b88b6813f18140f78ba7180a17f40168db9104e07bc5d38c050bfa027c1998bd118060bec5f1835b1642035e1a08990813f12640f78c0517f218ec565847d174e17f418b8c030a8e1ecc3d687050e22027c159900505ca2f8c105835b1641027e0f78c05174e17f401686ca81030efca1b80a6809f14cc39940498c0e207a016c02d06ba07a408d811903260124040809f01ae00b40948583009d035e0e688250f7e035c37341298232046c0f7800106fa04a4027c09f005a020405981930232046c0f48297032a06d4027870e8253020425281ef000204a409d82a303b104ee040819303d206543698228825302040c981e9032a1f7c6fa409f805a046c094809f25760aa204fc02d0102046408d8001013e000c48282db03d904a604081930232046c0948fb9099e1efc04f4129827600b404080b3035607a400080030b060fa409486d314de15ca094c1cd033d020601681290b06) (ReplayFast.packedGroup 6 0x16e406389852309071627b873b0f0a0c6a0a2c1e30601027600e8049013a512a082c003028902760fb8401223a007400a840b0006050412c829705b60884042c17706c501f603e8085052d01262008cdf04f900562038049003a44740e2809d01ae01a4205800300da231c0ce802d00c220cc72d831903da337c94893171fe202cc37284db06b6041445487c30916126400a41ed80da228c096916d04b1035e04e804900da04ac45185da813b071402480690816000c036819d223a07a4016840703ee100404e883302560e440ae80d71152126411f409d80921004034840b000601b4463801d005a07dc05988a9240612641ed809d0e16041446140158816396c501821d0632079400a91c3119e464a04ec1e9005a1b448cb867d013907160168049003a00ac200825919be04320dac01d2629041600e840b09c5012602481e9005a101c082805b0ef604ac7ef888e820b01240ce810506b20d6c5dd4105881607140f4802d080e3fe4163812b05f20574200810508b5012675681b503da12642008141081607140f4802d080e1814432819326d6155c165804909b617742dd41ed836a102c0e282f7005a00ac20081ed01ce1004016802b03d2102c00181f70d920df41f48173079a13841668d2283db00b40fb80b306b60df41f483cd09c20b3492d8192836b00b430281b5005623220dac407033a126423e8605005a01840da835b00b6102c0e2802b0802371420d841f11da136c855824920b208e43f48d12836b102c4e48b0708022c346eb8b0282f707941ca817b27160c843b8820115e506760da81ed12fe06720dac0a1036a09621b2c1f726150aee6a0828d1be107b605081b503ee2072050c1b5050a102c001805106ca00dc15d83bd075a3f3c3a580a11156100415081ec875b00dc14281f7081651244bd934f075a1504411870b07f2337a1dec3df06cb0d94205864d050a0f6c151911d06d10d960da828503ee0ef490191d506ca3e8c2f18d7b22650d960fb82850282054c02d81db12ca0d1c2b28365034a0fa21dec1f71c0906d61de849f0816007417b8285080206d21dec01d050a039a0cec285077a067400e80e6833b0a141de803708164d3c1e283f10e160d541f7819c87e30a141de80370816000c050807f03ee218a1f7c28503ee0e4443185e304b10f1614280e7077b07dc40c427d803a09620dac05b06c207dc2058e05103235ec1a3827f0ef609f40da907a874b0584273418f8306063a1cacb2513b22cf400a8af8804709249a080c50e56008c5d343938c7a1f421c8c01d22e242921c2c01d21490bc62008544805f02ec335802f0dfe0bc42e74131805a04c21bec02d274507de0fb83dd06fa1704a2541f789ba0f740fb42679082044407d826683ef0df40fb438180ee0ddc694437d86fa1374200807719be0f74097417782ee1c2a1bec38115b60df21c0c38100ee160c02c43818b8616f432980390e3a170403b8cb086fb01dc2e0825881030964040436d80ee04421afc2c725560b221a7c0410239059627e816484eb20e414b8275191d0d2e0f486e50f9d0c761db8296863700048c04099851a0262189c07707790b0e03b82c2861349747794301a86616ca172c5310a6a029a16bcce11c910b5628284fe85a7010422f42cf9b2e0da2160c6230c4a189c39b42b580ea45a498042b3800e2152154d0cd234242c2060c0c1018a2c84a04872b01810a8e016865e853f09bc4a04295a3863bb2147c67d072507060e086fd053909ee34d913484ef1394936926483cf078c0f389d484e702f42c79017221109b67fb8214847f0a7c22d41d397763ab2094d16b0819049619a850d02b103f60fc94f2811700b482a40779cd601dc0458335005a07a407e411f827e22aa057c02d09f622ac057407780ee160c7a2808a819f110c0944077819e055c04580cf047e0004206824f2312095473583eb07a60f741f283e104ee08cc75e8d5b1daa3b9c709851700ed033e11f800107a60f742068e6b023e140406a87db08d604940e980cf08aa39ca08fc11f04d905f6239817d08e909b6000823f1cd6525c20683dd19fe0fe41e5844b06d21bcc1b0423f87ba022c19a823e8487024c8af423f8552258a08fc335011739ac045811f03de0f741b48903029e02b2045c08b17d5047e735808b0002103412180d1023e135c472411f847e000404583d3081a090c7cf90cf0ab6047c1ee83e10eea157a121c23f07ba352c9af81be847f022c6a58001081a39ac1ee83e523120efc11f803f079621ac28b88bc847f022c73583dd07c22fac1c2423b934e26fc24789c48117016c2c1808b0296054407e8368837f33fc26e944a82031414180408b81c607a4045805b0b0603f61f283e120f206ba045c3dd029e06fa044c2490fca2a02021caa9136e010c54a403f80b600fc735803f0002240c1148beb066a0cc420683dd07ca0f4c26b8cef25720efc053851707964e9c540814b1b0500fe07e840103e6404c33780890486040407e808b09ae4eec2c38559007e100c95c90cf1a6e4724947890300da08ec139873f248a4d9431f423b8da2032c188941a81130404481823f00b2000402d81f30006071417b90130cde19c4044823b0b26076211fc10101fa240c2c1840303e6404c3378671011208ec0ec81cd1c821b4411f86468477491481d8734844f))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc1ea85b907be1d2c18b810d0346136c8548566818f00b40af40ab86e20bcc17a81c08127135415581990a9101ce03983ff000501ce0399187000600fc04983dd0976076403940938126258a039c60503ee0f7401f8003097e13041f080ab00ee031c06585850afe404c07f855b00e60c64124803f023614c48e18d1b029a097208dc03f03ee01dc2ed80cf130201ca07fc077007e0f741f080ff019e06a207fc3dd00ee000c01f80c707c2091c0a6856c8197000c03b8389015607dc001856903de092407f8531019503fe0268a691752109c5d986931225032e06584150a0221f421540cb8b661e4c35e814514c62e8458081dd0485031e01f83dd07c2031c0a6931c818f07dc18940ab8c0a0db201fc03f0c0a07dc189921d096500fe302803f00ee0444302807711f902061308226807f00fc05582cb09b6500403b91c90102000c01f80ab0596136c03b91c9058e07d4063826103e2143403682791dfa19c49bb40c7a0b240ec11740ab81f603fc03b87150005024e03b8388807f000c9c38077098a046c0f7812b0b2e0572001c0cb03ee525c8e481bf0006032c0fb949707f23cda001c1bf019607dc0498003007e1a8403b825903ee4d1426b88e50445000e06583dd03ee525c0df844b00ee024c12c877500ba45b466f83e107a602ac0a69489115601b400183aa815701dc1308093837e032c0fb80770a4a024c0eb90cf019a16ac47282010c3e3f7c26b84dd0eea0f840be80ab113208140f9834c8127032c0df807726be0efc053809300b21d840ff4093819607dc0df935f077e0f941e983e102420f7429280770ad2137409882e51e421a0c51a823b018e43f47458a7f012609920dfc3dd037d032e30283dd07c2032c1ae8293000e0a567db855e85270f7420e41d9839a4c72065c1f70a4a032c14990ce819707dc2c2857f0a4a032c03b82950cf6169c2d681d90ab64ebca2941d980ee07640fb8585052a376433b86a10b990a560fb83dd07ca0f8435085850afe076403b871d07020a5412482a308ce14ac111835502190a560fb83dd07c215a414a82c3106a01cc10e853d1be50b0e03b830c852b17e40fb80771d6a20d42898e8300e5088e03b82590446493a0ecc0cb09ba07dc2a280770a4a15fc2c286a107ba07643bd8cff0b06156c1fb85290aa907660fb854500ee0cea0e6c0070239032e06581f7039a15140ec83bf014e07fe0fb81d9077e048401f807707c20f941ee81fd133e0f2c0df853100c20e7c758872f298107660fb82010a4907362c28077039a0964235849f0b7607fc01f80cb00ee219414a8318839b032c0fb8077007e1a84161859d1e0a073433b8dd90b9907360fb803f0d42032c16180771e0a07640e681c71c821c5c1ce944a858715fc66f916d00ba14a42d182c30bbe155a161c5ab27bd089ea1b899b014d032e2e180cb0b0a01dc2bf83dd0b06089ca2540cb8b8607dc03b8259285e14941f083d307ca00fc16182a30196443c1b1422380ee0964111916c8b8707dc8e483770a8916760fb852489d307dc27442b7856e2aa2115c1f7045511f623e837d0b85004616382c900224a22276c13f02a200642ce8163068e215a0e4c1c91b4d00860168855004203e49f44311800e22cc00b831089270ca429982eb0cce3052244c58b1fdd102e2c78b308333078c20541058332124a03cc2150daa3efc082864f09123a3c03c8eda820b085436b8781249649c47424001800204121c0c4ed07010b0e27682c283af00040eb439580020e520f3c00103cd0886276822083b300040ec460180023c3a092c4ed02491436276850c808700040214129800204a2057c4ed015d022600080888477000411d453d800214f2037c00100dd0656276819480130004004424d800209322a4c0010a9117fe0009388821313b408444678002119a2b1c0010ac5140e000850280ff000403f42078002081a2f7c00110c10036276800c890f13b424341d589da07522f1c4ed0fe1051e000814682c700040b145c380023b7a2e0c0011b3d16f6276889c861713b418542db80020b6a2ddc4ed1e21168e276861a8b2b00043fc4593800222422c3c00119d1160e27688ac8b030004417457d89da26222adc4ed12cd1566000888689ab000426a43ed89da0fb22abc4ed11b9151e27688be8a8300048d7453f800245e228dc4ed1149145e00089de8a0f00044ff4501800227d227fc00113e113f600089f8804313b401044fb800226d227bc0011379139600089da89c700044e444e18002276225ac00113cd129600089aa893700044ee447b800227ba23ac00113c111ce00089e888bf00044f1443f8002288221dc001143d10e60008a0c885700044fb4427800227ea210c001137d107e00089e4883700044f64415800226b2208c001144d103600089ae881700044d84403800228921f8c00113d50fbe0008a06879b000450543c58002283a1dec00114450eee0008a10875b0004504426d851209b41dd420d9dde3b0470b8ef51d16357c106867e800705040008003119a1c2c1fc8905082a529423d417b80020184417817b16250d562988072816b00041aa80b4862b01dc1c6920306290e46024944a85f30c9419380a681af04ac06b808a85ef07dc07a42cda16e44b211fc1f7240508e6333827684030f4c67741ed9dea3bdc3278eee818f) (ReplayFast.packedGroup 6 0x740d18cc503ee361c11985af0a9e4c2c1f341a3833600740fb88451b0e066411985af26160f3c6be8feb02961e1421e8d408337007470b4199803a06640cd814707c6181468d419b8332007411981f70b5e0a141ea8e3903363d5c7a18e370a9e3fac1f387851a421b740a593711ba9066e0cc83e3003a07dc0cd8f95086237c40a78f8e833707dc00e8e3903320f5414285af033649447f582911d31066e142801d04661e1436e867f03362b6c1278cdc833700740cc83e3024e052c0cd419983ee06640d185af003a08cc77a8ed90a9e33ac70b41a3803a357a0cdc1571e9d066600e83d11d823bbc0cc814b2929066600e8cff2966049a0cbc01d06c9060602f885703aa0d8a0b8c0150095020e0418600812b18140be839b19f605c46b3407580ea1b5436d86ef1f7e1ac498083c1012a16641e485ce82fb00ac75241738466487429c402b99f600ac0b8c14d1d5905be7ef81370c3e05bc1a285e111da07442e4416f9fbe04dc30f856b054e148c1a1942082cf076c1fa847882bb09ec2a28f88828302ec0b48167023100360ae8bad0a02003453181dd00362ea40a0858f07d605bc39c878d0f261e7c35e8745209a4b74030839f08c238d4585860d04920c5c6e8416f803648ac5d4415d801a298c5d6849100362ea4344850103ba05042c780bd03662e9a0a0cba1049205740a08663001a298c06885ab00362ea434783ff174e05c428183fd174a0ee447c41418a02003453181dd003605045d4415d8492006c5d48501169616440068a6303ba0506a1f83ff174d00360f7800c8037101c5d681f70a022e9c2e0800d14c640b40fc876b0ee22c0481086bb028210045d0904d00c20194551801d0036365c5a5401b803640920a0c08d174e14040598a6302822ea42008bad236e2e820a0c0b314c60f5404685af028214940b88f9e82832e9c2808b4b091a46ca06cc0b729d100360068061030100360be8ba900be2e9c0ae802d0b82140425c94e90ede1dc405b80bb0eb21aec5a580d9011a05040fe81c31176003424c86e517162e9415c8ba2828305f42808ba702ba170425c816f17422ea4a7480bb169616ac3b5875f016e0604385814102e605d44558aa323960e7c1fe83b90826171a0c0c05f005a05120bec40102de2e820b8ca6317522eb40b88a63174e2eb481687710f1e1f8c124417196962ea45d3850114d62c04094885f0a322e5a0b7cba702ba4af4280415d8d2209220adc667073105160f481ef277d039e36880e6816b00dc05a414382820882091c00f0449047e0fb8708823745c4082c1f7070904060fb948681ff00743eb40eb8516128a073c373090d02be0fb83b680bf017c0658545005a008c02f8255207e2ab41a5945507b602ba02fc05f01ce008c01683db07be056a02fc0e70046032c0f7944b0a4a0f2c1fc811e8047032c18b81ef01d6017c05783df01ce008c01681e9035e0ccc9f18122804709249a0802327fe1cac1bf85c0815f040406593f703de00b429283df079e1fec1fe405f8286032c0f7800303d2017ca3e849f0a4a03548c4835b0166231202fc0e701d6050c06581ef000607a4016852501fe06bc3fd83e902e605c41f983c706c202bc02f93f281ff07bc0658525062e041408640eb8286032c0f7852507b603fc0d283f901d503fe0f480cb07c60d6c0f783db0a4a050c18b800301fe51f424f9189118903fe08683f9034903ae18b80d50219039e07380cb062e07bc075809f04360dfc39087230f3e1e3c07f8537023613f421d84930779046e04f806503c60e9c40340ff84360dfc391878f183610fc172885319ea01940f18b7f050e303a075c33701ce032c18b882901fe14f408d80eb183e302c20888530732019475b8b870b120f64403411b8a7a07a49968d1f180e0f142d280650f762dc45f7918901a2085c3ef824b02ea1bb42bd8bfc81ff039c065831703de000c29b932d023603fc0d6860503d9046e60483a9077503fe996882903de03fc8f681e50ede506401140ff83de140423e939881cf032c18b81ef01ce029c09080ff014e07bc04f82b708422aa448a81e3047103fe06281e50b0d039e17281208197100407380cb093202a4016805b03de007424f90ab0b7e17141c688cb08b6060430f835b0bb1039e065802d07b61814054819b03d20f2c67f86cd111a40aa054c0cb02ae00b41ed80a88197181407381ef01fe046c19980cb005a02cc3fd8417115607a40d7816f058e0df40938adb210e11fc4cb411b805a07a407f80b3035e05bc1be87fb01ce016c18b81ef0236055c0a285a1071a46c47e889170c0a05746df8adb210d057619f847f1d65051601681e901fe02cc0d781710ff607bc1c6815d080a06c40a2415d871a00b402d811b02ae07a407f80b3035e05c420b828501ce032c18b81ef000605741419255062a009c92d84a1049236fc29b8e1903da385c9258ed882bb07bc07f80b3028b000c14b411b81fe02cc065802d00b607bc00183371196046c337829706fa07bc00183b7039e0dbc1ce84d31231046e1be802d0ff607a402d8337019607bc00180e7214a334c302828e81ff032c02d836081cf0074065805b06c202cc1c6802d03d2105c1be801d03de000c8558abf12ae141418e40cb805a07a40b981af06b61d2c065801d01ce06040cb40cb805a016c1b081e902e6)) (q (ReplayFast.packedGroup 6 0x6740e94049803e004c00081f7009200540e78051006f00dc116806b09b6364a024c0c702be0174238804880bb007c000851f02c23fcc1164049803e101c00080a700de3ab43bd85fb01ae1a44155807d02be01748cc807f0a3e0b540b082f108d21d54493804880bb00049af852300ba45b4227844d062101fe00084070bf60aac05386910ef634748cc9231080200dc16b893b05be012203ec001003e01bc756877b01ae0dbc1d2803726be512a037c00100b201840ce8084809705240208594803f007c025806f025e01f403f83db00023354203801300b6010c29082f7022101f6025806f025e0f3c1ed801f19aa004c0fb8874803f012c037812f002607dc06483cf07b6007c43a406f80de000402d81cf0096004c0fb807d0ef604ac3e2907b0e1a19bc0e5407d80c2012c04a406f809601bc03e8061033a020c32c80858002101c04440838002101c025806f00fa06740418015013601840a680850113029c0698a8d0d224af42008a88810b045411a408384922a0458384e30112131c3e2907b0cb202dc30c93590e1501f603780010096101c66a807d00b6148203ec04b025e000402c807f00fa0d3c088407f880e4554196850b09b6174ca298005112501f6025884080df0004025806f025e032402c406f802a038a025c04b00b6017c1b4404b80b6012c000838d00be04ac1b1891f06c6181424f8001071a0c5c00981f7080217142df86150ad60c0c07f861f1b2e0a5ca40801b09da2564a2a404b8196016c00982f700020e3409583148037101c000824900361a4c9968aa909fa01945ba4049952a2a9c55288311551010e00a808a806f004c0fb8d96806700cc290402181720372009c0010026016c203862d039e00dc030808d0042055c0a680950c0a236442082490066010a010c3df0002004c2eb8021054a512a010c3df07c63512009c04907be0084200819f002610041ea804907c600841ef8001071a5154a4080e919763f5a010c013029e0082024c0130c0a397c0a783df043d00ce582801a8027004c010c3df003b181410f4013800200b4009836700b1004e009802d1fe600f408e82c500b6000414880210cea040409984468027016c00085a125f2004c01e802d19663fcc28d853f01f20a441b190111f8a00840e3810112221752009c7e121a20a443f0805b06c20da43a586f28003004c0b8801d0026096400083df0202012c203803700a201241f183d50b7a0eaca3b401381960004009806f223a00ca009c00107be00740094033849e000409f81510196196c0c0836308022f6c0b14013802633fa000c03300fa00742008cff19be09640008fd11e6e42a406683cb088609aa03ec07d002b02a400a407d80fe020c03e407f800200cc00e84e9013a0da2019c001020a1a1400e84e9080e07dc1cd80330236100412c807f00c20054050817d1b2e2c4c2c092bd037101fe0258033803a01fc009807f0065020e00e800109d207dc0658d9680ff007400084e903ee02a46cb807c806701fc11985af006613bc1e780830762094a041cd551c1a0a3461386d70f023fac1e78ec6806701fc0fb80851a15000603f81f7000200cc6858083010b0ec47674033810a01fc0198001046616bc05180a507623b1c4098e0c814b34044098cd6814700040414085800201fc65c83b11aaa020e56d812680670f3c00080af0212007467f808303ee01fc07083cb0d060f4479084f1014616bc0a786a3014a00cc0c380eb1346021492a4109803a0fcc67f40af800200741e581f707d2028c20380af223a032c24e845b08860b841b140af8002007467f40a38002012a042c17f07a202ba009cadb04b50006000807d003a004c0008061080e01240ce81b5072225cc0a6886705ba0932009c001002601f688e80cb06d1004e0098001223a0184203801d047e0674015839502f650dc26691328027000488e83db02ae0a8c1b44001803a07dc03e811f052e01a4051800107b6055c0a182a30802164c0424001814601a40fb8297003a004c20085930002487c6584013814601a40fb840700fa0a5c00e811f02020c5c065813f02a2052c3e380f506c614341a3810910ae103c90f83db0bfe059c3f9801b265a004a051c1f700fa0a5c00e811f013a032c09f81510f8e0d8c286834710ae10042ff407d826207dc14b859b0b3e007411f8069014644cc2c98cc106820afc03e92a502861874658413183ee0a5c2cf8671003a04042e680a3827e01a40a886810b260d1c0ed408b8196022c3a58130813f027c529408b8196022a03fc19b003a07dc77a819902e2065c2d782330346153c0518c21050a00740fb81a500fe51220d2c1990095065e2d782330346153c05181971841028e00e85af046606640d188130a9e13e475882df034a3fac1f387850dba19fc05186051b11028e16f82dd003a028c6dc8cd1243e3752051c2d1003a028c1a992311dfd028e0d38199223a0da413e80a30566014402541a58b5e08cc00e819903463ac416f82d105ba204c0fb9449034a0aec6c492b51ac906961048db48347068c0d2801d046607dca2483d1079e0f5410641a5833200742b2804b04b210041e7805129660b6c036857d0f35068e00e8ed8833306641ef81f7003a16bc119819b034606944098ef4834b066400e83cf1db1068e0cc801d03460f3c6be41a38336) (ReplayFast.packedGroup 6 0x2960008bb2814700045f640a180022dda04ec001087102660008426812b000453a408d80022ee2045c001180d02260008bc4810f0004600408580022fea041c00117050206000840280ff00041f8407d80022d8a03cc001179901d60008b7c80df000452c406b80022d6202ec00111cd015e00088ea809700045fa40438002302201bc001170900c67748e1707be357c77b801700ee004c00f8db51b0600c4219806e8063390c76c402b85c6005200bc3df00170f6c02e8057001650dc030802b125a015c0b98d47002601746b18ef300ce012a005c057029a210401b800b03920922005c3df002e00dc02e805702e6351c0098061005600c40a180a70c4e50ec7d0800a8063000400b805d00ae351c4b6817300c200ac9668037029a21040098e05052e346412c850d042e021c1ed82a3013600c403c8d5d1d123b5c0c28074802f0174018803700ae053442081731a8e25b40098061005603c400b81cf022e09640c1839d09a201ac02183db079e01e4184404387be015c02e81cf04b205cc0a688411a8e25b41ce84d100fa133c00b80f100c200ac96686d50e0200dc02182a128360a0c66082ed24ba0ce41018ea28087015c02e814d1082351c01b81530026018401585e50492497442d943b07ae010c76d407d802e09fc14082a102ed01ae6a38013050a0a3414485411a9a09fc4b282a10e1500de02e8057029a21040b98d4712da36d40358037050a4c2ca2480b5031e050a01bc05d00ae05cc77b814d1b6a206c36b87811a8e25b400984331dde470c1eb803680d7015c0b98ef700ba05346da881b0daa1b7c030802b06de0e3c7318ecd09d60bbc1768ea1085a3ffc770405780ba020402b806b07ba004a035c06b1ded01be1eb8eee80d715a41ef83db003e3bbc2198db480af017404083df07b6015c1ee8013003e01ac31381c908663aba035c05d0102015c1ed83df0ad2007c0358d5d086634fa035c05d09e6266c04083df0a4e15a400f884104261b5c3c086d51f7e015c1ed828d00d6265c4dd83cf019e3b5c1ff831a80d70a3432787b10996083a02bc05d13360f7c1ed8d631de60f741e78057002501767098e171c360f6c70a805d1c2201ac2198d8c80d706840a68e0d0762335a02ec3db1c2a109470d405b87d600a201bc5790a9e3b6201ac015114e00d421a8d8c806b00044538037108200541fd80d5050a151411980770026411c01a82e304220de436a86d71b663efc3c083e309760f4469f831b1b490166000934d108100de00a88a71b0621041d9890f02ae0fea00ac841006e0054027c0e502ae3bb201bc015208e210470d803304aa09446868e651dda01dc0098ec501aa0a1411b83790daa1b5c7798fbf0f020f8c1e884bb1ac60c6c76d4015809e210403b80150002386c90e86b307be0f6c1e78f15006e358a02bc0671db5013e776884100ee004c70d8db907be0f6c6b18ef3030e055c3dc81eb00970f3c76d400b80623bdc00583cf07b63b6c7798067030e013a008ccbf002101262508189066e0e1c222403380021512008c2ff002100a60008524803f00cc00f80290bce01241a7814f022101260248033003e00a416f814f1c550126019801f00520b7c0a78001247e3a94214944f0c8a3aaa019c01f002600cc302804901ca000402582330a89012e00080491d8a309c36e86350c8a157c25d83d1038a3b6a024d23f0f2a0f3c1ed80379db6019c77940338c0a358a00fc013051a007c0198fa124621a0a019c001003e004c14680ed0a4e179c0a78d5107060dac16f8121003615c40208509023a172a00fc013051a181491f8fa100360b7c05f801f23b500a60098527003648fc08583cf07b600a4327924b1aae3b64336814f1d5100a627a8527042a1b547df8d071d663bbc76b8d5d03d620544098463078207740b5818b0d861cf41d892dc8037004c27a801b19fa00a40198ebf0c9e00dc75c826d24963a041048cc8806f004c00d80331d7e193c67e802918d20f546a98cc91fda440c36b84cb0a9a152c3c08e7f0aee0b040a78ea48067006c00983e31aa6010c1e88eb88037006c1f1801b002610a4019804300920f4401b8ed280930f4468040438976026201bc3b3075e12ec04c8ec700ae3b62019cd5919720ebc34180571aa9006e2f3842f0abe0004683814f075e3b2c91484431e42086424b40138036342c009814d1dd5007e000801f1c0a0a146bd8361067a4acc1978496803f0a140a3401b8026006c76192311df23bac91f8ef507623b3c1ed81a11de21094771401b80020184009839b076651347758ef50c0a191477c84291dc5004e0098015802a0f6c77840159b6e18142198ef880273b0c6db84350c0a3be2000c0130196016c02c801f00020054879805509ce4d7c16a80130196016c1c68307060a16fc2e2945502aa0d4200ac0130196016c00f8001071a0bfc18b840119be0164086801b06de181416c401380b6005401b801f0026181420085bf04ce00ca00ac049002a000401b801f26be004c11586050802010c0198cff00961282019c01b080e00040194037802a010c02c4013802a010c00981f706d2365c00a80370087010c0d58144806f000400f935f0cde005400981f701ea44cc099877b10d1005600f8013000207dc00a81cf00a2016c01b836880b3004c0fb82ce8093016c000804900b2))) (q (q (ReplayFast.packedGroup 6 0x16da000c01d00b6138c017809b008e015c0009067001a0d645868f4720862bfa02dc00100b60034023908480b700bc02b800106ba10541ab8a61049229b42f89042808f00bc000848b008e016c1ae8a6c80b700045e5800c808f0004245801d161900be124800103c2015c24690290eee1c9c01790eb001900be017808900b6025c18b800103c2015c24690290eda1e5c3b59021030602f402380bb16a5011e2c880472536459c2e7402f8112016c02e800103c2015c24690290eda1e5c01780af001902f600083570ac502ee1c98357169102be8be8357172a0e4c5c4408980b6025c18b805d0002078402b848d20521dc43c7808908da1454299838b19da003424d842b01a213fa044c00100ae12340578089017614bc2fa8e74815f14b42c692a0811300040f08057091a40a402d80af0eda1e5c0c18393011203c205dc00103c2015c2469029012e02bc428884d003a02ec0668e74817712342f4862721aa122495040af80021dc43c78057003a14cc71e82eb1cea16342c585f10bd217d447b88f31fdd016e02e800103c2015c24690290ee21e3c0c1801d09c621dc4398afd00b62a042998e3d05d639d42c6858b0be21b8202dc01d00b645f479d40978002015c0f080c480bb184400081e100ae1234814876d203a1dac3af876f0f3e1d6434a805d017a02bc05d809710160c5c2f8850703e623c41ab929b173e2d4c0b4860b0316042c21680e7026a4eac5de8bc3025a038c0ac812500520fe40bc870a815f015c00081e1091a40a43b7879f015e184419180da815f02f402e80af155d036e2998630817b00040f080bb0c22000400e8f47101502ee2988056815f184400081e100ae1234814876d0f2e4a341c9832301130d5c550405d8002003419094ac80b7015c00e853101c9015e00e804d000200bc006807900ba015c04c835706ba02bc07e80be805f2f2c000c0bd09fa0224000802f00b6396c0808b4d049200340f18531063d016e017800d00022c14554402f811213f40178aa901b6016c5d88001062e0924440853301a22d342c880bb07161e4c3c486bd204238ca068c1f306ae433c06881230bda09c43e587d51ff249fc15990ab002e097a017c08900022f24344835d14ce036c02d8bb109fa09241ab8b990c7a05a40758b8f005e2d34867826321d21c443d6839281d723c4337808909fa45f466c8b4d042e188206dc4fd03ba0d74533400181b603bc075813f1552055c0008173001a16a419883bf28961ef48b640ef81b603bc0758089155214d468480010b520032000c08901d62aa429a84fd01de1a5c0f18853100e00045a640eb817a03bc04484fd021a003434b883708ee3adc5d881bb037a02ec5a680eb2312041468b8b99042e098c17e8b8e821b0cd406d40ef81b6022427e806515520cd400684490491036e5e486050ae902f600e8b06815707bc004408f8a6e03b2022d269081100961e2808b08ba02ac6018c0b017a29dc0fc848f004a0a640228be51ff6098c35482a9235101160128c0b078a02ac60180bd14ee07e4592829f001a04542a18ff3058a0aca012cc0b078a022c0558c03017a29dc81687710f1e1db480e876b204207e424786950a7a254c4a78b710b2202ec02391b305364854012808f0aa2011419c81190efe0032022c08b16e2164460583c50156300c05e8a77205a1dac810848f008e253c4a981f92366009404787710f1e1a5490a80bb053615440a0856f053a0114880871117ca09a439640bd98160f1404580ab1806126424590b10ee21e3c06d858f25be02f206dc0ab18060f140458c0b091642c43b6879709322fbc87e8be50fd602f659280b306f902ae0558be51816022c34483c503de29dc0ee87d9049102ae04583ff17de0f140bf8649092a11e41dc90cd0e7a1e242c78339181602f496f8b2506b602ac53b8941021a0bb425640bd8772022c60583c507fe12545f7858f219a1cf43c492df164a02ac1ad8a77017a18148e184911d3502f61e2808b07fe2fbc2c78c0b219a1cf43c492df164a0d6c53b81dd092a0a7c256800d0e8e1afc3a08705017a0a643448273209a477c06d806126021bbc36a8ff501de04dc30f91c3022a0ba2077c52b02fe192491980ee821b0f140ee808b0d122dc405d83ff17de4334139853b163e520c3a3873d0a221afc3c486e301b6477c378927a81570f14045826304de2dc481886fd0e8a43344e9402f8b2202ec1b880ab005d0426299887a80f700740264069805a510a00ec01d00f6042466386051f4201a421983db0fa5042603b8003071207bc1428368803b0f7c00e807b850a04240a3802d06ce00f42ac853f00f618742588229040d0426039810d029204f41428e05022e00cc24f810912bd045e086814d029e206400991dd0cd2154c076410992ca0424389410d80e64752084c2a106e901a666384351991003e2838065155d0016002800f00d2151a082d0cf0051000610b80008203345c01440ff8a56085c12c403183da00c207cc233006503c655188ef145903b617280e8800300040eb40eb800204a2074c00102410136000804c81cb000415740e38002140a070c0010c89037600094b081af000468f40d380023462067c0010a1d033600090c4819700049ff40c9800241c2063c0010d4102fe0008a68816b00045c840af80022e6a054c00116dd) (ReplayFast.packedGroup 6 0x44202dc003007a0cc40a58605242e016c85583be80e7000c1ab807300f2000c1c48001007a0cc401980570a6a342203cc00307121a7c87f814b1afe181405640738002000c01e807516fe2d5c2998329066200cc758404f803a00f4034804f003a01940c84069832207940ee845715ed013e00e8af90322013401e82e715ea013c1ff8af6809f0074026819115f200f42998033077e342473a8ee906de05340834003801a00f40278069000611cc29a81ef094a00cc20d81df077e0cac0fd935f011a107a001c069009e007401e80650a6a01cc03c800315ee02cc01983bf1a121e2c15684d927e501e60f7807380d200f4006869703c61eec29a804f00e6078c5bf832b11164992039c069001a0ffc5bd8a55228a1c7c86087970cc61f445bc4069809e003401e807f00ea00dc0f7806f228a1c9435e884707fe0282027c00d007a013c4418082809f00345ce800d160a00f601e8a9b009e07bc515404f953a1244034800d007a2a6c0538a9d006603b41c48eef00020f6c2f98605009d01a627d81dd01d200f454d8a9d0d1245141ff912f153100f627d80e90002029c2fc80ed1ce900a60148077007a0f3c1ed83df006608cc43a405b80021aac0c4403d805200f41ef8605247e141403b8033052e037402d83c3069200043ff818880b70e1c0008077019e12f42618189157e03d201ec0d50053181491f8046804b0594108401f81ee466a00dc14d0036053c4cd826101da053400f801b1dde053c01292311d8233fc21184df1dc1009600b8ef7085e3b0200fc4bb0006053400d83e307b6007c264401b803a48fc3028025029a12ec001802907c60f4400983eb003e411c7078e0b1c36350c2148fbb1c2217f4070801a804b01cc91f805b029a00f4012801f12e900f691f8605005a00f414a405b829a053c02d8605247e25d431a944f05be006a02dc14f029a0ffc0198cdf04ad006e302923f0c6a006c4ba404582b609da021c00d003a07bc0f3804d0182003417c8000804b000c02d400f82ea02cc24c8068801b035c019800f001a00740218001004a032c1948085010e250c4a3806500f2085c15e86eb0dd21e8c3c680450b65021601280430002003406b832927164f1c3b74045865216dc24986670b161634254862a804b007406b80430002003c601800d03ca022c34a87bb00ca16945b88bef008a017c0f4802517fa2c941ad80c718162f945f391f30902040c0b684652312098c1dc8cef02de0ac2022c02517fa022c34a81e5129e29dc78492e10f063ed495090d50eda02e40488663203a23e43bf80f280870f1400783cd013a00cc00680010652010c1e280010652027402f83bb0c0a0422021c0930189003e0068043008a07bc29a8065077610342488033078a17c404283ef11421e943ae8731001e0eb404480010c0a0ca408a8109029e150a044c495012d021622c8e92808b021404c8459012a02241cd81cf01ae00cc25d80451a3502660428089012a035c0198de9086a38fa04ac0850066003401c80df00e10226006817301ae00cc760408581ae012e0198d088087022404283ff0146125404e800d00ca010c0f780950066035c04c845900960e842488f69252234d204cc089010a125406b81ef012a010c04bc49102b90226021848508ba027400680650116035c34385f10112012c06492070c1e120a044c03308b234c47c890a9011a0ffc98b4079877e0036568807300f2025c56380e9011215c454380a701ae1a3c0f78a330be2124490387a50f3a1e8c3ae87310f2e1e3c00783930fc62b2455e8a97092a003204bc0e900f213dc05383ff158a02341cf92dd0e7a1e24205408d88b207d409684552412446c30b84950831022607480a701ae00cc34783ff158a163c2d8878d0f261d643a28441158e11647c74079959603a405380d709ee017673a85f30001016e28e802880af020c01b807d05f601aa023c8410001003e30785b4801b09bc50c4009864e2162000c00100b60034895800100b60034124805d0a621a7c01980091dd2003c87f8d0880130024000824900ba14c48e180470c0a28b4019849100ad0026000824900ba14c48e18605001208cc03280331d2634ec25d8157039e063468d836f0479017602d800d00ba00741ae804c80bb02fc00080790922470c3028ef309763bb202dc249011a025c02e805b001200040f7809901121be204cc009176a2e3448d8a64811300040f7805d011a14c404b808901322854532914521821c7c33187970fa102660048bb5175d023604b800900ba016c1bd8001155e2edc1cb8a15063202245de405d80b603a4000807903de02fc02e83770112023404b80a507460e8430291c3092219947b3409787fe0002044c33303ea11647eb8b0b018624a400283ed00da178c3ef405d800201e40f780bf0492246c05a405b960a002411981e3049200cc06692650e421ba403283a7049500260008507001207bc24884148013000400482490132141c895846d0a6600cc30291c300af3e5c25d8e92801302640008507001a00242718571015611ba004c00d0492141c02384150012470c02d80570666246c27f40578492141c8e1805680b7003404c85070d1204ec2364057801a002420a80990a0e01cc298942712360c7c23684ff093645bc1488d96808f07bc000402f8b221bf43c985cf01fe)) (q (ReplayFast.packedGroup 6 0x8600385ee803f001c0694017800e1392009c007167d004600384e0801f001c59e400b803602c2003c007001e00cc00480ed05ca023c04080650022005a003c00f0066002400980ed001e0004005803300120a141df80070aa5003e007801b0031003e302800f000200a401a400f8c0a003a008c1570031003e0008189002200d41ef800f04b600bc00c400f800200d41ef8189001e0042001d17d000500260048e168033002470940178012335a009c0091c1100367e2800280170be400640098016181400d800100123a5a005c0010c0a0624004c0190052002426680168013006426680770016007400c80290012004c16981cd01a600c2009c00b000200640148009121e360c12280ec8017002c00c80290012226a005c00b07be0062005c019099a0064014800b00320d3c0098001005636c2009c0770002004c00e80190052002400d8337004e0cfc01286d50dbe0bb400c80290012243c6c1851100a5004e00c801f099a0f7c009401f803200a4004826104b60bfc9f1804101f6007c0104013803200a400482610002096c17f80770466007401380250daa1bbc009801900520024130825b05fe01dc65f835e80270d840168339002600ac6d1927b1a7d00be17f93e300ee09d42e88296805b0d0419e401f904a15ca00cc01f005a007c00c8fa50bba3ffc00d800920823fcc73940219f4a136c9f1823100aa15ca00cc01f005a007c00d8009200e0da40e6801e80130064004802107360004030923102960d4c0be402180760472004c019243e00641ef80090031003e6a38cbf06660b24269839c8013351c0008009002600ac69f83cf07b6003c0338db2803300640a5801f8002181401a40198032000430281108033004401c811c80231814023400f9b5a3b5c2198eda801308cc008800900a2003c00f800d039e01c401c8001064a210493f8d228013002426e803e8013003c119801f001a00740048297002603e402680211d163ac46af832506561e6442984e0802303e41df400f805e00240078037003e00040a8813f0466052c008805f0031004603b8010803301dc0c4836310560d2485484a6801f014411980370032007c943800f0542225c42b40378466007c0b980090ac2010c1b4402f8002052c1df860500b1007e000820b046600bc444800780a2034c0388007003e02c2017c0010466073c01983bf00a201c401c80b1122e1e42010c23301a5003e0a8814b0002010c198800e803f05440a583310002003e96490a90091002611980f9048100167468773005d000e001803d001244ac00f800f00122dcc05484af16e24e3c0028b6911421e943ce87310ea21e5c04f849121c20e4c21b8b6b009e103c9e94005801e002425780050306027a002c00f01522dc42988009271e008400f8b7314a6124422c812d000a0c5c3a681b7081e0ffc2294005825a002422c81f5001e02a4298801f16e61a24001803d000a2c2c030806d006e1e94314860d0c2238d48208b550bb612ac1f68194806f1c6c3a883b5086e0e7c20784508043007c007854316e5007e0078009095e027c08a80008013002400f800f16da0d5c010400f801e011423d803707fe2ed45bd4045801e000402280370d2e0c9c1bf87230f1e0ffc025840b08bd012e0258036808b00dc20d8b8717aa0ffc5bc400f801e00245bf400f8002003c193837b012600dc34b801d0a62016c9e587250ee6210c23988b9116a245418080450b1616342fb85eb00963fba02dd32d14ad003e0f7800f00122e02007c1ef000200dc0078b7f08e6012e0f1804a806f00dc004807503de01bc04191450e3e1e5c03f81e30fa219843d08000809714c42f9832700890086027801d0012017457b804d00d22bec438886f03222be40f786890c7a026c0b485f1072612449c887b700b63e9c89e8113021e1af415a806300410026004804a80bb000c01e804f11e21a14000912b06ba2e042398a5703ba1f6202dc7b50f1e1ecc3cf8531113d013e28b807d009e2d745b2800916c20ffc5da8b5e809f2d940048b61000644ac01e404b801e2e1a004c04f0096003c5b9803700120002027c00f009e0d7452e835716ce422c000404f801e007457d404b88f6003e025800f003a0642007c04b0836000402784750be60c9c94b84b5001e4e5c252404f86ba12941ab8001096e145a025c04b009e01741ae805a80bb013c5e58b7080b7007457c404f809e012c0f28003007a00b402d805f00ae3a343bb872700ba01ac10e926480d7000c01e805d16aa23d4000405d805a07a409588ab13a1016e054805f005a07a40f28003007a21fc035812b13a2018445580b7214647c2027c04b06ba01ec0278e8d0ee21e3c4364057816e1f8403094e8809f000c01e804f06ba0d642b88af115de0bec000404f805a04ac41d806101b222aa025c04b14b601bc298805c8097012c02788ef0151013e02588ef16e2123c0f280570001012e000804f14d612dc02581e5091e015e1668663287d013e04185f30f8207e403e83570099012e57c835716c9000e1198002803f007457b4003807a007c00180331041000e01e80030662181400081f300660efc6fa8048803f013c001800106ba0d5c039803d003e016c1948cfb0662015c299804a80b7296c5b2855d170d007e001800106ae00f402d80b1061604e400f83bf061e) (q (ReplayFast.packedGroup 2 0x6400f802111e219c434283350002006c007800500ae000c00680070c0a064a007c01d0002006c009800f0be600563028014803f00740124009803e0022010c02103de00aa010c019003a00b418b80250052008c010402d80160002003c007005900ae00383688053001c0604027800e0352012c0070099) (ReplayFast.packedGroup 1 0x801d00660022000c00122560082000c019003a000c00b8011000217cc00d80148007006400e80010006002c01380088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30966 : (runProg 6 (evenMask 217) (s30966,get4 s30966 0) p30966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h44 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4827,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5747,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R Z7185 u82 82),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4270,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R Z5194 u90 90),Z1074,Z1074⟩,⟨Z2351,(R (R Z6395 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5329 u90 90),Z1370,Z1370⟩,⟨(R u113 Z2568 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3553,Z7596,Z3553,Z3553⟩⟩,⟨⟨Z669,Z4694,Z669,Z669⟩,⟨(R Z1629 u30 30),(R Z5505 u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u102 Z2791 102),(R Z7028 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3813,(R Z7836 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,(R Z4899 u124 124),Z951,Z951⟩,⟨Z2135,Z5954,Z2135,Z2135⟩,⟨(R Z3068 u124 124),(R (R Z7222 u44 44) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4314 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,(R Z5223 u90 90),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7498 u24 24) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4492,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,Z5369,Z1401,Z1401⟩,⟨(R u113 Z2632 113),Z6845,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7657,Z3616,Z3616⟩⟩,⟨⟨Z710,(R Z4728 u126 126),Z710,Z710⟩,⟨(R u36 Z1770 36),(R Z5534 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2841 127),Z7065,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R Z5074 u90 90),Z984,Z984⟩,⟨(R Z2214 u44 44),Z6087,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7264 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4366 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,Z5255,Z1274,Z1274⟩,⟨(R u104 Z2498 104),(R Z6726 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3418,(R (R Z7528 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z600 76),Z4536,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 Z1478 94),(R Z5415 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2696 u100 100),Z6898,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3683,Z7744,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z741 15),Z4781,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),(R (R Z5579 u90 90) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 Z2897 104),Z7104,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4236,Z141,Z141⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5103 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2304,(R (R Z6238 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z380,(R Z4406 u90 90),Z380,Z380⟩,⟨Z1304,Z5307,Z1304,Z1304⟩,⟨(R u113 Z2534 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R (R Z7554 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z616 76),Z4632,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u126 126),Z5450,(R (R u94 (R Z1548 u90 90) 94) u126 126),(R (R u94 (R Z1548 u90 90) 94) u126 126)⟩,⟨(R u113 Z2743 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,Z7784,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z762 15),Z4802,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5658,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2956 113),Z7159,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4854,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5751 u126 126),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4290,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,Z5200,Z1083,Z1083⟩,⟨Z2358,Z6455,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z455,Z4454,Z455,Z455⟩,⟨Z1381,(R Z5337 u90 90),Z1381,Z1381⟩,⟨(R u113 Z2573 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R Z7626 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R Z692 u30 30),(R Z4704 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5509 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z7035,Z2806,Z2806⟩,⟨Z3826,(R Z7843 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4144,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,Z5057,Z964,Z964⟩,⟨(R u42 Z2144 42),Z5991,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3092 u44 44),(R Z7234 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z287,Z4324,Z287,Z287⟩,⟨(R Z1176 u88 88),(R Z5231 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6619,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R (R Z7504 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4500,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1409,Z5391,Z1409,Z1409⟩,⟨(R u113 Z2636 113),Z6854,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7679 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z715,Z4752,Z715,Z715⟩,⟨(R Z1815 u100 100),(R Z5539 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4190,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z991 u24 24),Z5082,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2223,(R (R Z6114 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4372 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5263,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2510 49),(R Z6731 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R (R Z7534 u24 24) u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z604 76),Z4540,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u94 Z1482 94),(R Z5419 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2700,Z6920,Z2700,Z2700⟩,⟨Z3704,Z7756,Z3704,Z3704⟩⟩,⟨⟨(R u79 Z745 79),(R Z4785 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R (R Z5583 u90 90) u126 126),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2914 49),Z7114,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3911⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4246 u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1038,(R Z5112 u90 90),Z1038,Z1038⟩,⟨Z2327,(R (R Z6361 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3244 63),Z7333,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4410 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1313 u30 30),(R Z5311 u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u113 Z2538 113),Z6764,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R (R (R Z7558 u24 24) u44 44) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z621 15),Z4640,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u126 126),Z5458,(R (R u94 (R Z1552 u90 90) 94) u126 126),(R (R u94 (R Z1552 u90 90) 94) u126 126)⟩,⟨Z2753,Z6979,Z2753,Z2753⟩,⟨Z3756,Z7791,Z3756,Z3756⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4809,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1975 102),(R Z5705 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u42 Z2968 42),(R Z7164 u44 44),(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R Z4858 u126 126),Z887,Z887⟩,⟨(R u42 Z2084 42),(R Z5835 u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z258,Z4298,Z258,Z258⟩,⟨(R u94 Z1110 94),(R Z5206 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u42 Z2367 42),Z6535,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3270 63),Z7433,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z476,(R Z4462 u124 124),Z476,Z476⟩,⟨Z1390,Z5344,Z1390,Z1390⟩,⟨(R u49 Z2598 49),Z6817,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,Z7643,Z3589,Z3589⟩⟩,⟨⟨(R Z697 u30 30),Z4712,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z7043 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3830,(R Z7847 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5061,Z969,Z969⟩,⟨(R u42 Z2154 42),(R Z6035 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3096 u44 44),(R Z7248 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u102 Z291 102),Z4350,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,Z5235,Z1181,Z1181⟩,⟨(R (R Z2475 u40 40) u44 44),Z6705,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3378,(R (R Z7509 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z551 79),(R Z4508 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1426 76),(R Z5396 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2664 36),(R Z6875 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3658,Z7684,Z3658,Z3658⟩⟩,⟨⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),(R Z5562 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2880 u40 40),(R (R (R Z7090 u24 24) u44 44) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4199 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z5087 u126 126),Z1005,Z1005⟩,⟨Z2237,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2237,Z2237⟩,⟨Z3198,(R Z7289 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),(R Z4380 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1290,(R Z5267 u126 126),Z1290,Z1290⟩,⟨(R u113 Z2526 113),Z6745,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R (R Z7538 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z608 76),(R Z4546 u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1492,(R (R Z5429 u90 90) u124 124),Z1492,Z1492⟩,⟨(R u49 Z2707 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3713,(R Z7762 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z750 79),Z4793,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5604,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2932 49),(R Z7132 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3943⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4255,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1052,(R Z5125 u124 124),Z1052,Z1052⟩,⟨Z2340,(R (R Z6370 u24 24) u88 88),Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7342,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R (R Z4415 u90 90) u124 124),Z406,Z406⟩,⟨Z1349,Z5315,Z1349,Z1349⟩,⟨(R u49 Z2544 49),Z6777,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R (R Z7562 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z646 79),Z4674,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5462 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2768,(R Z6996 u44 44),Z2768,Z2768⟩,⟨Z3761,Z7796,Z3761,Z3761⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4813 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2002 u40 40),(R Z5731 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2977 42),Z7170,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,Z4891,Z922,Z922⟩,⟨(R Z2130 u106 106),(R Z5866 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4306 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨(R u102 Z2383 102),Z6555,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),Z7465,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4472,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,Z5360,Z1395,Z1395⟩,⟨(R u113 Z2621 113),Z6825,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,Z7649,Z3596,Z3596⟩⟩,⟨⟨(R u94 Z705 94),(R Z4720 u126 126),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7049 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3854,Z7852,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4174,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,Z5070,Z974,Z974⟩,⟨(R (R u42 Z2162 42) u44 44),Z6051,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u63 Z3126 63),(R Z7255 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4355,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,(R Z5245 u124 124),Z1248,Z1248⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6717 u24 24) u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3394,(R (R Z7523 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u76 Z593 76),Z4524,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,(R Z5411 u126 126),Z1447,Z1447⟩,⟨Z2680,Z6881,Z2680,Z2680⟩,⟨Z3668,Z7737,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z731 15),Z4771,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5574 u90 90),Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7094 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5099,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u76 Z2275 76),(R Z6199 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3232 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4400 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1297,(R Z5301 u124 124),Z1297,Z1297⟩,⟨(R u113 Z2530 113),(R Z6751 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R Z7543 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z612 76),(R Z4552 u126 126),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1529 94),Z5440,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2732 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3719,Z7767,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z755 79),(R Z4797 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),(R Z7140 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4262,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z5183,Z1063,Z1063⟩,⟨Z2345,(R (R Z6386 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7394,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4420 u90 90) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5325 u124 124),Z1361,Z1361⟩,⟨(R u49 Z2548 49),Z6790,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R (R Z7566 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),Z4682,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5486 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2778 u38 38),Z7006,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3765,Z7816,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z794 79),(R Z4822 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2010 104),Z5743,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u42 Z2981 42),(R Z7175 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4836 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5748 u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z7187 u82 82),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4272,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z5195,Z1075,Z1075⟩,⟨Z2352,(R (R Z6398 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4438,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5332 u90 90),Z1371,Z1371⟩,⟨(R u113 Z2569 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3555,(R Z7600 u44 44),Z3555,Z3555⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5506 u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u102 Z2795 102),(R Z7030 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3816,Z7837,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z952,(R Z4900 u126 126),Z952,Z952⟩,⟨(R u42 Z2141 42),Z5955,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3075,(R Z7224 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u102 Z283 102),Z4318,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1168,(R Z5224 u90 90),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7500 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z529 15),Z4494,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1403,Z5370,Z1403,Z1403⟩,⟨(R u113 Z2633 113),Z6846,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4730 u124 124) u126 126),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1812 u100 100),(R Z5536 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3862⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4184 u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨Z2217,Z6091,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z7279 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4368 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z5256 u124 124),Z1277,Z1277⟩,⟨Z2499,Z6727,Z2499,Z2499⟩,⟨Z3451,(R (R Z7529 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z601 76),Z4537,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u94 Z1479 94),(R Z5416 u126 126),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3684,Z7745,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z742 79),(R Z4782 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R (R Z5580 u90 90) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 Z2899 104),Z7108,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3885⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4240,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1023,(R Z5104 u90 90),Z1023,Z1023⟩,⟨Z2318,(R (R Z6294 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4407 u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1308,(R Z5308 u124 124),Z1308,Z1308⟩,⟨(R u113 Z2535 113),(R Z6760 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7555 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z617 76),Z4634,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u126 126),Z5451,(R (R u94 (R Z1549 u90 90) 94) u126 126),(R (R u94 (R Z1549 u90 90) 94) u126 126)⟩,⟨(R u113 Z2744 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7786,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z766 15),Z4805,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5659,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2958 113),Z7160,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4855,Z875,Z875⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5752 u124 124) u126 126),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z244,Z4292,Z244,Z244⟩,⟨Z1086,Z5202,Z1086,Z1086⟩,⟨(R u42 Z2360 42),Z6479,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3267 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1382,(R (R Z5338 u90 90) u124 124),Z1382,Z1382⟩,⟨(R u113 Z2575 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7627,Z3575,Z3575⟩⟩,⟨⟨(R Z694 u30 30),(R Z4706 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1659,(R Z5510 u90 90),Z1659,Z1659⟩,⟨(R u63 Z2808 63),(R Z7037 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3827,(R Z7844 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,Z5058,Z965,Z965⟩,⟨(R u42 Z2145 42),Z5999,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3093,(R Z7235 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u102 Z288 102),Z4326,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1177 u88 88),(R Z5232 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6659,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R (R Z7506 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4502,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,Z5393,Z1412,Z1412⟩,⟨Z2647,Z6855,Z2647,Z2647⟩,⟨Z3652,(R Z7680 u44 44),Z3652,Z3652⟩⟩,⟨⟨(R u94 Z716 94),Z4753,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1817,(R (R Z5540 u90 90) u124 124),Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4192,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z995 u24 24),Z5084,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2224,Z6131,Z2224,Z2224⟩,⟨(R Z3175 u126 126),(R (R Z7285 u44 44) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4374 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5264,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R (R Z7535 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z605 76),Z4542,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u94 Z1483 94),(R Z5420 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2701 49),Z6929,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3707,Z7758,Z3707,Z3707⟩⟩,⟨⟨(R u79 Z747 79),Z4786,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R (R Z5584 u90 90) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),Z7115,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3919 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4250 u126 126),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1046,(R (R Z5113 u90 90) u124 124),Z1046,Z1046⟩,⟨Z2328,(R (R Z6362 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3247 63),(R Z7338 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4411 u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1314 u30 30),(R (R Z5312 u124 124) u126 126),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2539 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3512,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z622 15),(R Z4644 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5459,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,Z6980,Z2755,Z2755⟩,⟨Z3758,Z7793,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z786 79),Z4810,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨Z2969,(R Z7166 u44 44),Z2969,Z2969⟩,(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4048 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z888,Z4877,Z888,Z888⟩,⟨Z2109,(R (R Z5837 u124 124) u126 126),Z2109,Z2109⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z261,Z4300,Z261,Z261⟩,⟨(R u94 Z1111 94),(R Z5207 u126 126),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2372 u38 38),Z6539,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3271 63),Z7444,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4464 u124 124),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1392,Z5348,Z1392,Z1392⟩,⟨(R u49 Z2608 49),Z6819,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩,⟨⟨Z702,(R Z4714 u124 124),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5519 u90 90) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2820 63),(R Z7044 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3831,(R Z7848 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨(R u42 Z2155 42),Z6042,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3097 u44 44),(R Z7251 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 Z293 102),Z4352,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R (R Z2476 u40 40) u44 44),Z6713,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3380,(R (R Z7510 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z555 79),(R Z4510 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),Z5405,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2665,(R Z6877 u44 44),Z2665,Z2665⟩,⟨Z3661,Z7686,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z727 15),Z4768,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),(R Z5563 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7091 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4200 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z5091,Z1006,Z1006⟩,⟨Z2238,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2238,Z2238⟩,⟨(R Z3200 u30 30),(R Z7290 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z349,(R Z4390 u90 90),Z349,Z349⟩,⟨Z1291,Z5289,Z1291,Z1291⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R (R Z7540 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u76 Z609 76),(R Z4547 u124 124),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1493,(R (R Z5430 u90 90) u126 126),Z1493,Z1493⟩,⟨(R u49 Z2719 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3715,Z7763,Z3715,Z3715⟩⟩,⟨⟨(R u79 Z751 79),Z4794,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5605,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2940 113),Z7133,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3951⟩⟩,⟨⟨⟨Z194,(R Z4257 u90 90),Z194,Z194⟩,⟨Z1053,Z5144,Z1053,Z1053⟩,⟨Z2342,(R (R Z6378 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7359,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4417 u90 90) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5316,Z1350,Z1350⟩,⟨(R u49 Z2545 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R Z7563 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5463 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2771,Z6998,Z2771,Z2771⟩,⟨Z3762,Z7804,Z3762,Z3762⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4814 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2004 104),Z5739,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,Z7171,Z2978,Z2978⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4128,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z4892 u124 124),Z941,Z941⟩,⟨(R Z2131 u106 106),(R Z5869 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4308 u124 124),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1153 u24 24),Z5218,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2389 102),Z6563,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3298 127),Z7485,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4482,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1396,Z5365,Z1396,Z1396⟩,⟨(R u113 Z2622 113),Z6826,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,Z7651,Z3613,Z3613⟩⟩,⟨⟨(R u94 Z707 94),(R Z4722 u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1712,(R Z5529 u90 90),Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R Z7050 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R Z5071 u124 124),Z978,Z978⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7256 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4356,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1256,(R Z5246 u126 126),Z1256,Z1256⟩,⟨(R u104 Z2491 104),Z6719,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3395,(R (R Z7525 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z594 76),Z4530,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1469 u30 30),Z5412,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2686,Z6882,Z2686,Z2686⟩,⟨Z3670,Z7738,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z732 15),Z4772,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,(R (R Z5575 u90 90) u124 124),Z1886,Z1886⟩,⟨Z2886,Z7097,Z2886,Z2886⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5100 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z6211 u82 82),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3233 63),Z7304,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4402 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,Z5303,Z1298,Z1298⟩,⟨(R u113 Z2531 113),(R Z6752 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7545 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z613 76),Z4626,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u94 Z1534 94),(R Z5441 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2733 113),(R (R (R Z6954 u24 24) u44 44) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3721,Z7768,Z3721,Z3721⟩⟩,⟨⟨(R u79 Z757 79),(R Z4798 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5648 u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2952 113),Z7141,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3971 u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4264,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1070,(R Z5186 u126 126),Z1070,Z1070⟩,⟨Z2347,(R (R Z6387 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7395,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5326 u126 126),Z1364,Z1364⟩,⟨(R u49 Z2549 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,Z7575,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z658 79),(R Z4688 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5487 u126 126),Z1606,Z1606⟩,⟨(R Z2779 u38 38),Z7008,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3773,Z7817,Z3773,Z3773⟩⟩,⟨⟨Z811,(R Z4823 u90 90),Z811,Z811⟩,⟨(R u104 Z2013 104),Z5744,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2983,(R Z7176 u82 82),Z2983,Z2983⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4851,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2064 104),(R Z5749 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4282,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨(R u42 Z2354 42),(R (R Z6399 u24 24) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3264,(R (R Z7403 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),Z4450,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5334 u90 90),Z1375,Z1375⟩,⟨(R u113 Z2570 113),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3566,Z7604,Z3566,Z3566⟩⟩,⟨⟨Z682,Z4698,Z682,Z682⟩,⟨(R u94 Z1644 94),(R Z5507 u126 126),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u102 Z2798 102),Z7033,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3817,Z7839,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z4901 u124 124),Z960,Z960⟩,⟨(R u42 Z2142 42),(R (R Z5974 u24 24) u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3084,(R Z7228 u82 82),Z3084,Z3084⟩⟩,⟨⟨Z285,Z4320,Z285,Z285⟩,⟨Z1171,(R Z5227 u90 90),Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6611 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,(R (R Z7502 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R Z5371 u124 124),Z1405,Z1405⟩,⟨(R u113 Z2634 113),Z6847,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7674,Z3618,Z3618⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4732 u124 124) u126 126),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1813 u100 100),(R Z5537 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4186 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z5077,Z986,Z986⟩,⟨Z2218,Z6095,Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z7282 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4369 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5260,Z1280,Z1280⟩,⟨(R u104 Z2500 104),Z6728,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3452,(R (R Z7530 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z602 76),Z4538,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 Z1480 94),(R (R Z5417 u124 124) u126 126),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6914 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3686,(R Z7754 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z743 79),(R Z4783 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z5581 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2902 104),Z7112,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3886⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4242,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1025,(R Z5107 u90 90),Z1025,Z1025⟩,⟨Z2319,(R (R Z6350 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3240 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4408 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1310 u30 30),(R Z5309 u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6761 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,(R (R Z7556 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R (R u94 Z1550 94) u126 126),(R Z5452 u124 124),(R (R u94 Z1550 94) u126 126),(R (R u94 Z1550 94) u126 126)⟩,⟨(R u113 Z2745 113),Z6968,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3741,(R Z7788 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z767 15),Z4807,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5661 u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2961,Z7162,Z2961,Z2961⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,Z4856,Z885,Z885⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5824,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3018,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z247,Z4294,Z247,Z247⟩,⟨Z1095,Z5204,Z1095,Z1095⟩,⟨(R u42 Z2361 42),Z6490,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3268 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z465,Z4458,Z465,Z465⟩,⟨Z1388,(R (R Z5339 u90 90) u126 126),Z1388,Z1388⟩,⟨(R Z2593 u82 82),(R (R Z6805 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3578,Z7629,Z3578,Z3578⟩⟩,⟨⟨(R Z695 u30 30),(R Z4708 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5513 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2811 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3828,(R Z7845 u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,(R Z5059 u90 90),Z966,Z966⟩,⟨(R u42 Z2146 42),Z6015,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3094 u44 44),(R Z7236 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z289 102),Z4328,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1179 u88 88),(R (R Z5233 u90 90) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R (R (R Z7507 u24 24) u44 44) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4504,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1420 u12 12),Z5394,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2652,Z6859,Z2652,Z2652⟩,⟨Z3654,Z7682,Z3654,Z3654⟩⟩,⟨⟨(R u94 Z717 94),(R Z4754 u90 90),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u36 Z1821 36),(R (R Z5541 u90 90) u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,(R (R Z7087 u24 24) u88 88),Z2855,Z2855⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4197 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z996 u24 24),Z5085,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2229,Z6139,Z2229,Z2229⟩,⟨Z3185,(R (R Z7286 u44 44) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z343 79),(R Z4376 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5265,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7536 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z606 76),Z4544,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1490,(R Z5427 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2705 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3708,(R Z7759 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z748 79),Z4788,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R Z5585 u90 90) u126 126),Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z7117,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3927⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4252 u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1048,(R (R Z5114 u90 90) u126 126),Z1048,Z1048⟩,⟨Z2338,(R (R Z6363 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z7339,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4412 u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1341,(R Z5313 u90 90),Z1341,Z1341⟩,⟨(R u113 Z2540 113),Z6767,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3514,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z634 15),(R Z4646 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5460,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2762,Z6981,Z2762,Z2762⟩,⟨Z3759,Z7794,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z787 79),(R Z4811 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨(R u42 Z2971 42),Z7167,(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z4880,Z889,Z889⟩,⟨Z2122,(R Z5860 u124 124),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4302,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 Z1122 94),(R Z5208 u90 90),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u102 Z2376 102),Z6547,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3272 63),Z7450,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4468 u126 126),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1393,Z5349,Z1393,Z1393⟩,⟨(R u49 Z2609 49),Z6820,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3593,(R Z7647 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u94 Z703 94),(R Z4716 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5520 u90 90) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2823 63),(R Z7047 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3832,Z7849,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z5068,Z972,Z972⟩,⟨(R u42 Z2156 42),(R (R Z6046 u24 24) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3124,(R (R Z7252 u44 44) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z294,Z4353,Z294,Z294⟩,⟨Z1236,Z5243,Z1236,Z1236⟩,⟨(R Z2477 u44 44),(R Z6714 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3392,(R (R Z7511 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z556 79),(R Z4512 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1437 76),Z5408,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u36 Z2666 36),Z6878,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3665,Z7687,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),Z4769,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z5564 u90 90) u124 124),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7092 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4202,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5094,Z1016,Z1016⟩,⟨Z2240,(R Z6186 u82 82),Z2240,Z2240⟩,⟨(R Z3201 u30 30),(R Z7291 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z353,(R Z4392 u90 90),Z353,Z353⟩,⟨Z1292,(R Z5290 u124 124),Z1292,Z1292⟩,⟨(R u113 Z2528 113),(R Z6748 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R (R Z7541 u24 24) u44 44) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z610 76),(R Z4548 u124 124),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1499,Z5432,Z1499,Z1499⟩,⟨(R u113 Z2727 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3716,Z7765,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z752 79),Z4795,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5606 u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2943 113),Z7134,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3959⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4258 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1057,Z5145,Z1057,Z1057⟩,⟨Z2343,(R (R (R Z6382 u24 24) u44 44) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7389 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4418 u90 90) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1351,Z5319,Z1351,Z1351⟩,⟨(R u49 Z2546 49),Z6783,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R (R Z7564 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5484,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2776 u38 38),Z7000,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3763,Z7807,Z3763,Z3763⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4815 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2007 104),Z5740,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u42 Z2979 42),Z7172,(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z4893 u126 126),Z948,Z948⟩,⟨(R Z2133 u106 106),(R (R Z5871 u124 124) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7217 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z276,(R Z4310 u126 126),Z276,Z276⟩,⟨(R Z1154 u24 24),(R Z5221 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6571,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3299 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4484,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1398,Z5367,Z1398,Z1398⟩,⟨(R u113 Z2623 113),(R Z6843 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,(R Z7655 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z708,(R Z4724 u124 124),Z708,Z708⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5530 u90 90) u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2837 127),(R Z7052 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z5072 u126 126),Z979,Z979⟩,⟨Z2209,Z6071,Z2209,Z2209⟩,⟨(R u63 Z3128 63),(R (R Z7260 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4362 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,Z5247,Z1259,Z1259⟩,⟨Z2492,Z6721,Z2492,Z2492⟩,⟨Z3397,(R (R (R Z7526 u24 24) u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u76 Z595 76),Z4532,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1470 u30 30),(R Z5413 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6884 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3680,Z7739,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z735 15),Z4773,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),(R (R Z5576 u90 90) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 Z2888 104),Z7098,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1020 u82 82),(R Z5101 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2295,(R (R Z6215 u44 44) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4404 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1302,Z5304,Z1302,Z1302⟩,⟨(R u113 Z2532 113),(R Z6754 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R (R Z7552 u24 24) u44 44) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u76 Z614 76),Z4628,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u94 Z1540 94),Z5443,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2738 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R Z7782 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z760 15),(R Z4799 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5650 u124 124),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2953 113),Z7144,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4266,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1071,(R Z5189 u126 126),Z1071,Z1071⟩,⟨Z2348,(R (R Z6390 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3259 127),Z7396,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5327 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2550 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,Z7577,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R Z4690 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5503,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u102 Z2782 102),Z7013,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3774,(R Z7833 u44 44),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4824 u90 90) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z5745 u124 124),Z2029,Z2029⟩,⟨(R u42 Z2984 42),(R Z7178 u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4853,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5750 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z4284,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,Z5197,Z1082,Z1082⟩,⟨(R u42 Z2355 42),Z6402,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3265 63),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5336 u90 90),Z1376,Z1376⟩,⟨(R u113 Z2572 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3570,(R Z7624 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z689,Z4700,Z689,Z689⟩,⟨(R u94 Z1645 94),(R (R Z5508 u124 124) u126 126),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2801 u126 126),Z7034,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3823,Z7841,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R Z4903 u124 124) u126 126),Z961,Z961⟩,⟨(R u42 Z2143 42),Z5990,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3086,(R (R Z7233 u44 44) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z286 102),Z4322,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1174,(R Z5229 u90 90),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6615,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R (R Z7503 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4498,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1407,(R Z5372 u126 126),Z1407,Z1407⟩,⟨(R u113 Z2635 113),(R Z6851 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7677,Z3619,Z3619⟩⟩,⟨⟨(R u94 Z714 94),Z4751,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1814 u100 100),(R Z5538 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z7083 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4188 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,Z5080,Z990,Z990⟩,⟨Z2219,(R Z6103 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4370 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5262,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2503,Z6730,Z2503,Z2503⟩,⟨Z3455,(R (R Z7531 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z603 76),Z4539,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 Z1481 94),(R Z5418 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6915 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3688,Z7755,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z744 79),Z4784,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z5582 u90 90) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2907 u88 88),(R Z7113 u44 44),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3895⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4244,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1037,(R Z5111 u90 90),Z1037,Z1037⟩,⟨Z2326,(R (R Z6354 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z7331,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z390,(R Z4409 u90 90),Z390,Z390⟩,⟨(R Z1311 u30 30),(R Z5310 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6763 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3508,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z619 15),Z4638,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u94 (R Z1551 u90 90) 94) u126 126),(R Z5453 u126 126),(R (R u94 (R Z1551 u90 90) 94) u126 126),(R (R u94 (R Z1551 u90 90) 94) u126 126)⟩,⟨Z2750,(R Z6977 u44 44),Z2750,Z2750⟩,⟨Z3746,(R Z7790 u44 44),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z768 15),Z4808,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1969 102),(R Z5700 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,(R Z7163 u44 44),Z2965,Z2965⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z886,(R Z4857 u124 124),Z886,Z886⟩,⟨Z2083,(R Z5833 u124 124),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,Z4296,Z249,Z249⟩,⟨(R (R Z1097 u24 24) u30 30),Z5205,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2364,Z6534,Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u42 Z466 42),Z4460,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1389,Z5341,Z1389,Z1389⟩,⟨(R u49 Z2597 49),(R Z6813 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3581,Z7631,Z3581,Z3581⟩⟩,⟨⟨(R Z696 u30 30),Z4710,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7040 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3829,(R Z7846 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4158,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z5060,Z967,Z967⟩,⟨(R u42 Z2153 42),Z6031,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3095 u44 44),(R Z7237 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z290,Z4348,Z290,Z290⟩,⟨(R Z1180 u88 88),(R (R Z5234 u90 90) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2454,Z6695,Z2454,Z2454⟩,⟨Z3375,(R (R Z7508 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z550 79),(R Z4506 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,(R Z5395 u124 124),Z1425,Z1425⟩,⟨Z2658,Z6870,Z2658,Z2658⟩,⟨Z3656,Z7683,Z3656,Z3656⟩⟩,⟨⟨Z719,Z4757,Z719,Z719⟩,⟨(R u36 Z1822 36),(R Z5560 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2859,(R (R Z7089 u24 24) u88 88),Z2859,Z2859⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,(R Z5086 u124 124),Z1004,Z1004⟩,⟨Z2236,Z6155,Z2236,Z2236⟩,⟨Z3194,(R Z7287 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),(R Z4378 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5266 u124 124),Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R Z6743 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R (R Z7537 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u76 Z607 76),(R Z4545 u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1491,(R Z5428 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2706 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3710,(R Z7760 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z749 79),Z4791,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z5586 u90 90) u124 124) u126 126),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2927 49),Z7131,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3931⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4253,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1051,Z5116,Z1051,Z1051⟩,⟨Z2339,(R (R Z6366 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z7340,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4413 u90 90) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z5314,Z1343,Z1343⟩,⟨(R u49 Z2542 49),Z6776,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7561 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R Z4648 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5461,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2764,Z6992,Z2764,Z2764⟩,⟨Z3760,Z7795,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z788 79),(R Z4812 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),(R Z5730 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,Z7169,Z2972,Z2972⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4881 u124 124),Z917,Z917⟩,⟨Z2125,(R Z5865 u126 126),Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4304,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5211,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2378,(R Z6551 u44 44),Z2378,Z2378⟩,⟨(R u63 Z3273 63),Z7458,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4470,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1394,(R Z5350 u124 124),Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R Z6824 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7648,Z3595,Z3595⟩⟩,⟨⟨Z704,(R Z4718 u126 126),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2824 63),(R (R Z7048 u44 44) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3847,Z7850,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4172,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z5069,Z973,Z973⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z6047 u24 24) u88 88),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u63 Z3125 63),(R Z7254 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1241,Z5244,Z1241,Z1241⟩,⟨(R Z2478 u40 40),Z6715,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3393,(R (R Z7522 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5409,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u36 Z2667 36),Z6880,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3666,(R Z7736 u44 44),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z730 15),(R Z4770 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5565 u90 90) u126 126),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7093 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4206,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5098,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2241,(R Z6195 u82 82),Z2241,Z2241⟩,⟨(R Z3203 u30 30),(R Z7292 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4398 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1296,Z5300,Z1296,Z1296⟩,⟨(R u113 Z2529 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R (R Z7542 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z611 76),(R Z4550 u126 126),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u94 Z1528 94),Z5439,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2731 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3718,Z7766,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z754 79),Z4796,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),(R Z5607 u126 126),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2946 113),Z7136,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4259 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1058,(R Z5146 u124 124),Z1058,Z1058⟩,⟨Z2344,(R (R (R Z6384 u24 24) u44 44) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7392,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4419 u90 90) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5323,Z1356,Z1356⟩,⟨(R u49 Z2547 49),Z6784,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R (R Z7565 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5485,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2777 u38 38),(R Z7004 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3764,Z7814,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z792 79),(R Z4818 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2009 104),(R Z5741 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2980,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2980,Z2980⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4134 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4898,Z949,Z949⟩,⟨(R Z2134 u106 106),(R (R Z5872 u124 124) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7218 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4312 u126 126),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1155,(R Z5222 u90 90),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6581 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z512,Z4490,Z512,Z512⟩,⟨Z1399,Z5368,Z1399,Z1399⟩,⟨(R u113 Z2624 113),Z6844,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,Z7656,Z3615,Z3615⟩⟩,⟨⟨(R u94 Z709 94),(R Z4726 u126 126),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1765,(R (R Z5531 u90 90) u126 126),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5073,Z980,Z980⟩,⟨(R Z2212 u44 44),(R Z6083 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7262 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4364 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5254,Z1273,Z1273⟩,⟨(R u104 Z2497 104),Z6722,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3399,(R (R Z7527 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z599 76),Z4534,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1471 u30 30),(R Z5414 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2695 u124 124),(R (R Z6887 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3682,Z7740,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z739 15),Z4780,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),(R Z5577 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2891 104),(R Z7102 u44 44),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3882⟩⟩,⟨⟨⟨Z139,Z4230,Z139,Z139⟩,⟨(R Z1021 u88 88),(R Z5102 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2300,(R Z6219 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4405 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1303,(R Z5305 u124 124),Z1303,Z1303⟩,⟨(R u113 Z2533 113),(R Z6755 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7553 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z615 76),Z4630,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5446,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,Z7783,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z761 15),Z4801,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5652 u124 124) u126 126),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2955 113),(R Z7158 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4268,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1072,(R Z5190 u124 124),Z1072,Z1072⟩,⟨(R u42 Z2349 42),(R (R Z6394 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3260 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5328 u90 90),Z1369,Z1369⟩,⟨(R u49 Z2551 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,Z7594,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),(R Z4692 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5504 u124 124),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u102 Z2789 102),(R Z7027 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3810,(R Z7834 u44 44),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4825 u90 90) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5746 u126 126),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2987,(R (R Z7183 u44 44) u82 82),Z2987,Z2987⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30966 ok30966)
