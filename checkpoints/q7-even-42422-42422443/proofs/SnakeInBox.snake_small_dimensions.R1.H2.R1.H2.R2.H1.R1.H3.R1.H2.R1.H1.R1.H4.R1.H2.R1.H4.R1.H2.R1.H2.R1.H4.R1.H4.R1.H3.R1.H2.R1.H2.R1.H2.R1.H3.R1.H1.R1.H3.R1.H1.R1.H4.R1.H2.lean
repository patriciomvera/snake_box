import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s17911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264961079325340647440) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 1044940128051331110) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843423) (lf 990900775847329862) (lf 1843423) (lf 1843423)) (lf 3178821)) (node (node (lf 13624500363) (lf 6420223628153316507676) (lf 13624500363) (lf 13624500363)) (node (lf 4094107697) (lf 945830694041714696) (lf 4094107697) (lf 4094107697)) (lf 16040943819) (lf 3383707)) (node (node (lf 12282159251) (lf 963865983540953134) (lf 12282159251) (lf 12282159251)) (node (lf 100949364644900102929432590) (lf 7748524305053594992660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577781943) (lf 1135014318951071772)) (node (node (lf 303139) (lf 891817738707189768) (lf 303139) (lf 303139)) (node (lf 66526963769431) (lf 972870983906623530) (lf 66526963769431) (lf 66526963769431)) (lf 8658034785) (lf 981897979403911246))) (node (node (node (lf 1335443) (lf 1134986279256752144) (lf 1335443) (lf 1335443)) (node (lf 16443220117) (lf 127550328922168) (lf 16443220117) (lf 16443220117)) (node (lf 876645) (lf 9002983996548232970314) (lf 876645) (lf 876645)) (lf 3227987)) (node (node (lf 9731956871) (lf 8043708243428550230044) (lf 9731956871) (lf 9731956871)) (node (lf 118211393151111) (lf 1044909887320358920) (lf 118211393151111) (lf 118211393151111)) (lf 1958119) (lf 878304191582781456)) (node (node (lf 12550627467) (lf 8265123229802647207990) (lf 12550627467) (lf 12550627467)) (node (lf 12470512453668972429395) (lf 9002983966861419020308) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1153058410315284696) (lf 1116985074618007587)) (node (node (lf 100616656707719) (lf 105012756152332) (lf 100616656707719) (lf 100616656707719)) (node (lf 15034163414) (lf 1044943972181000240) (lf 15034163414) (lf 15034163414)) (lf 3244301) (lf 1008923975214694486))) (node (node (node (lf 1105927) (lf 1116985074618007576) (lf 1105927) (lf 1105927)) (node (lf 3825655833) (lf 1044957722384859206) (lf 3825655833) (lf 3825655833)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 79724190736521) (lf 8264925063722461151272) (lf 79724190736521) (lf 79724190736521)) (node (lf 663561) (lf 972852292208951304) (lf 663561) (lf 663561)) (lf 16577896691) (lf 92369915805720)) (node (node (lf 778273) (lf 9298122896727891165262) (lf 778273) (lf 778273)) (node (lf 6241853525) (lf 120952453464100) (lf 6241853525) (lf 6241853525)) (lf 68727329366077) (lf 1008913530592428078)) (node (node (lf 26940786647049) (lf 990873288258060308) (lf 26940786647049) (lf 26940786647049)) (node (lf 138003407855771) (lf 1098999263142838320) (lf 138003407855771) (lf 138003407855771)) (lf 3359007) (lf 819734300642705424))) (node (node (node (lf 756683911430455428) (lf 963883575726948376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1548349) (lf 118754504335448) (lf 1548349) (lf 1548349)) (lf 16577781959) (lf 3277173)) (node (node (lf 12013723795) (lf 9150566937645734903848) (lf 12013723795) (lf 12013723795)) (node (lf 13893197963) (lf 945837291111481364) (lf 13893197963) (lf 13893197963)) (lf 16980582645) (lf 138551552344088)) (node (node (lf 1564815) (lf 9150566962934502342742) (lf 1564815) (lf 1564815)) (node (lf 135804250415315) (lf 134148203872292) (lf 135804250415315) (lf 135804250415315)) (lf 974943) (lf 1135007172595253302)) (node (node (lf 12550758539) (lf 118760074313764) (lf 12550758539) (lf 12550758539)) (node (lf 68725718556701) (lf 118754504278072) (lf 68725718556701) (lf 68725718556701)) (lf 3326251) (lf 6420223621556246741008)))) (node (node (node (node (lf 1106053) (lf 9150422809263519252496) (lf 1106053) (lf 1106053)) (node (lf 3288670225) (lf 12818251824) (lf 3288670225) (lf 3288670225)) (node (lf 1843297) (lf 7969939304621831503942) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1206980094371930116) (lf 8043537106642709839900) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1441222253529727008) (lf 1098953083654012936) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1639378441399517284) (lf 123158389325859)) (node (node (lf 14429905047) (lf 1135002771931168814) (lf 14429905047) (lf 14429905047)) (node (lf 1071978770998051014) (lf 9002902902068126203924) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 113643749955258445950943320) (lf 819747502097350696)) (node (node (lf 1368227) (lf 122604673957896) (lf 1368227) (lf 1368227)) (node (lf 6510288981) (lf 97861903990832) (lf 6510288981) (lf 6510288981)) (lf 2105597) (lf 1117005968225271886))) (node (node (node (lf 872488965) (lf 9298140877041540218896) (lf 872488965) (lf 872488965)) (node (lf 16376103060) (lf 945859282216828988) (lf 16376103060) (lf 16376103060)) (node (lf 1990885) (lf 990910671452045392) (lf 1990885) (lf 1990885)) (lf 3539285)) (node (node (lf 11745222791) (lf 1008892084881096732) (lf 11745222791) (lf 11745222791)) (node (lf 1035945575395639430) (lf 972852292208754696) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911055) (lf 107212048072720)) (node (node (lf 85837127537679366701088780) (lf 7896134307331279798330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410953375891) (lf 1098959680724369428) (lf 120410953375891) (lf 120410953375891)) (lf 8255135803) (lf 1135014319756378152)) (node (node (lf 8486285992611741450374) (lf 1098983321835044876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16644833497) (lf 118753162035248) (lf 16644833497) (lf 16644833497)) (lf 3457297) (lf 1135024766928781398))) (node (node (node (lf 11208302727) (lf 927837185984806936) (lf 11208302727) (lf 11208302727)) (node (lf 8120639529) (lf 122610042732624) (lf 8120639529) (lf 8120639529)) (lf 7315693605) (lf 3162467)) (node (node (lf 87970662170764) (lf 819747496795750440) (lf 87970662170764) (lf 87970662170764)) (node (lf 7047159889) (lf 1098953083654373384) (lf 7047159889) (lf 7047159889)) (lf 16577880275) (lf 107214597963800)) (node (node (lf 188431) (lf 9150593980134220103758) (lf 188431) (lf 188431)) (node (lf 64327403610133) (lf 118753161838628) (lf 64327403610133) (lf 64327403610133)) (lf 114852675792889672121417788) (lf 1135002774548742190)) (node (node (lf 31339370061833) (lf 105014500835364) (lf 31339370061833) (lf 31339370061833)) (node (lf 9224371956933029609626) (lf 972886377069330488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490079) (lf 1008885487810838544))) (node (node (node (lf 92368641532038) (lf 1135020364117164056) (lf 92368641532038) (lf 92368641532038)) (node (lf 8389107741) (lf 127550597431391) (lf 8389107741) (lf 8389107741)) (lf 16712016103) (lf 3424633)) (node (node (lf 14161436819) (lf 819750795330633774) (lf 14161436819) (lf 14161436819)) (node (lf 1802442) (lf 9002758786880050085908) (lf 1802442) (lf 1802442)) (lf 2023543) (lf 878301993364799516)) (node (node (lf 270365) (lf 9150593986731289870426) (lf 270365) (lf 270365)) (node (lf 135804116164807) (lf 1098999263142838308) (lf 135804116164807) (lf 135804116164807)) (lf 2105583) (lf 102265520816186)) (node (node (lf 12617859212) (lf 12818677796) (lf 12617859212) (lf 12617859212)) (node (lf 123709890977949) (lf 7969885255928744820796) (lf 123709890977949) (lf 123709890977949)) (lf 3506479) (lf 756683907872915472)))) (node (node (node (node (lf 1597573) (lf 8043708236831480463376) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 120952655151152) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095537184) (lf 972886378411655238) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244363)) (node (node (lf 1187981) (lf 6715398554930970476572) (lf 1187981) (lf 1187981)) (node (lf 1663171) (lf 747672310303211528) (lf 1663171) (lf 1663171)) (lf 1639378441399517284) (lf 878287698908119056)) (node (node (lf 84628054252200188107210760) (lf 9298167915131978907694) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8781650092016033906830) (lf 945837291111841812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955257345633878072) (lf 927848736896958504)) (node (node (lf 1315106069458231330) (lf 990866691188293640) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5973385241) (lf 5369167920) (lf 5973385241) (lf 5973385241)) (lf 2105569) (lf 117660831105108))) (node (node (node (lf 2483134469) (lf 783712100156669976) (lf 2483134469) (lf 2483134469)) (node (lf 11437512781245968695318) (lf 108864469598278) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990887) (lf 1098999263142838352) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 26939175837705) (lf 9150566931048665137180) (lf 26939175837705) (lf 26939175837705)) (node (lf 581641) (lf 7969840191345168711688) (lf 581641) (lf 581641)) (lf 1949928) (lf 1008895936393117712)) (node (node (lf 121506572230805) (lf 963883575726997582) (lf 121506572230805) (lf 121506572230805)) (node (lf 1089988771729391762) (lf 93461709930532) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980598971) (lf 927837191689322542)) (node (node (lf 26940786663461) (lf 860278798225293332) (lf 26940786663461) (lf 26940786663461)) (node (lf 104576584825608357357961290) (lf 972892974139195440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375385) (lf 1135026963804553306))) (node (node (node (lf 13356032135) (lf 1135002771930857496) (lf 13356032135) (lf 13356032135)) (node (lf 11585104750433446215706) (lf 990907373118521426) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16443580645) (lf 3244397)) (node (node (lf 3422724115) (lf 8043618178033072422952) (lf 3422724115) (lf 3422724115)) (node (lf 12101532535098593296392) (lf 9002677717688710758412) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 2007157) (lf 13086916632)) (node (node (lf 1319063) (lf 1008923970718318676) (lf 1319063) (lf 1319063)) (node (lf 7852433429) (lf 1098987168514752548) (lf 7852433429) (lf 7852433429)) (lf 1153060609606779068) (lf 927841589735833654)) (node (node (lf 15570641062) (lf 12818251812) (lf 15570641062) (lf 15570641062)) (node (lf 68725987057755) (lf 111056043720760) (lf 68725987057755) (lf 68725987057755)) (lf 3260709) (lf 6420169578360718196752))) (node (node (node (lf 5033517067) (lf 136347495596056) (lf 5033517067) (lf 5033517067)) (node (lf 12685107357) (lf 666607517010395144) (lf 12685107357) (lf 12685107357)) (lf 136904835899561) (lf 3187075)) (node (node (lf 10537312403) (lf 837765193840148526) (lf 10537312403) (lf 10537312403)) (node (lf 1802380) (lf 972858889278455828) (lf 1802380) (lf 1802380)) (lf 7986798679) (lf 107212853379100)) (node (node (lf 6509830169) (lf 115461539487826) (lf 6509830169) (lf 6509830169)) (node (lf 9076798002144061571222) (lf 945847186716229670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023663) (lf 1008908582051905594)) (node (node (lf 1540236) (lf 105014500917286) (lf 1540236) (lf 1540236)) (node (lf 15101304989) (lf 990895278289190972) (lf 15101304989) (lf 15101304989)) (lf 3359035) (lf 9297915697060171284496)))) (node (node (node (node (lf 1597575) (lf 963849490866536464) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 105015306289202) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890961569) (lf 972888576092667978) (lf 123709890961569) (lf 123709890961569)) (lf 3490127)) (node (node (lf 3154255887) (lf 8264925057125391384604) (lf 3154255887) (lf 3154255887)) (node (lf 5839118407) (lf 74772159791112) (lf 5839118407) (lf 5839118407)) (lf 7449927759) (lf 878297594512916496)) (node (node (lf 6107144219) (lf 8265069186607118663734) (lf 6107144219) (lf 6107144219)) (node (lf 6510223377) (lf 8117513229723985657876) (lf 6510223377) (lf 6510223377)) (lf 141303956283609) (lf 981877088682983464)) (node (node (lf 30239724216359) (lf 1098953083654496264) (lf 30239724216359) (lf 30239724216359)) (node (lf 66526963769369) (lf 134148203675696) (lf 66526963769369) (lf 66526963769369)) (lf 3285391) (lf 123158389325908))) (node (node (node (lf 303109) (lf 819747494782369816) (lf 303109) (lf 303109)) (node (lf 1107989974220161174) (lf 1004421477447696454) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925315) (lf 990907373990936658) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 82208726765350394861289480) (lf 6862972514117985091624) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7047159879) (lf 8560181037701221892104) (lf 7047159879) (lf 7047159879)) (lf 1990771) (lf 1134996725959720976)) (node (node (lf 103914386137229) (lf 1135020364117213262) (lf 103914386137229) (lf 103914386137229)) (node (lf 64327672045651) (lf 108856349163556) (lf 64327672045651) (lf 64327672045651)) (lf 16846250171) (lf 963877534318641198)) (node (node (lf 26940786663433) (lf 891794096455729172) (lf 26940786663433) (lf 26940786663433)) (node (lf 138003542139091) (lf 1044953867785797680) (lf 138003542139091) (lf 138003542139091)) (lf 3375389) (lf 1135043456478969976))) (node (node (node (lf 1677860873) (lf 1008906378532012056) (lf 1677860873) (lf 1677860873)) (node (lf 9224227824150620029098) (lf 1098993765584724050) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638257863) (lf 3285391)) (node (node (lf 10134659219) (lf 1008898681950863400) (lf 10134659219) (lf 10134659219)) (node (lf 1486246156383641610) (lf 972854491232010252) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13724918087124272316500) (lf 123156241842200)) (node (node (lf 1269903) (lf 1135026961187029076) (lf 1269903) (lf 1269903)) (node (lf 103366625961301253300994070) (lf 118753162035236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1056879) (lf 981891933365026870)) (node (node (lf 10994736881380117200906) (lf 111063492804644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725718605853) (lf 972892974139195448) (lf 68725718605853) (lf 68725718605853)) (lf 3211559) (lf 702640712344371216))) (node (node (node (lf 13624254603) (lf 1008926169741606936) (lf 13624254603) (lf 13624254603)) (node (lf 16980091037) (lf 74770012209160) (lf 16980091037) (lf 16980091037)) (lf 8255283307) (lf 3416479)) (node (node (lf 3691192343) (lf 927837186387722286) (lf 3691192343) (lf 3691192343)) (node (lf 61028197556295) (lf 945837291111645204) (lf 61028197556295) (lf 61028197556295)) (lf 16712130743) (lf 1008895937198424092)) (node (node (lf 10805813393) (lf 134153237332063) (lf 10805813393) (lf 10805813393)) (node (lf 53332287348821) (lf 91266713518118) (lf 53332287348821) (lf 53332287348821)) (lf 2105473) (lf 1135014320964337722)) (node (node (lf 11142328842871013425166) (lf 105014501179430) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 794719) (lf 7748542346939895201862) (lf 794719) (lf 794719)) (lf 3440961) (lf 8264925050528321617936))))) (node (node (node (node (node (lf 155653) (lf 9150404794865009737744) (lf 155653) (lf 155653)) (node (lf 3288719401) (lf 1098983323579875366) (lf 3288719401) (lf 3288719401)) (node (lf 1827035) (lf 1044943972181082182) (lf 1827035) (lf 1827035)) (lf 3195205)) (node (node (lf 1155085) (lf 6862945485923151052828) (lf 1155085) (lf 1155085)) (node (lf 3825606689) (lf 972852292208590856) (lf 3825606689) (lf 3825606689)) (lf 16040943787) (lf 3506559)) (node (node (lf 14429642899) (lf 981880382318870574) (lf 14429642899) (lf 14429642899)) (node (lf 131405532717255) (lf 7969885233938512265236) (lf 131405532717255) (lf 131405532717255)) (lf 16577650871) (lf 783718697226534947)) (node (node (lf 319523) (lf 891787499385962504) (lf 319523) (lf 319523)) (node (lf 8120901719) (lf 990885382684540970) (lf 8120901719) (lf 8120901719)) (lf 1056889) (lf 981897981551394894))) (node (node (node (lf 1597587) (lf 8043744265628499492880) (lf 1597587) (lf 1597587)) (node (lf 12617924756) (lf 134153237332024) (lf 12617924756) (lf 12617924756)) (node (lf 13060808272824844976162) (lf 972892974139195472) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3277139)) (node (node (lf 11745239183) (lf 8265069172313467502620) (lf 11745239183) (lf 11745239183)) (node (lf 1035945575865442498) (lf 846751500763332616) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1958095) (lf 927831143100301328)) (node (node (lf 14698373275) (lf 9150566945342316298294) (lf 14698373275) (lf 14698373275)) (node (lf 12470404365078758055954) (lf 990873289130475540) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2056315) (lf 1116985077504344104)) (node (node (lf 127005875314855) (lf 945860934504169484) (lf 127005875314855) (lf 127005875314855)) (node (lf 136354476007638) (lf 111056043720752) (lf 136354476007638) (lf 136354476007638)) (lf 3293453) (lf 1008923977362178134))) (node (node (node (lf 4765048839) (lf 1134999473395925016) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 108858899685446) (lf 8120639543) (lf 8120639543)) (lf 1876069) (lf 3490145)) (node (node (lf 88520417976457) (lf 9150368779262130241576) (lf 88520417976457) (lf 88520417976457)) (node (lf 860249) (lf 990866690986868744) (lf 860249) (lf 860249)) (lf 16846332147) (lf 107213658325016)) (node (node (lf 221207) (lf 8265123242996786741326) (lf 221207) (lf 221207)) (node (lf 64327672078421) (lf 7248150564) (lf 64327672078421) (lf 64327672078421)) (lf 68727329235005) (lf 1116988373152940067)) (node (node (lf 57727649128485) (lf 1044916484390510612) (lf 57727649128485) (lf 57727649128485)) (node (lf 9224371956933029675210) (lf 891816085010481208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408159) (lf 837748699420622864))) (node (node (node (lf 79174032212100) (lf 981897974504865816) (lf 79174032212100) (lf 79174032212100)) (node (lf 4094124061) (lf 1098997064119607384) (lf 4094124061) (lf 4094124061)) (lf 16577781927) (lf 3309941)) (node (node (lf 14161207443) (lf 9150593959243499175976) (lf 14161207443) (lf 14161207443)) (node (lf 15772377291) (lf 990873288056274964) (lf 15772377291) (lf 15772377291)) (lf 16712114405) (lf 756694358065217564)) (node (node (lf 8191210140627507527822) (lf 9298140915524447191126) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119311441748119) (lf 990907372917112868) (lf 119311441748119) (lf 119311441748119)) (lf 14093889000144529899614) (lf 1135014320695902262)) (node (node (lf 15772115115) (lf 118753631862820) (lf 15772115115) (lf 15772115115)) (node (lf 12839492374438441861204) (lf 1098997064119550008) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3359023) (lf 6715371526736136437776)))) (node (node (node (node (lf 1138821) (lf 9297996761853464100880) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 111057050353712) (lf 1466419) (lf 1466419)) (node (lf 53332555800657) (lf 9002956972751445442630) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 1155211) (lf 8264898035527627112476) (lf 1155211) (lf 1155211)) (node (lf 1441222253529661472) (lf 747672308155727880) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 1639378441399517284) (lf 89619861536784)) (node (node (lf 31337759285257) (lf 9150548926545760272430) (lf 31337759285257) (lf 31337759285257)) (node (lf 999912930287337614) (lf 7748542319452104507412) (lf 999912930287337614) (lf 999912930287337614)) (lf 113643749955258445950943288) (lf 878301994170105896)) (node (node (lf 1400995) (lf 945830694914506760) (lf 1400995) (lf 1400995)) (node (lf 66526963769429) (lf 945853783786012720) (lf 66526963769429) (lf 66526963769429)) (lf 17249050849) (lf 1117005970372755534))) (node (node (node (lf 2483101701) (lf 9150593946049359642640) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 990895278490615868) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1044953867785797712) (lf 1876163) (lf 1876163)) (lf 3359063)) (node (node (lf 13892706439) (lf 1134992876326518812) (lf 13892706439) (lf 13892706439)) (node (lf 663623) (lf 74774038904840) (lf 663623) (lf 663623)) (lf 16040714415) (lf 963877532305375248)) (node (node (lf 85837127663781805736280084) (lf 8265069188806141919290) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605092909203) (lf 91262686642212) (lf 133605092909203) (lf 133605092909203)) (lf 16980599027) (lf 819750800632234030)) (node (node (lf 8486322021408760414342) (lf 1098955282677751820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1794139) (lf 127550328799280) (lf 1794139) (lf 1794139)) (lf 3490065) (lf 1008926174237950042))) (node (node (node (lf 13355786375) (lf 95663149137944) (lf 13355786375) (lf 13355786375)) (node (lf 8120639513) (lf 127556167467088) (lf 8120639513) (lf 8120639513)) (lf 958565) (lf 3309923)) (node (node (lf 87970662170760) (lf 8264961092519480180776) (lf 87970662170760) (lf 87970662170760)) (node (lf 5973352457) (lf 8117540244724680163336) (lf 5973352457) (lf 5973352457)) (lf 16846315731) (lf 102265520603160)) (node (node (lf 778263) (lf 9298167932724164952142) (lf 778263) (lf 778263)) (node (lf 7852499029) (lf 103359462211620) (lf 7852499029) (lf 7852499029)) (lf 139104664395965) (lf 1135014320159031342)) (node (node (lf 57728186064937) (lf 105014769303588) (lf 57728186064937) (lf 57728186064937)) (node (lf 9224371956382669815962) (lf 1044943972181000248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847) (lf 1116971880478343184))) (node (node (node (lf 92368641532036) (lf 117653516222488) (lf 92368641532036) (lf 92368641532036)) (node (lf 1548475) (lf 1099005860212703327) (lf 1548475) (lf 1548475)) (lf 15638257833) (lf 3449251)) (node (node (lf 1220629) (lf 8264961095818015064110) (lf 1220629) (lf 1220629)) (node (lf 14765605004) (lf 891794094777827348) (lf 14765605004) (lf 14765605004)) (lf 8121147479) (lf 837759151358033948)) (node (node (lf 6509830173) (lf 9298167939321234718810) (lf 6509830173) (lf 6509830173)) (node (lf 118211661586583) (lf 134148204101668) (lf 118211661586583) (lf 118211661586583)) (lf 2105535) (lf 107214866645050)) (node (node (lf 1540266) (lf 7248535588) (lf 1540266) (lf 1540266)) (node (lf 16980353243) (lf 909830484191166524) (lf 16980353243) (lf 16980353243)) (lf 3162419) (lf 7895963147455695224848)))) (node (node (node (node (lf 1138823) (lf 8265069165716397735952) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 7248535600) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471084095471648) (lf 9002983994349209714758) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359055)) (node (node (lf 1155205) (lf 6862972507520915324956) (lf 1155205) (lf 1155205)) (node (lf 1728707) (lf 765686708812726280) (lf 1728707) (lf 1728707)) (lf 200119438647396) (lf 756694357259911184)) (node (node (lf 84628054252200188107194376) (lf 9298276001523035996206) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6510223439) (lf 972858889278717972) (lf 6510223439) (lf 6510223439)) (lf 136905775554793) (lf 107213658685480)) (node (node (lf 10773348921001831055364) (lf 1044909887320743944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66526426865689) (lf 115454224302128) (lf 66526426865689) (lf 66526426865689)) (lf 3162371) (lf 119857706909780))) (node (node (node (lf 106501) (lf 927827290380009496) (lf 106501) (lf 106501)) (node (lf 11437512781245968597014) (lf 122608834707526) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892547) (lf 134148204101712) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 44531361882121) (lf 9298140883638609985564) (lf 44531361882121) (lf 44531361882121)) (node (lf 5973352519) (lf 891787498379329544) (lf 5973352519) (lf 5973352519)) (lf 2097390) (lf 1008913528579162128)) (node (node (lf 121506840682645) (lf 981897974504915022) (lf 121506840682645) (lf 121506840682645)) (node (lf 1089990970752647314) (lf 93463857414180) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846315739) (lf 927848737299611694)) (node (node (lf 31338833174565) (lf 105013292957716) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357961242) (lf 990907372917112880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408153) (lf 1135026965952036954))) (node (node (node (lf 7305658333200028598407) (lf 927841584031383576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916399648923) (lf 1044950569250971730) (lf 103916399648923) (lf 103916399648923)) (lf 6912794663) (lf 3260781)) (node (node (lf 5570207763) (lf 9150422822457658785832) (lf 5570207763) (lf 5570207763)) (node (lf 1663051) (lf 76971182948364) (lf 1663051) (lf 1663051)) (lf 68727597867123) (lf 117658683621400)) (node (node (lf 1319055) (lf 1117010363385823316) (lf 1319055) (lf 1319055)) (node (lf 102762974726248130400632852) (lf 111056043720740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1139548161054572732) (lf 927848737836482614)) (node (node (lf 15570641032) (lf 105015977410596) (lf 15570641032) (lf 15570641032)) (node (lf 53332555816989) (lf 972888576092618808) (lf 53332555816989) (lf 53332555816989)) (lf 3309861) (lf 6715317483540607893520))) (node (node (node (lf 9597722763) (lf 981902372551442456) (lf 9597722763) (lf 9597722763)) (node (lf 16980091067) (lf 666607518889443336) (lf 16980091067) (lf 16980091067)) (lf 16712016041) (lf 3219847)) (node (node (lf 10537312389) (lf 8264979110216524578862) (lf 10537312389) (lf 10537312389)) (node (lf 1695823) (lf 990873288056373268) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 963877533110681628)) (node (node (lf 270353) (lf 118760074371160) (lf 270353) (lf 270353)) (node (lf 9076798002144061472918) (lf 972868784883105830) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111) (lf 1008913531397734458)) (node (node (lf 1433647) (lf 105014500982822) (lf 1433647) (lf 1433647)) (node (lf 139103322218653) (lf 103361341423676) (lf 139103322218653) (lf 139103322218653)) (lf 3350935) (lf 6862972500923845558288)))) (node (node (node (node (lf 1204363) (lf 981863889644453904) (lf 1204363) (lf 1204363)) (node (lf 12685041813) (lf 1098976173398679602) (lf 12685041813) (lf 12685041813)) (node (lf 1153045214564942040) (lf 111057922818122) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211601)) (node (node (lf 5301739535) (lf 9150368772665060474908) (lf 5301739535) (lf 5301739535)) (node (lf 6912860231) (lf 945830694041813000) (lf 6912860231) (lf 6912860231)) (lf 7449927727) (lf 819744752043212816)) (node (node (lf 6107389979) (lf 981884780365381686) (lf 6107389979) (lf 6107389979)) (node (lf 1513262256791076880) (lf 945837292856688660) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 136905641238745) (lf 981891932425502760)) (node (node (lf 88859811084653856798556166) (lf 666609717040283660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120901657) (lf 108857020432432) (lf 8120901657) (lf 8120901657)) (lf 3293443) (lf 136352529055828))) (node (node (node (lf 9463472261) (lf 927833887449874456) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220062870) (lf 990900776048754758) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925283) (lf 9003002015344788996178) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 82209907356971112272592904) (lf 7600842277067709333544) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 5973270537) (lf 9002902895471056437256) (lf 5973270537) (lf 5973270537)) (lf 7852679251) (lf 1135014318145765392)) (node (node (lf 121506572181645) (lf 8043744299713359953998) (lf 121506572181645) (lf 121506572181645)) (node (lf 7852433491) (lf 111055640854564) (lf 7852433491) (lf 7852433491)) (lf 16846119099) (lf 981880387217866798)) (node (node (lf 31338833174537) (lf 945860935041040404) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439131) (lf 118754504278064) (lf 121510733439131) (lf 121510733439131)) (lf 3391773) (lf 702640708586242064))) (node (node (node (lf 2751602697) (lf 1116992771199516696) (lf 2751602697) (lf 2751602697)) (node (lf 9224227824150620029082) (lf 990910671653404760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638257831) (lf 3482023)) (node (node (lf 10403094675) (lf 1116985074618368040) (lf 10403094675) (lf 10403094675)) (node (lf 1486246157188947978) (lf 7969885229540465754124) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 13724936101522781798484) (lf 123158389325848)) (node (node (lf 1564827) (lf 1117015860944044116) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151126) (lf 120952453726244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056863) (lf 1008906383028650038)) (node (node (lf 12550791339) (lf 111057050353700) (lf 12550791339) (lf 12550791339)) (node (lf 68725987057749) (lf 1098993765584617528) (lf 68725987057749) (lf 68725987057749)) (lf 3309863) (lf 8264843985735028801552))) (node (node (node (lf 13624270987) (lf 1117012562409111576) (lf 13624270987) (lf 13624270987)) (node (lf 1564859) (lf 74770549080072) (lf 1564859) (lf 1564859)) (lf 7315742795) (lf 3441021)) (node (node (lf 5838675991) (lf 8265069182209072152622) (lf 5838675991) (lf 5838675991)) (node (lf 61028197556239) (lf 972858889278521364) (lf 61028197556239) (lf 61028197556239)) (lf 16577880279) (lf 1008913529384468508)) (node (node (lf 15100813469) (lf 105012487553032) (lf 15100813469) (lf 15100813469)) (node (lf 5973401685) (lf 93463857463338) (lf 5973401685) (lf 5973401685)) (lf 8658067577) (lf 113262784577614)) (node (node (lf 11142328842320922066958) (lf 945860936248999974) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778331) (lf 9002920943954426413126) (lf 778331) (lf 778331)) (lf 3506497) (lf 9150368766067990708240))))) (node (node (node (node (node (lf 155659) (lf 9297978747454954586128) (lf 155659) (lf 155659)) (node (lf 26941189333009) (lf 1098969576328912934) (lf 26941189333009) (lf 26941189333009)) (node (lf 1827031) (lf 108858899562566) (lf 1827031) (lf 1827031)) (lf 3227973)) (node (node (lf 1206973497100812292) (lf 7600815248872875294748) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8657510449) (lf 990866690986508296) (lf 8657510449) (lf 8657510449)) (lf 16846250155) (lf 3539327)) (node (node (lf 12282159239) (lf 1008901980485746734) (lf 12282159239) (lf 12282159239)) (node (lf 113813078204559) (lf 8560181044298291658772) (lf 113813078204559) (lf 113813078204559)) (lf 2039929) (lf 783718705078321192)) (node (node (lf 352291) (lf 1004411577682149384) (lf 352291) (lf 352291)) (node (lf 5973401625) (lf 93465736773674) (lf 5973401625) (lf 5973401625)) (lf 1056865) (lf 1008919577168183374))) (node (node (node (lf 7158066364012550996100) (lf 8265123208911926280208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16376103090) (lf 134148203995192) (lf 16376103090) (lf 16376103090)) (node (lf 1892581) (lf 115455969345616) (lf 1892581) (lf 1892581)) (lf 3293523)) (node (node (lf 13892722831) (lf 9150512887853136592924) (lf 13892722831) (lf 13892722831)) (node (lf 963883583311200390) (lf 891787497708126216) (lf 963883583311200390) (lf 963883583311200390)) (lf 1958063) (lf 927848735286345744)) (node (node (lf 8043618171440365453450) (lf 9150593966940080570422) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12470512451469814947858) (lf 9003001981259928535060) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8389615707) (lf 1116999921246863400)) (node (node (lf 100617059360903) (lf 945832893937762316) (lf 100617059360903) (lf 100617059360903)) (node (lf 16644776150) (lf 972888576092618800) (lf 16644776150) (lf 16644776150)) (lf 3326221) (lf 1117010368419266646))) (node (node (node (lf 9597689991) (lf 819750793317302296) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136281) (lf 1098987168514957382) (lf 66524279136281) (lf 66524279136281)) (lf 7852630117) (lf 3514795)) (node (node (lf 720655664502898824) (lf 9297942731852075089960) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 729097) (lf 1044909887320621064) (lf 729097) (lf 729097)) (lf 16443662547) (lf 95660598911000)) (node (node (lf 221199) (lf 9150566958536455831630) (lf 221199) (lf 221199)) (node (lf 7852466261) (lf 134148203610148) (lf 7852466261) (lf 7852466261)) (lf 68726792364093) (lf 1116988376039227438)) (node (node (lf 31338833158153) (lf 1098983322371915796) (lf 31338833158153) (lf 31338833158153)) (node (lf 8191345281055680184474) (lf 972880879511109688) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440927) (lf 927820693310210064))) (node (node (node (lf 756683911430455428) (lf 1008919572671741976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8389107771) (lf 1044956066809110620) (lf 8389107771) (lf 8389107771)) (lf 15503777959) (lf 3252619)) (node (node (lf 12013756563) (lf 9298167911833444024360) (lf 12013756563) (lf 12013756563)) (node (lf 8634058124478159274122) (lf 1098959680723779604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549861) (lf 878294296783290396)) (node (node (lf 2214830105) (lf 9150593984532266614870) (lf 2214830105) (lf 2214830105)) (node (lf 135804250415303) (lf 1098993765584617508) (lf 135804250415303) (lf 135804250415303)) (lf 2105595) (lf 927843788759089210)) (node (node (lf 8633913991695749628042) (lf 120959097602084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101305051) (lf 120953527566392) (lf 15101305051) (lf 15101305051)) (lf 3440943) (lf 6862945479326081286160)))) (node (node (node (node (lf 1204357) (lf 927820693713305616) (lf 1204357) (lf 1204357)) (node (lf 11289920813158002606098) (lf 115461539381296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106390194929471084095537232) (lf 8117540278809540624454) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3457353)) (node (node (lf 10537279629) (lf 9150341751067296202780) (lf 10537279629) (lf 10537279629)) (node (lf 1441222253261226016) (lf 747672308692598792) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 200118431989860) (lf 107212047581200)) (node (node (lf 84628054144109948558278664) (lf 8265123225404600696878) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1071978770998050958) (lf 7969903248337021779988) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 113643749955258445950812216) (lf 837761900606865448)) (node (node (lf 1466531) (lf 972852292678778888) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 972875381952888880) (lf 53332287332377) (lf 53332287332377)) (lf 2105593) (lf 1135020366734786638))) (node (node (node (lf 73733) (lf 9298167898639304491024) (lf 73733) (lf 73733)) (node (lf 31339772796951) (lf 1098983325056270396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876131) (lf 118754504278096) (lf 1876131) (lf 1876131)) (lf 3408215)) (node (node (lf 13892968591) (lf 8043744272225569259548) (lf 13892968591) (lf 13892968591)) (node (lf 729159) (lf 1098953083654176776) (lf 729159) (lf 729159)) (lf 17181819112) (lf 981874338628845584)) (node (node (lf 85837127663781805736280076) (lf 981886979388637242) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1089990970954113218) (lf 91263223513124) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599019) (lf 878301994572759086)) (node (node (lf 8486322024707295297670) (lf 105013292859412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398278219) (lf 7248412720) (lf 51133398278219) (lf 51133398278219)) (lf 3277077) (lf 1008926176385433690))) (node (node (node (lf 13355835527) (lf 1008901980485435416) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 972892974609006674) (lf 1531963) (lf 1531963)) (lf 7852564517) (lf 3342691)) (node (node (lf 87970662154376) (lf 9150404808059149271080) (lf 87970662154376) (lf 87970662154376)) (node (lf 7047094281) (lf 972852293551194120) (lf 7047094281) (lf 7047094281)) (lf 16309182643) (lf 113260637044760)) (node (node (lf 10551960966120767406094) (lf 9298276019115222040654) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 6241820693) (lf 108857020432420) (lf 6241820693) (lf 6241820693)) (lf 1153060609606975708) (lf 837769597188259894)) (node (node (lf 128104447402121) (lf 12818186276) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810525) (lf 108858899480632) (lf 1810525) (lf 1810525)) (lf 3178789) (lf 1134986279256260624))) (node (node (node (lf 2885787659) (lf 119852807913496) (lf 2885787659) (lf 2885787659)) (node (lf 12685107357) (lf 7969624018563054534664) (lf 12685107357) (lf 12685107357)) (lf 16712016101) (lf 3506553)) (node (node (lf 46731190542357) (lf 9150404811357684154414) (lf 46731190542357) (lf 46731190542357)) (node (lf 1654924) (lf 81369229557780) (lf 1654924) (lf 1654924)) (lf 8121147447) (lf 927831143905607708)) (node (node (lf 2214797329) (lf 9298276025712291807322) (lf 2214797329) (lf 2214797329)) (node (lf 9076798002144061571270) (lf 91263223595046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056439) (lf 963872585778118714)) (node (node (lf 1392780) (lf 134153237332004) (lf 1392780) (lf 1392780)) (node (lf 14832853149) (lf 7969903270327254335548) (lf 14832853149) (lf 14832853149)) (lf 3195187) (lf 8264898028930557345808)))) (node (node (node (node (lf 1204359) (lf 9150512881256066826256) (lf 1204359) (lf 1204359)) (node (lf 16308986035) (lf 134153237332016) (lf 16308986035) (lf 16308986035)) (node (lf 106390194929471083827036192) (lf 990900776921169990) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3440975)) (node (node (lf 1286285) (lf 7600842270470639566876) (lf 1286285) (lf 1286285)) (node (lf 178127595274244) (lf 74770549178376) (lf 178127595274244) (lf 178127595274244)) (lf 1957999) (lf 878294295977984016)) (node (node (lf 1269787) (lf 837769591886659638) (lf 1269787) (lf 1269787)) (node (lf 5436465169) (lf 1098959680724140052) (lf 5436465169) (lf 5436465169)) (lf 136905775456473) (lf 963862690173468712)) (node (node (lf 1315106069256880132) (lf 1044957718224109576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8120967257) (lf 118753161838640) (lf 8120967257) (lf 8120967257)) (lf 3187075) (lf 119859854393428))) (node (node (node (lf 2483200005) (lf 1008892084880637976) (lf 2483200005) (lf 2483200005)) (node (lf 855784546461073558) (lf 945864779774967878) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892515) (lf 8117540285406610391122) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 44533509398541) (lf 9298167905236374257692) (lf 44533509398541) (lf 44533509398541)) (node (lf 7047094343) (lf 7748524298456525225992) (lf 7047094343) (lf 7047094343)) (lf 17181819112) (lf 1116982327450206224)) (node (node (lf 103914654638221) (lf 1008919572671791182) (lf 103914654638221) (lf 103914654638221)) (node (lf 5973385299) (lf 97859890708516) (lf 5973385299) (lf 5973385299)) (lf 16846315707) (lf 95663149137955)) (node (node (lf 22542605918217) (lf 105013293023252) (lf 22542605918217) (lf 22542605918217)) (node (lf 104576584825608357357895706) (lf 115455969345584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424537) (lf 1135030262339436640))) (node (node (node (lf 1122313) (lf 100061195714584) (lf 1122313) (lf 1122313)) (node (lf 102816351084699) (lf 115455969452114) (lf 102816351084699) (lf 102816351084699)) (lf 16040927463) (lf 3309933)) (node (node (lf 5570256915) (lf 8265069178910537269288) (lf 5570256915) (lf 5570256915)) (node (lf 58829979639883) (lf 76971183046668) (lf 58829979639883) (lf 58829979639883)) (lf 68727597867109) (lf 117660831105048)) (node (node (lf 1564833) (lf 1008926169741606996) (lf 1564833) (lf 1564833)) (node (lf 1761367) (lf 972888576092618788) (lf 1761367) (lf 1761367)) (lf 1153060609204125884) (lf 107214598209590)) (node (node (lf 1400875) (lf 108864469516324) (lf 1400875) (lf 1400875)) (node (lf 68725718605909) (lf 118753162035256) (lf 68725718605909) (lf 68725718605909)) (lf 3326245) (lf 6862891436130552741904))) (node (node (node (lf 10403029131) (lf 1008923970718318616) (lf 10403029131) (lf 10403029131)) (node (lf 1548445) (lf 9002677715489687502856) (lf 1548445) (lf 1548445)) (lf 1117020816129425576) (lf 3375485)) (node (node (lf 85771907383428) (lf 9150422825756193669166) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535523139655) (lf 81371108605972) (lf 44535523139655) (lf 44535523139655)) (lf 7986667575) (lf 981874339434151964)) (node (node (lf 6509830161) (lf 120959097626716) (lf 6509830161) (lf 6509830161)) (node (lf 9076798001593970114710) (lf 972868784883171366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079) (lf 1116994973108994106)) (node (node (lf 26941189349415) (lf 860290894061338662) (lf 26941189349415) (lf 26941189349415)) (node (lf 1135030266232520860) (lf 1098981670956695612) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375425) (lf 7600842263873569800208)))) (node (node (node (node (lf 1335435) (lf 1008885487811330064) (lf 1335435) (lf 1335435)) (node (lf 16443220147) (lf 115461539381304) (lf 16443220147) (lf 16443220147)) (node (lf 1153045214564941984) (lf 1098989367538090058) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293521)) (node (node (lf 5301985295) (lf 9297942725255005323292) (lf 5301985295) (lf 5301985295)) (node (lf 5302181895) (lf 972852292208689160) (lf 5302181895) (lf 5302181895)) (lf 7449731119) (lf 878301992559493136)) (node (node (lf 12550643867) (lf 1116992771199762486) (lf 12550643867) (lf 12550643867)) (node (lf 1728595) (lf 9002956945263654748180) (lf 1728595) (lf 1728595)) (lf 141303956185305) (lf 1008898686447255592)) (node (node (lf 88859811120682653817520134) (lf 105012755988492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136904298930391) (lf 945864778902454320) (lf 136904298930391) (lf 136904298930391)) (lf 3318163) (lf 138551552344148))) (node (node (node (lf 10000343173) (lf 92364614205464) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 1044943978019749958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 9003002018643323879512) (lf 1990851) (lf 1990851)) (lf 3408225)) (node (node (lf 82209907429036952849072140) (lf 783718699776720936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 729169) (lf 909801896888844296) (lf 729169) (lf 729169)) (lf 7852679219) (lf 89620666875928)) (node (node (lf 6936696433977169445004) (lf 8265105228598277226574) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5704933397) (lf 5369102372) (lf 5704933397) (lf 5704933397)) (lf 2072701) (lf 981891932828155950)) (node (node (lf 57728185999399) (lf 945837291984273428) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139083) (lf 1098997064119550000) (lf 138003542139083) (lf 138003542139083)) (lf 3490077) (lf 756683904919994384))) (node (node (node (lf 92918464454791) (lf 1135007169977434136) (lf 92918464454791) (lf 92918464454791)) (node (lf 9224227824150619963546) (lf 1044953867785855064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040911047) (lf 3178869)) (node (node (lf 12013707411) (lf 1134999473396285480) (lf 12013707411) (lf 12013707411)) (node (lf 14698537163) (lf 972854491232206860) (lf 14698537163) (lf 14698537163)) (lf 16712114419) (lf 136352529055768)) (node (node (lf 1826971) (lf 1135030259721961556) (lf 1826971) (lf 1826971)) (node (lf 103367511432038939215052822) (lf 127550328799268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007711) (lf 1008913531129298998)) (node (node (lf 11745452171) (lf 115461539381284) (lf 11745452171) (lf 11745452171)) (node (lf 53332555767837) (lf 990910671452045368) (lf 53332555767837) (lf 53332555767837)) (lf 3162411) (lf 9150287701274697891856))) (node (node (node (lf 11476885643) (lf 1135026961187029016) (lf 11476885643) (lf 11476885643)) (node (lf 1564855) (lf 891787497707962376) (lf 1564855) (lf 1564855)) (lf 7315742763) (lf 3539325)) (node (node (lf 5838659591) (lf 9150512897748741242926) (lf 5838659591) (lf 5838659591)) (node (lf 100948774286038799349235726) (lf 1098959680723943444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880247) (lf 1116999920441557020)) (node (node (lf 15100813457) (lf 74773166325768) (lf 15100813457) (lf 15100813457)) (node (lf 66526426882133) (lf 972870983906426922) (lf 66526426882133) (lf 66526426882133)) (lf 8658067553) (lf 963883580894396494)) (node (node (lf 1071961176664260774) (lf 972882534013272102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778327) (lf 945864778902536262) (lf 778327) (lf 778327)) (lf 3522881) (lf 9297942718657935556624))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 8264979093723850162192) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 3288719377) (lf 1098971775352168490) (lf 3288719377) (lf 3288719377)) (node (lf 1827023) (lf 1098987168514834502) (lf 1827023) (lf 1827023)) (lf 3260741)) (node (node (lf 1206980094371930122) (lf 756690504942682140) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1441184869865881632) (lf 74774038741000) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 15772246187) (lf 13086916643)) (node (node (lf 14429642887) (lf 1116988373153251374) (lf 14429642887) (lf 14429642887)) (node (lf 131405532717199) (lf 891794097328144404) (lf 131405532717199) (lf 131405532717199)) (lf 66528305946681) (lf 878297596123529256)) (node (node (lf 417827) (lf 105012487913480) (lf 417827) (lf 417827)) (node (lf 66526426882073) (lf 1098971775352045610) (lf 66526426882073) (lf 66526426882073)) (lf 17249050873) (lf 1008919579315667022))) (node (node (node (lf 1089541) (lf 9150566924451595370512) (lf 1089541) (lf 1089541)) (node (lf 16376021140) (lf 945860937725395004) (lf 16376021140) (lf 16376021140)) (node (lf 1925349) (lf 1098993765584617552) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 13892706443) (lf 981870486714220572) (lf 13892706443) (lf 13892706443)) (node (lf 1035941177349128326) (lf 74772159856648) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943823) (lf 89619862028304)) (node (node (lf 1286173) (lf 927843783457488954) (lf 1286173) (lf 1286173)) (node (lf 133605361377491) (lf 9003056024455457079316) (lf 133605361377491) (lf 133605361377491)) (lf 8389615675) (lf 1134999476013858856)) (node (node (lf 8486322024707362447522) (lf 1044912086343999500) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 136354476007638) (lf 115454224498736) (lf 136354476007638) (lf 136354476007638)) (lf 3375377) (lf 1135024764781297750))) (node (node (node (lf 10134560903) (lf 837765192095219736) (lf 10134560903) (lf 10134560903)) (node (lf 3825541145) (lf 972888576562495562) (lf 3825541145) (lf 3825541145)) (lf 893029) (lf 3539297)) (node (node (lf 79724123619464) (lf 7600878305864728363048) (lf 79724123619464) (lf 79724123619464)) (node (lf 860169) (lf 74774039101448) (lf 860169) (lf 860169)) (lf 16443662515) (lf 107214061027352)) (node (node (lf 778267) (lf 9298140911126400680014) (lf 778267) (lf 778267)) (node (lf 5973385237) (lf 5369167908) (lf 5973385237) (lf 5973385237)) (lf 114852675792889672658288700) (lf 1116999921649516590)) (node (node (lf 57728185999397) (lf 1098959680724262932) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029675162) (lf 108857020432440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473695) (lf 79170474541072))) (node (node (node (lf 92368171745412) (lf 1117005965339246616) (lf 92368171745412) (lf 92368171745412)) (node (lf 68723570860061) (lf 1098999268176199772) (lf 68723570860061) (lf 68723570860061)) (lf 1908841) (lf 3375481)) (node (node (lf 14161240211) (lf 9298275998224501112872) (lf 14161240211) (lf 14161240211)) (node (lf 14832722061) (lf 747678905225494548) (lf 14832722061) (lf 14832722061)) (lf 1135043461982863588) (lf 783715955829489692)) (node (node (lf 2214830097) (lf 9298167937122211463254) (lf 2214830097) (lf 2214830097)) (node (lf 119311441649815) (lf 990910671452045348) (lf 119311441649815) (lf 119311441649815)) (lf 2105591) (lf 927848738104918074)) (node (node (lf 12684976269) (lf 127556167467044) (lf 12684976269) (lf 12684976269)) (node (lf 139103322218715) (lf 7748524327043827548220) (lf 139103322218715) (lf 139103322218715)) (lf 3457327) (lf 7600815242275805528080)))) (node (node (node (node (lf 1335429) (lf 7896134284241535614992) (lf 1335429) (lf 1335429)) (node (lf 12550856883) (lf 118753631862832) (lf 12550856883) (lf 12550856883)) (node (lf 106389051217826615441096736) (lf 8560262136579375169606) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162443)) (node (node (lf 10537279629) (lf 9297915703657241051164) (lf 10537279629) (lf 10537279629)) (node (lf 1630403) (lf 7305658325498614562824) (lf 1630403) (lf 1630403)) (lf 200119438647402) (lf 734172510832263184)) (node (node (lf 84628054252200188107210772) (lf 9150593962542034059310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1071978770998018190) (lf 9002920916466635718676) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 113643749955258445145505848) (lf 878304193193394216)) (node (node (lf 1315073083908046852) (lf 1004421473286946824) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8120901717) (lf 108856349229104) (lf 8120901717) (lf 8120901717)) (lf 17249018081) (lf 1135020368882270286))) (node (node (node (lf 1409392645) (lf 9298275985030361579536) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 909835982755938374) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 120953527566416) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 860231) (lf 7305757404690416893960) (lf 860231) (lf 860231)) (lf 17181819112) (lf 981891930814890000)) (node (node (lf 86322065875085) (lf 8265123232001670463546) (lf 86322065875085) (lf 86322065875085)) (node (lf 981902380672499858) (lf 91264834125860) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599003) (lf 837765199141748782)) (node (node (lf 1384489) (lf 81370236092436) (lf 1384489) (lf 1384489)) (node (lf 50033349713947) (lf 134148203872304) (lf 50033349713947) (lf 50033349713947)) (lf 3326229) (lf 1117012565295038554))) (node (node (node (lf 13355901063) (lf 1116988373152940056) (lf 13355901063) (lf 13355901063)) (node (lf 11585104750433446281242) (lf 990907379560972370) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 827429) (lf 3178861)) (node (node (lf 1204243) (lf 9297978760649094119464) (lf 1204243) (lf 1204243)) (node (lf 7047159817) (lf 990866692060708872) (lf 7047159817) (lf 7047159817)) (lf 9224480056519836713138) (lf 113262784528408)) (node (node (lf 1319067) (lf 981902372551442516) (lf 1319067) (lf 1319067)) (node (lf 64327672045589) (lf 972886377069330468) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606975676) (lf 878304194132918326)) (node (node (lf 11342758024) (lf 105015306240036) (lf 11342758024) (lf 11342758024)) (node (lf 53332555817045) (lf 1098987168514752568) (lf 53332555817045) (lf 53332555817045)) (lf 3227941) (lf 6198808649475800924176))) (node (node (node (lf 5033271307) (lf 123151745450008) (lf 5033271307) (lf 5033271307)) (node (lf 16980091067) (lf 666607514057605128) (lf 16980091067) (lf 16980091067)) (lf 15638241449) (lf 3539321)) (node (node (lf 10182981044251920580612) (lf 9297978763947629002798) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14765605004) (lf 945837291111579668) (lf 14765605004) (lf 14765605004)) (lf 7986896983) (lf 927848736091652124)) (node (node (lf 270361) (lf 105013293342740) (lf 270361) (lf 270361)) (node (lf 8191327264458147414166) (lf 91264834207782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056431) (lf 963877535123947578)) (node (node (lf 12617859212) (lf 134148203995172) (lf 12617859212) (lf 12617859212)) (node (lf 16980386013) (lf 972880879511273532) (lf 16980386013) (lf 16980386013)) (lf 3359031) (lf 9150341744470226436112)))) (node (node (node (node (lf 1335431) (lf 9298086833846011674640) (lf 1335431) (lf 1335431)) (node (lf 16308920467) (lf 134148203995184) (lf 16308920467) (lf 16308920467)) (node (lf 141302345474265) (lf 9003002008747719229510) (lf 141302345474265) (lf 141302345474265)) (lf 3457359)) (node (node (lf 1171471) (lf 783712102706954268) (lf 1171471) (lf 1171471)) (node (lf 1630279) (lf 891787497708060680) (lf 1630279) (lf 1630279)) (lf 7449960527) (lf 783715955024183312)) (node (node (lf 3959660571) (lf 7896134305132256542774) (lf 3959660571) (lf 3959660571)) (node (lf 53331750412305) (lf 7969939277134040809492) (lf 53331750412305) (lf 53331750412305)) (lf 141303956283625) (lf 963877533915988008)) (node (node (lf 1368103) (lf 74774039224328) (lf 1368103) (lf 1368103)) (node (lf 6510288921) (lf 120952453529648) (lf 6510288921) (lf 6510288921)) (lf 3252619) (lf 123156241842260))) (node (node (node (lf 172037) (lf 783718697226534936) (lf 172037) (lf 172037)) (node (lf 1107989974220161190) (lf 972886377539240006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990891) (lf 9002984000946279481426) (lf 1990891) (lf 1990891)) (lf 3244381)) (node (node (lf 44533509398537) (lf 6715398561528040243240) (lf 44533509398537) (lf 44533509398537)) (node (lf 5436399625) (lf 7969885227341442498568) (lf 5436399625) (lf 5436399625)) (lf 2097384) (lf 1116999919636250640)) (node (node (lf 121508719763613) (lf 1117005965339295822) (lf 121508719763613) (lf 121508719763613)) (node (lf 6241820755) (lf 3758489636) (lf 6241820755) (lf 6241820755)) (lf 16846250203) (lf 107214061338670)) (node (node (lf 31339370061863) (lf 860290892853379092) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510733439179) (lf 1098993765584617520) (lf 121510733439179) (lf 121510733439179)) (lf 3490073) (lf 1135030264486920288))) (node (node (node (lf 22541666230281) (lf 981884780365135896) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010609527555859234970) (lf 1098993770618060882) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16577798375) (lf 3342701)) (node (node (lf 5570453523) (lf 9150512894450206359592) (lf 5570453523) (lf 5570453523)) (node (lf 1486246157188972619) (lf 972854491231944716) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727597867093) (lf 119857706909720)) (node (node (lf 1269911) (lf 1117012562409111636) (lf 1269911) (lf 1269911)) (node (lf 65426781003799) (lf 115454224498724) (lf 65426781003799) (lf 65426781003799)) (lf 1056887) (lf 963877534855512118)) (node (node (lf 10994736874783047434250) (lf 108858027065380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398294557) (lf 127550328799288) (lf 51133398294557) (lf 51133398294557)) (lf 3162407) (lf 7600761199080276983824))) (node (node (node (lf 11476770955) (lf 1117010363385823256) (lf 11476770955) (lf 11476770955)) (node (lf 2072765) (lf 747672307484622856) (lf 2072765) (lf 2072765)) (lf 1925227) (lf 3391869)) (node (node (lf 1237015) (lf 9297996778346138517550) (lf 1237015) (lf 1237015)) (node (lf 61028331806795) (lf 1098959680723877908) (lf 61028331806795) (lf 61028331806795)) (lf 16712130775) (lf 981891931620196380)) (node (node (lf 794657) (lf 127556167467103) (lf 794657) (lf 794657)) (node (lf 1777753) (lf 972868784883367974) (lf 1777753) (lf 1777753)) (lf 9445859000902036996286) (lf 1135009371618508858)) (node (node (lf 11142049619144025096206) (lf 891817740720455718) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1826911) (lf 909835981749305414) (lf 1826911) (lf 1826911)) (lf 3408193) (lf 783705505637187600)))) (node (node (node (node (lf 1597579) (lf 1116971880478834704) (lf 1597579) (lf 1597579)) (node (lf 16443138197) (lf 120952655151160) (lf 16443138197) (lf 16443138197)) (node (lf 1153045214564909216) (lf 7969939306820854759498) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162451)) (node (node (lf 9731956875) (lf 7896134290838605381660) (lf 9731956875) (lf 9731956875)) (node (lf 127008023109831) (lf 990866690986606600) (lf 127008023109831) (lf 127008023109831)) (lf 1958123) (lf 837759150552727568)) (node (node (lf 14698127515) (lf 1135007169977679926) (lf 14698127515) (lf 14698127515)) (node (lf 50033618231379) (lf 8117540251321749930004) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410315284712) (lf 1008913530189774888)) (node (node (lf 100617059377319) (lf 76972189581324) (lf 100617059377319) (lf 100617059377319)) (node (lf 136354476007638) (lf 972886377069330480) (lf 136354476007638) (lf 136354476007638)) (lf 3178765) (lf 981902379597906006))) (node (node (node (lf 10000375941) (lf 1008898681950502936) (lf 10000375941) (lf 10000375941)) (node (lf 3825655849) (lf 1044943972181205062) (lf 3825655849) (lf 3825655849)) (lf 1990819) (lf 3440993)) (node (node (lf 82209907429036952849072136) (lf 7895990182247599030312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 860241) (lf 945830694042075144) (lf 860241) (lf 860241)) (lf 7718199347) (lf 107212852920344)) (node (node (lf 270359) (lf 9150548944137946316878) (lf 270359) (lf 270359)) (node (lf 64327135158293) (lf 118753161773092) (lf 64327135158293) (lf 64327135158293)) (lf 68727329366109) (lf 1008901984982138926)) (node (node (lf 31339370061861) (lf 972858889748545556) (lf 31339370061861) (lf 31339370061861)) (node (lf 138003407855819) (lf 120953527566384) (lf 138003407855819) (lf 138003407855819)) (lf 3522845) (lf 783705503086870544))) (node (node (node (lf 92918464454789) (lf 113255335444504) (lf 92918464454789) (lf 92918464454789)) (node (lf 9224227823600260169882) (lf 1044957723592818776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911015) (lf 3228021)) (node (node (lf 14161191059) (lf 8265123222106065813544) (lf 14161191059) (lf 14161191059)) (node (lf 15772278987) (lf 81367081975828) (lf 15772278987) (lf 15772278987)) (lf 16980549875) (lf 138549404860440)) (node (node (lf 1237135) (lf 8265123247394833252438) (lf 1237135) (lf 1237135)) (node (lf 119311441748167) (lf 7248412708) (lf 119311441748167) (lf 119311441748167)) (lf 974959) (lf 1116999922186387510)) (node (node (lf 15772016811) (lf 115455096930340) (lf 15772016811) (lf 15772016811)) (node (lf 68725987057693) (lf 1044953867785797688) (lf 68725987057693) (lf 68725987057693)) (lf 3309867) (lf 9297861653864642740240))) (node (node (node (lf 13624369291) (lf 1117015860944044056) (lf 13624369291) (lf 13624369291)) (node (lf 1564847) (lf 74772159692808) (lf 1564847) (lf 1564847)) (lf 7181262891) (lf 3359103)) (node (node (lf 5838921751) (lf 9298086850338686091310) (lf 5838921751) (lf 5838921751)) (node (lf 100949364644900102929465358) (lf 891794095449096212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781975) (lf 1134996726765027356)) (node (node (lf 123156108116112) (lf 860278797419986952) (lf 123156108116112) (lf 123156108116112)) (node (lf 48934106603545) (lf 909820588586516522) (lf 48934106603545) (lf 48934106603545)) (lf 1056893) (lf 963883583041880142)) (node (node (lf 1071961176664260750) (lf 990896932522786854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778319) (lf 972886377069412422) (lf 778319) (lf 778319)) (lf 3547567) (lf 819734302656217104))))))
set_option maxRecDepth 524288 in
private def p17911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19862c08c5e84670914119465b84f6324a296c3fb1919124629684908cb330ec392420d84fe0832322cc8310b517ae23f85ea8c730fec57d4635806a3162226c44d18c1063e0c0818e83af06140eb45ff82e6311a209c3f9082506760c1819c8337060c0cd43b587f60ed217fc3ff05fd0ec61fd83b08b8317fc2e045fd8bfe17f20a6c645029916f632285bc8c33191430c45f38c8a18d22d5c6450b5516de32285b68bab17cc2ea45a58be61692003c639000d187631c861c8b4718e42d146258c72189230bc65b0c2d183632d860c8bcf196c2f346278cd6189a317c66b0c5d193633c86768c6719e431945cb8d02172a2c9c6810b2518c634086308c571a0431546138d02184a2f8c6810be117be34085ee8c97196433046378cca18da308c6650c21168633285a08c3719cc30d44238ce2108a208c6710821187e338861e8ac71a142b146498d06158a2e5c67f0ac5108e32484228b93193421145c78c96108a0a6c5c9029917162e3814c8b83172c0a6459b8b8a05322c9c5c10299001e2cd80068823164c00343b387f60eca1adc3fd06b50d661fe835886bb0ff41ae42fd87fe0bf2180c3ff0601103e1fc8410881b0fe4206440387f2103a0f0c17703c1096613d825880d7100c03541ab831206aa63fc18b18fd2b8e13d8ae288c70a4c231460f8b0a183a0ecc47f03b107f613f81fc8623101c18843c388060f0a172c29105c90c2e203830a8613101c184430f880e0c3a11bc27d046d08ee13e823a847b09f411e432d85260cb212fc27b04bd095e13d8256835b06240d6432f85260cba154c28f05510dd6202837486e710141b94371880a0dc211ac27d046908e613e82388433063410c41e583160792153c28f054d0a8e14782a2854b0a3c152433385260cca1b6c40506d90dbe202836e9933128c02f43cb88060f2a1e3c403078d0f1620183c48793100c1e4441b8802106a20ec4010839318e13e8c62992f18fc2dac66b0b69170e2e1814c992b12942574c9383b6095a648c433003206a20f0c3f90b0a1042090c12103c1323e2c2838d07ba03b46428bdf191d2c5e1a2833b06a22c5a198c2930661124e13f80a30925323e0b482630c5b045c095413f8b020ff4646831f0c6218cc34086790c7618b462f813f06b516fe2ff85be991b046c294831f076509662988258882b0fe420a4c8b88b611d21bec39307160df443a4c898942127c2204c878c7e19a63358668990b0fe40b583dd0821320e124824b048620e261dc24904961b0a466cb25067a30ea198c4cd0661216e466885a990316242a74bb795ee0cf45db433181d20cc2392c725048e1b7263fc291090e110212dc27b04b517862f985e0919b091c12088cc90b7216c11f884088c7037c19940618022006403041ab809206aa22fc46308be15da106c1db04b1061e0c3820c95c714c412d4ae198fe2b8419b8ae298ff0d3419e8b62892316242484c7d85260cc263dc711048e1b3a63cc03d00cd31de1478459054d069e0c4845b034d31d604c81f884bb09ec12e4c7384f614c412e4c6f82f20234064420184fe0802633c03318c907660c2807103b1319622382948c1318e430445af8be616ba5ecc46517b1317e1c58410861b1004052830c98a715fc1444623888a188a622c52b0b0e15da2f5c07103ad033633885ea818f03340a980c697c7111c2258c328bc71a042f14bdf8c7a16ee33c85ba8a5714b4295844096df2cf45b781b5153106a60c481a897b306246224afb82320ed256cc407015a314a328c5fb0c871914321460f82ee0a322cec03f0b2f036401245958a52046c1274491893e15da1d5c4a5096506562218b49030200e40ca8c6717be11445f185d30b3a18242488bc50b9a16543078be118ca2b645a48039088610ac214829518de0cec57d8bd917a60ccc23d83ab05b601c40f38b7c8923174c2ce86090b9e165c3288c6717be2d2401c845117c62f842218541052a124457d847b17a52f7663485ce8b6318ac34085b095f70d441a5833b15f62f745ec80df085610a419d8c5e832306040c84c7188f61232637cc5b052a2bec19d80df17b131b623e848c98d71814634c6650ca1319e15f8bd498cb2d240188be30302110c0ca8443085610a42e685d30b2a16743078609052a316c1a5833b15f62f745ec80df06660eac1db8bd300de11ec16d4c638a06042411c4c618302065262fcbd9076e0cca62ec0130016018a62dc44b006e0d4414a4c59889a06522e8c16b029a10442e086810c7516b62e886590b59167e0a686330cf2170a28bc60f0ce2167a289c5130a2e15da62bc1110a1e31562db86450cd912de25184b289271294100423381f213b4119850f0bde1a04333406b8a5e0f1a034c06b001201a220fc401083d123e28a851d0aed10862498421091d12c62588569096d036606d80d902c5314e255830c8aab09fc255820083ff09fc0ff45538aa615942aa4c4b880e0c322eecc4b0bb93146338860e989f19c42ee46238a8212422ccc5990c4531363078c4b8ce2193a2ecc6730bb1175e33885d68b53190432d85a89893040c0838024820304140808024988f026410380be988b01440d5405f88060b74186405d80ba017c0124379871a0e2c1bc88769887062400c84330359064e0c0819283c315ac2b281e104b931062b58565023a096a61fc1770511) (ReplayFast.packedGroup 6 0x1610f89a9133a001469a89ad006e09ec13e8219019e349c4ee833b097626c426c8c5b0c1616bc077824b13a1001600289e880e32744003c9d305022732002c437147a272c69389dd067612ec2e4847d000e001423f89ad0436274c2a084db0cba313c4d981d6800f10dc51e89cb08fa349c4ee833b0976001c4d6821b13a6150426d865f18d2188a003cd2713ba0cec25d89870cc6136c21b8a3d1396085c21e818d0b92065c13f853f13ca27444e681b703ea022c003803b12f6073c0858836800f172451e89cb03ea00dc0c180250082276403880070bd526ce0fa89cc9363261c331419b8bae066a4d4c21f1347111c4f4421f889e087a4d0c0391431260614a8c6b0919113603181ce843f00e410f8d270b9211340d98981137626844e2833b1431268610e89b7050226ca4c0c5c9089a06cc01c8d270326174c3048c5b13020cf452b8a0d043a0a0451349818b9200e4518444d843e11344da80391a4e287419e8a18889b17240d88a08843f00e410f8d270b9211344d189a913420cec518444d8436037410f8d270416288c4c08039136211324c0c981145a0a0450a4a3d84f609fc5004a3183662862511c03f144600fc19d834b1a62293a511ca57066e34c45334a19832626c669785d292ff27cc0c845c98b9225fc4d882bf055e28c22e4c97f0b9226c451e82ab1495276617389d8930f182462d49819446087c50c45c9930217244bf498192fe26c415882c11461172613e827f034e07344d889810556261a2a5c223044e11442a58d2a88ff034406989cf1a4e27720ecc47f0b92076269ac27b04fa037410c4d3398aa043a698c13b01e9280e0f281ea940301dc0f2406d80da02124ffc487010207924fdc4bb064927c61ff809d0299272612187c0936309f413f846500a206b24bfc97f13fe27ec4d889c9069627c24e4c9c913f300e422789f7852a182c2ea8c6093e7173c634848c92ff27e44fd89b10aea05840aa82bf05560b0450089f712fe116401e804b054e018c62582e7019127c6501822113e227ca4fdcd3113f60d445014d2d86be27f602582a893f734c4075834d067a27fc4fd89fd1a4e088a4fecd310a9627f46968a009a63272401a844f1a62174c6304d319392113c01a8d2f8c120a52696c2bf13f134ae28d8d29898a139a4fec451068e27f428d84e7098a0cf44fd4d2784f609f44fac0e9099a08624f8c9f5050227c22d0c5a10b9d16b601a80ef0b5a064a692c35f08b20aa2691c5270b95348621882a706560dd268fc58d08e612ba68ec59118bd346e0be8d198b22107a68bc40f190e144268ac1570795336604e8cd89a27159c2b884ae8cff15f433f40a1813e02840124cad8b1632b264ecc9d0519344608b8527049d343e1f7858b04e61542686c5851a1705d418c84149a130f7c0964d0787be2372108c101004a084411c459d80ee062c2ce495d87b20f5c4ae40e7848a039a43ac38310e934161c2839b12c90e261cb8395071221c2681c10906e933160b88cc49a0313ac28640e781f23402071c0e701c6058a680c58102e20e6466243e987d2107264bc059192d0ed629483b4834b0c641898814815302a40d2820099eb12ac67a4cff80b20442320c03d00c5185e30b864099fb03ec0a6438d87b605c41c64cfb82120dca1c6c38d0cff103c33f854699f3026c04c88fc99ef0a4c14883c499eb02b41004cc785ba33d230accc70c2933d62b28569079233ce0ac8c4a996f32dc2a34cf18be2164c12780f7041608e2677c15907911c9623280510551177e0568724800f001c2ef4ced82f6332a33cc03d0cf20092675c159019533a62da85f9051932962978ca4822705ac1c680ed0226321264dc1771935339e091825a99cb03b40944ce3851604b4670c5bd0bf50fce2c583f299bf16441d54cbb8ade32ea64bc0f90221044e64b81128b4b169432b4cdd8afe099465e4cdb8c260bfa66cc49d05fd335e2fd86430829335629783e70aa131ce0ed8cbb02b231ca669c2690afe0a2a668c167199e09461338250999f0f7c2be8412999b0fbc2a84ccb8b221072664c5910bc1152614585490c9a17da306c60d0c81331e317835c998b105464b81109987162c1f78c5e988f0a2462381109983040411d44f3813a0c0224dc53b07950946293811707be15f40b583f90c7618f42f885bb0c9a0944127812b025a15242a3866500da11f425e80d1091a193c62780cd0846075c0c384f30936172a65cc59102fa317c1f28cb8997f081c04c8cbd8516327405e4cbb83b607fa65cc4b7012212cc064849f013e0b941764cb78b7e19f265ac17d014a032a1dac11b076932ce0f281ec9963028c6374caf88b606a21f9c17b07e61072656c3ef083917860bd85e098b331640864cab823e0f22654c11907b2329e29283b4994b0b741e44ca3824614ec1e44ca181da04aa64fc0a5019132762d585fa90b7028c42d4c9b8b0a0a2c649c651082532362288474990702441784c5f82fa107262cc5bb0b65311e2db85fa98770464292831f07652bee05181db10b712940ff4725895607fa342c49d03f11a0e2cc86068d0314941d9467f8c9a18f22f0c3f1083917262f085c88cf3011402381628cef0534324467389460c3a31cc5250c7119c604d80be8cd715f41ef840e83fb12940fe46658a8e11142a445d187f2174209fc4eb027d)) (q (ReplayFast.packedGroup 6 0x2f7e1e981190ba1044602a811094970f7c5ef8a4a9a6734cc2874d698af605941c980ed09ae358a6b3c26d14cf08545334d4f8ae20684631810913ce353c1ba4d6580aa043230bc3130532105430b84f2800f05a41348c53000e355a6a2c5831a89334e076816f04d20f8462985f90bf616d42de8cd29ac703e42768d3a86b30a641ac4ce782a20dc20d4c21519cd041611c8237020a06a26b0c15f019503260af80c89abf0ea41b94d5d894211d24bdc17112f50e36293838c9ab70474136820f04b535660c4818d046d334e669810e895313441a944a78952129a2d8c38702da16c26abc57b09ae143207fc31501fd317e1f88c5e9a8b35141ae4d55807e03d26a9c213046d041e1b8836d020e0a9a6a8c293051e0db26a7c18d052613342204d4d842608e2043c243010d352e1f2841c9a930f941e14d478076019a6a2c4eb0c56199c2874d438892064a6a0cc4906e534fe13285271a63135c2a34c9387d60f220ecc1d903f5100e698840298570dcc649836c958b30ac1578bfe89eb0f2c0ab837481ff03fc27a461584962b1227ac29909ea1852662c0f9072e15f46624d3d97ae0abc5e345b180b216c269dcd330a1934e61078c629a6f042411e4d3582e205b43f64bdf97be103a698cbdf1395086610c82269a5f0f9420d46158c2a0c02695c5710ad2147a2d8c0fb06ba16c40884d2787be09a43284c9382060cca1aec39b01f60d7250ec585192628721aec29909d60d72690c3e70791344627682450a1d343e07281629a13029403a80790daa30fc1854d0587520ccc1b84c55822231542864d03821208ea0cdc19b0b99340600a80628a230e3c26b851099f70e5c6854ce3958e0ac4602417582ea0e5420a85a90175337655382b1178d08ce1cd823299af05a41348c5280db00c466b806c800300c40008cd78b42064a669c1430255333e1a889f8998f03d41134a77839206dc53b486b87060e3c4354c4782de311a65fc3eb0a9932f665e82bd058a29fa65eca8305822d62652c0510351325e0b78c87990e0a22601cc0314fd321e003850e987f013c1b382a890eb21d44ad4ad78ade15a456b4ab982de0e5c1898ab8969b0ab45a64c3b82ee2ae2601c2b11699297e52f8a868c1b183420a4ac582de2b12571c29906b92b5e1f7854c958b0e6455c40c582be0312328c1e10ca2287255cc58519ae2872044c2c116c1021e276850e800302240008086956f012c63b4a67823a096a52fc2c116bd05e60bc813c94af012c153454b8ade15a42a5497f889225fa527c173197925ee2bd897a949705ac684438d8afa0e321c0c16d192d0df60b98cbe827f0e0409f437986fa0de2520c035032528f6019829492bb0f4c4ae4a3187ae30ea330c3f90cc1068608281a0945b099c6884a278a62343a1f4c17b07d1288e0b48cd28c6b05ac66745eb87d632920c2c1850bd506060c08634943b161461f4a19814a19ca067c44f069a033a50ac50319f5283622a84570aed25ee1c5897a846313b411841ff80ee01cc0ff4a09823e0f1a4fbc5710ade133c64442a5809e0a924f6c2c105562ada4f4c01502063482240c48105c9279e22e82a693cb01340b141a1834208ea4eec9dd13c3278405980b715ad278653680b5153927765d489d9958202c456e49bb93760b0416382b1180526ee4dd8ac5055e2aca4ddc2bf05562ae236ac407014a058a369c6d30daa11024b2c16902e605bc3dd48758a0a341443a4637870226ea310c6370c410dfe1fc83fd12c90de61bc887f06f20dfc4b244a7894e11024eac3e505ba274e663841d029e054c1e4856f1895274626384e6939f05f406449cd82d604aa4e5c16b02592716121824110fd26ee2c08d009157191c2fe860e915322ac45449b7830a07d42f549b58c220b1c15782bf135b28cc4d98988932b012c63c4611880210144ca89ac85b711ec31085990c22181c16d800118c926ce2028407134526564ca82ad14810206040848705c926c62008405074126562028407058a0a9402589948347068c22049ad8742297a4d4c04900cd268e02582a4915722ac1e888a68a9315fc2928548933b11ec4c0c4471301261e0c481d092f70fe41ed84d70cc2321c286491f84de2b8a48ac58f18bd20e623d89f28cc714f4210465f83da07c413581e48cbb01bc04245db8752176c2c685768c47047c1e545db875213dc1d042d980de11ec16c454b89ca153a26cc5031a0512f60d8819288ff0edc231421f99a6164c2fa421782d2338a09cc44f00723182067c03913ed01064f88648800f17f43374005800a27444ce8041000e033c4ee833d067626b411089ec819f001c4e785c90456065c13e827f027226b41a6834713ca27842a589e703ce033a09cc03f027206f606f80f48307109c21b84e6819f06f44e589cd03a207d445b40419346273c2e4822b133a09ec13e8041135a060c48a824b123a033c11084e113a6099448f40cf939e1724115803f13da089425e84d90272197407a80cd019e061a0c1c5c90456060a0ebc17319b9060e13e88548083273c4ce8091008101c622c8d2c808326742e4822b00e200ec4e680410306075a020c0710b9227340db80370082012c4ea8453033a34bc2ed41d784fa09fc42282070f8101c62e489cd036e065c13e897b039e042c41c4005843e00144f6821d00e1060e085806312f5) (ReplayFast.packedGroup 6 0xafc69e47c182de092c2758c8688bb15c422e81071aed0e2e4e2838b04962162177c74705dd1eee19d8b188ebf04641e989cc87130e244ad886f071e21fa3a3c24b1b0d1b1619d8aee8d6f037407a46b5837a133a0d1cd590212340c6a681a28b6305dc0b781691069117e04882ec8827149408c83d907650e6604889ce8717271449242ef8ebe1b720d2c1a50451079600a812481ff135c1c583db0cfd007e00f80ff1b09007e07f81e5003d0a261f782f083cb09dc0f8401f81fe35d400f80ff05123624250849f088207c41778d81093e09ac07f81ed03ca3174009845f039d0bbe1098c630d69007e00f81f103da09ac5ff41e9831607a20cec04303390a2617783991b260bbc1cc85b109460a2407f88050ae205b43e0824b040e226447988fb04d2045c29383ff18a617ec2fa814d01f233c4475439981fe0a241778805094616040bb83990ffe081c41886c5108e21241ef8251062e104a1ccc28901fe0bbc40284a30732092c10387471a4e224c44a82650d6d1d1e44e88f711fe098c35bc3170c2916c6103891085df0a242518d81092a15c440482ef0f921fe441687db100e204c4b2824b0d6e1f4c08b852707fe02746c18c5285df202414484a301fe36042b8858102ee0bbc3dd87bf0f861f343e286b7013a3644293811707be0fe44158d2685df16c435b8399049619441e682ef0e8727fc0f645b190161f7c40b824b04c62ae2144cd810e8e05dc3ee884f0b620a242be83df10121d0c1cb840e8e87081c3a1825111e9202607f88048fbb36043a384a301fe15c43e587fb102a02744028809072e20bc29387dd022e16141348d8b02ee0fe46cf882b881e23f4678863a900b09ac0f8480387c23282400c03d01b603d23ffc20710a11f5635882070e7d1f4e2c18813105a2004403816f07fe13b41328d230bea35f23e0c09b013223ea3a3c90f10551ade13282690fa90976135825c8d1705dc20a41fb83aa07ea07fc0ff0961038607080248b63081c44d4289840e244a0d0c56f1ac206846444135826a05fa119c2b11559086660382b1159106a66b78374834b09ac10c41118ade15c4135820f1ada096a07fc0ff0ae211bc25181a5022235640d486b519121d1c10386c70e661ce412585b08223069424f846f01fe11542338d810ade0a24533837904660444233820702e6366c418884510a209a4288c4ed0486321a088c2330736081c345824b0222224413485108d17092c08888ee8467213c103889b11da244c12080f900b215fc1348d99188d069624f846f01fe11542338d810ade0694119868d0d16299c64487bb12ca36546b087cd04d21adc0d486b48d6f23f44f087c084670694251846f01fe11542338d810ae20e6c1198d5903521ad4644824b1a891ad62b485711a9a05441d2841e8467127c2b7828914ce08cc1bcc56f0ad209dc666423384960e6c08888050fa609a43ff411182de160c07c8233010e065c33681cf0b6e0442144c019188621d40e741a58946127c23784551b0215bc2b887cb0d6e1fec40a86b502de322453383ff013a35843ee882f04d215fc1bc88030b2617d414481a511f9200e07b80f91a9a200a1bcc119022e343a0d0c2770a9503fe22a8d810ae203fc0d08875094606a4153837890eb00ec03141a59ab2022c0d241a988aa11bc24f84a31a9d0696049887681ff0ea422a8d81035e11bc25181a5121606a407f824b0486081c42240ff894612544278da101fe365c3af8c5d0076295c43a490b92b6363a0d2cd81034a23f647e824b139123f63e5824110050696251846f08aa36040d781a503520e6c6c741a98ade2f845a4897f08f611f45e98b7d00f212044ff81e7035106963e5882b072e06945ea451182e6160c1038d7d190e17e4276866911de144447447ff8b0605bc6be8c870bf213b433487ff0a2220123a3c2070e8d03fe1038cf911da23f407f890a9a8b1aac35286b71a8a1a326d1c14f0839368610387449b3f362c328882a94cf09d40f5818b1402299c2204d9d82f6107a6cdc38f109536661c889069b2f081c47e8059062a2b026cac38f0f8d343e4048d0f104d36466c887ca9b1f36046c78d91072a364e103884c9b230e543e44d8f909e1f2a487c207121d213e103884e92b70e6c4ad49e189da321a4ecc9e113b1363623e897e835306a463f437986f20e9c4f64d8b905620bc1ef87dc827b09d4078813c89eb15bc2b884f49b1311bc2584d8784861b22687c26b035100c60188d428ebf09043af4875989221d25e4cbd50ae70aac5e440e18aea15cc0708d0e9b0b09d40f84c9f82fa327a6c1ccf10be9360604881ed03e2183613589ff05d90b4630682d09aff0634072805c9afb160c1444d7b814a0c2a643c583190d325e2b781e704b62ffa4a9c583192d21de0d0821090d721ac1c2839b0722254a435c86b10e20dec43b4bff890607924f6c9ed15820ac45ff4d79942a0de26bbc45d054503160a880c49ac309dc26f8c809a8335446a04d5f82a2358243ac5711abd09c60f681f104e207921bcc379071221d26bac18b03d935ce04880c688bf15d42b785730ad2117a6b8c5750ae601d603a807302c51f9e3f683130fcd35be02682a688bf117c0d64ceb829e33aa48fc20f123e35b60ab823892b70e5c1c8895a8037006c07a4d69848a35a2064c151019135ae125839319a5))) (q (q (ReplayFast.packedGroup 6 0x6062b081410296156c62b40c587ea31141d440b38ae20c0c1ba407b877a0ffc1fd83f90832250c0a9802786be19ca00dc3bd06d60c8c1ff83fb07ee0fe400d8363004e0b944a18933001601ec1f88351037a25bc0b1402780360d7c01381610aea0c3a013c3bd00360d8c1af829106460fec1fb83f902c61b5403d83070156009c3d5895506a20fdc15582c11372260c06f8678804f0d7c1fb841709920ccc006806305560b044c1401b804e0ef41b58291057e001419183ff07f60fdc1fc82e703020cec5298971134a006c3d5894307c60b841b38375189200f4062898b0166209200dc29107e2006c21682e507c60d9c1ba815f0ce50d9e1b3830502c5060607583cd06ee0fec0a381410296156c1fc8955073a0fc41f7886d12ae229c4ac82c1021a16cc2db85bb0cda04ac4b28267123634e449640278646112c17381810676009c2cc860718b60a54019899a83030c8c4de8c5b0c1617540c089de88af0ffc1fd8932877b0dac15f8005077a0c8a06ec42d07c6312407a837501ba116422b43bd877a0edc14883ff07ee0fe41f283eb05ba1e1449a894b06a20cec26b8a5314aa25c44de894907c6150428e8a29141a086c22bc4cf0881110e5068440885b003c01080f48037002c00d43e388ae13ec220436b85c60c8c1ff83fb07f20b7c4a1839d07de24cc1a4c94509ae251a1a1c9c10692296a19cc343069e26fa190c12700010b5e23d82d7189a122216dc2a314ae26341af898a855329441af8a5a8273005407a4005800a0c8a013c3fb07fa12ec1904005885a10ac221842507f60fdc1fe800505820afc15e82ab132625dc52e8a3f14ae30fc02589fd06be294c19d84bb064216643038139014a0a5462d80270066270c4d3807512f104e60318027052901e61fd83fd09760ce403c8621064101e61fd83f90a7e0ce41f1407580ea030c43a4005885a10ac2148443084a0fdc16082bd05561a0c002898d146e25cc4f18ab7009600e403c8a4d06d604e414a8c5b069626fc2318a5b007a037c1dd8025014e058c09981bc8273012c216842b0c02182c62885d505ae291c0c089bf007a037c1708024800b10a4212800512fa260c01c807913160d7c154801518f901e61fd83fd027100161fd83fd000a275c01c8079146a04e619d84bb0aaa319203cc429088604e44fc883906960d445178a3b08fe26e2002c42d085610941fb8ab713fa30fc025835f000a25c44ef807906960d4452889bd132a00f423880630752029420c8c9f00ea165a03cc039084a27f41af804b18ca182c30185d50c3601e44d28031030206bc63c89bc80f300ec03183ff07f202bc18d4005809610b4215844307f60fdc1fe833b09760c842cc82db0c0e0a5462d8c67004e00e44d7899f000a276c03c830500c625e601280c301b11a0e221842507f60ff452189eb132e29844fe803906be295419d84bb052a1556341832080e701cc03c8c4a85af0ffc1fd847b05ad0c8e2aa89c7006e0b0415f82bd055626645358a63148a11644fe835f14b20cf419185990c0e0a5422789ee86470fec1fe80d3064516762c8841a8aab155416089988aab285c2aa89ab016a27bc01c844f07fe0fe41558a45132a06bc0c985d30c3a0c6a2aaca17007a25e41fb82bf14d60af41558a63148a2654147804b156e116461f89fd039a018c0528877140a155451280c31a12167406c8163140e01746bf81f50e5608ac50d44bf897e061a4f0c33713f112f622784bc870702741c149c982ee28724e2c27d09f215da4bfc4a51a3d25961cd8d1092230144488492588da11a422049138b22128c20e8153061d244623282a6921f13fc1b9490b885e109c23a44c9899613242bb48ff86762d8a47dc4c3098215da47bc58d07551a1604e86848ebf09a43af48f5851a05242fc85b511dd0e060b9824119d20e0205fc173017d23ce0af830e8a2f197428b82d8817f327405f48ef82da33fa1b5c36b11db013c15448eb89ee0dca437c42f086e21ba44cc4250852041c615886f86660054153423384662f3a032c00f002e0192415c17305150e0e24e8cd9113207e2072c0e5105505e6275838315c504f64378bc106a22bca026c2a9009a312a050c04b00c902360a98159011a05e409e80f3014123462b78565095d22760098a02913715bc2b284b28a5711b4234852a913318642f4489588d611bc29548938b1e107a2d6c44f067a034c2d647c39a7a1f0c1558bca827f0f3c09f48918a5e3482279c49d09e521fe27d89e88a6b14d46b348778a06340a12ac465194903961a2834715ed01f603e825501ca049240bc04b13cd0cd658b8347066a2c72131c8f104c6225a362c8170d8a2eda437c34d06962bda428c119022e2342427c20f04b121261a58294908f13841d4484595fa0cec57c4835838a2a2a418c2290d6e0892417c351067a2f6a415cbbd06a22bc240bc351176d136e25d84da902b0c7c0768b108fa71f4c16082ab152d1f4e3e98a989027202c1d487da90170af41628a98880705ac201480990120b1e54c82c71755202615f82c11541201e6af8ceb01961b546b747ff89ca1ffa2a5c56f0ad2153c2a587ff89be32223efc7df072a0e5c42047df907e0e6c47147dd857e2ee23edcba905822a72070c18d01c11f4e1588b9a8f9b1f3415f82ab17411f365cd82af17551f161af83a08f87) (ReplayFast.packedGroup 6 0x141fc81a306c60a3c1b38c4b06ca05643da852f0795068e0d183fd07f20fac4b340c5804e0e8400d834903020014013807b01660b5c1bb83f906c60a3c1b383650ee21b6406283ed0df10d9e25180b28693006c01380b307420cfe1af830d89460c2216bc1a30f8a09ee184830b0ade33ba0d1c3c3078a15bc67940b380f6009c00d82bf000a0c8c1ff83fd07f224f43c287870166252c26b894909ee068c19f827b07860f14154815708b20dd213dc323057e0ff41fc83ff004e24f403d80b31296135c4a481a3067e219400d8377064e0ffc1fc8ca312561e1c3c280c5114632ac29b8924818b0f8406241a387fe0fe401383fd127a01ec059894b10ca1e1c3c28377000a0fdc1e681a3064e0ee41f688a3018a24ac13d8c890bb5031607680c483470f341ff83f9004e01ec059894b10ca006c1bb83ed114603b40c080c512550606091849a818b051c0a0814b04ce04ac1608c588167009c15f832307d614bc19f83a90a3a153203dc02707f60fe44aa802707fe0fe449a80050036009c03d83f909460c24147879706c901fe19384a680f7009c1fe83f912a1009e00d83ff07fa009c03f80b300f6275449840b381660ffc1fe89d5128101ee03d858f00fe0fa4013801b06ee0ffc1fe80c5029e05440a9841907920f142b6856f0662312c11c8861113e245c1208cd2818b01fc03d858f1a9501fe03d858f004e01fa059c58b06d501ee013832300f60f941fd83fd12c20fbc4a784d712c501ee01380b30036274c00d8ca3004e0ddc15f856107fe05041fe893f125221841258c870302099402c89411986203a013c323073a031415f8377003601ec16b802706ce0c3418383ff19da164420e814f19ee0f241e2853706be068c452894d07c20aac51d430d9896054c665402785ae0c8c15f837700360e74062807b07f60f941f88307061a0c241af802709ae21f445980ed069d009e19183fb028e05040a5896d10f622c441380ed00b204342d985bb1006150401342d78646001415f837700360e74062807b05ae0d9c1f284a3060f0ffc1fd834885af0ffc1fd84550946129423a801f1416284c22282d709ae14fc4a283e5142101ee1f78cc3195a054c183807907fe0fec408894500f6218a1b5c3e71b4622421b2c30918960d7c14f815905520f2a1b1c4f506110aa6299853708810316062839d057e0f9423840c5873a0afc1ff8471018a275449b40c5857e0ddc1ce801b08e2328c2b083ff0282275442f892704960604643805904ca2034661893880f3128c625401b87fe0ff403c80c505ba0afc00d82a906c624fc1bb886104960b040c0436387fa0fe41ff893d122a2184407805906c50aa61fe83f907fe031416e8079127a1df400d8291057e0c8c154858f12620fa444f83e112822b5c1b242a987fa0ffc1fc893d06ee15840a0893f060e21844a0824b0a86321a03cc0c505ba0c8c1ff807906d60e7449b834b00f20ffc06282dd06d60e743c4893705520b8c00d800506460fdc4ba833b14a216441c0436b855201e406282dd05c6006c002832307fe0fdc1fc87851292147449a836b12ea0e0419d8a5087030a441c0436b87fe0fe406282dd06d624d21c0c3bf064e110a154c079018a0b7400d82bf06460cfc1ff839d06ce24da03cc0c505ba006c1bb82bf06460ffc1548a6506ce217c03c842c867f0ffc1fc836712690aa6154850507510aa606282dd05c6006c1488377057e0c8c2b083ff02820c1c0d1893910be092c0c08c8700aa0adc02c8543101a25d451d817d08b2201a0d1c005057e0c8c26b81a30496060419f82b705510c1e2c5852f0a99068e1ff83f710d21b34656858b0a5e0f8c0aa8ad70aed031600d829106ee0afc002832307fe0fec0a080b3060e105c2318471018a1b5c431887b05be155426b83e310fa068c42b851104c2154a062c291000a0ffc1fd80c50f5e251416f83e30a56155448984ad07f60c8c0a381410296156c14b82a9021e347467685b3104e22c42dd8381016a0d2c672455588ea1164489452b848e090447084ad8346248a062c2bf018a0afc19182b705520d3e125833f8ac205040a5855b1a650aa61a7833f055228ea238c37707f6115c4ab886d0496060402a8059196a206a231c01b01660c1c1bb82bf06460fec532836712ae01e4436842d94a6092c1af8181056e28fa20bc30707510ef61558a3e80f30afc191807914d10c1e002801b01660fec1fc839d12aa0ffc4a182df10f213dc148836b143e091c120830711bd0dae1a5832286cf0d2c53243658b1a153429584ac86c729944c8847300d102ce19183ff07f60fdc1fe83f91276257c2518591083a05544a7833b06962944264832c80f7092c02c818080370fec1fe83f9003601ec4af841700ff0fec1fe83ff096e24ea03dc3ff07fa0fe41f282dd1279009e19d8a5480370ef41b5807b0036056403f82e50ce60fec19183bd004e0e7403d801b05820fc41bb82bf06be02cc4368957018b092c0c040b386a20cec4de88011315009e1de836b00f6006c03f82e502b2009c1de836b00f6006c03f82e502b2055c1488005064602cc1878365053e0fe41fd87ab02b60fdc4aa80c506a20cec09889bc80f70ef4148800506460ffc1fd83f707f205440a9815508321eac4a1807b01660c3c1b2829f12aa0d4419d89bd02660312183c1a31241)) (q (ReplayFast.packedGroup 6 0x9540568910804f0f7c0b5867e804301640864007991212d2002c3fd0ab6052c0a083fb07fe158400284d10042017c01380071276115c1ce8863128a015403d88a080ab017c01383fd07f600841ff800712760e74002894510c61e043c1837709a215840a0814b0ab6092c62a8059059a20446438261011a31ba003c05f004e08c41ce83e5000a001c1f983e9023e0b6c2b283c709ce0d7c14f400780be009c118839d0042001426885610aba0ffc0a381410296156c0aa8007126e22940b08866800f017c01383e506ee008400284d10ac20ffc0a0814b0ab6001c419824b18aa015402c8d730fad001e02f8027073a0ddc010800509a215841ff81410296156c003885f1272092c13482d6800f13442b0855d07fe051c0a0814b0ab605844348269000e0f844298a2b043a318a0b0c2a102c1055602f802704620fdc2c58cad029e01ac1b0837902a908c602f802700420014268855d07fe051c0a0855b07fa1dfc3be8931074a163c28d85e110c2227c15089410ffe12ba0bec4590545058649c894d00f7092c03d406b87ce01aa02fc027000a017c06ec51b0751017e02f802107f20ffc48883fd127a21dc0b088650482246202fc05f075205f4002407b81da0e4c69d40278042009c03d8ab700bd00861188021096e0374002858d0b12139a118c231060509ee1af83a28463275425b859107f20fec13d8231049621e2118c103096e0fec1fc82310b1225aa118c27b060e19bc2fe86670bde040c25b856507f605040a583f9046235f2183c00509a215842ad850d0592142a118c26104d20994457892f1882356c1058231124109ee25b8591096e0fec1fc827a8207164425b40dd896e164406e8005098a10fc21e84b70ad615a42b383fb07fa0fe44af830306e2055c0a8815f020621e462582e1060e0fec1fb83f912aa0e44526898d0cf20cf44df430780aa009a181c4b7000a14641d440dd800a131425b85690aca0b7418480dd1895001e121800685b7130c2628a0884b7048c29d825a82ab14bc1f3857702aa1072150c269054105f628d817c85af3154166895285430f8465b8802853f11440be41a388a2139a0bec2bf0779058615f8a2080430014228807a803702441754005803600840028d2f0b22001600d800500bd03161938160800b0314002416189f6041a062c45902c100161fc83ff000a0ff449e801b064605f408384f712920fe41ff8935071e03120bec31d057a0b0416d40058036001402fc2bd055628da002c02105ba0af456c805f0542001401083290526006c1fc82c1131a128c62580a5014e283c3ea802500760bb202fc02100360b74186816108b227f4013400580420b740024027857a0b044c6400587fa0fe4013802100360c8c0d180050796056462585710ad2254426b852106fd001601083fd07f2009c3d087a3057e0014191856f05520c2422c82d712a1009e010801b004e017c2b8856f060634541b8405f804205f40af805e82fb006c013802106e215b402f80dd82b20c141e5402786de0db40af8571061d0086191801b0042009c06e41538ad2148206ec3fb07f2255443c8391018b0cec526402780360fec0a3814102960ff4196802712c603144b0889302fa05ec4398823115a253c1c880ed00b209a462c8802818b0ff41fd832d004e258c19184d7129d009e196802100360afc0028323004e0a7c147807f060e031416b8d19094605440bd8c4b06e20b7c170856d07c60d8c00780dc80ff224c27b8ce6804f009c00d802106e2054468c402780360ffc1fd85670ae2107c0a98027189624ca013c01b0042159c20f815106de0a3c27f84f709f60cb4002832307f601fc3c98026865b006c195c58b07de106a14fc3ff07f60a7c0a8815302f60dcc4758571061e24cc4a28863114203b41c9834e853f224c20f85670ad2162c1b988f300fd058600d807b857e0582010c07b0036346c0104161857a2972010c07b0036167403d80c5003600141ff83fb07ee0fc40b0841f02aa008443188a1102224cc1c880ed00b226fc4c6803d03790086251829309920c3c625832d06660a7c16f8021088105862c8807a818b006c0a98d1880ff0ffc1fd8307126501ee00d800506460ffc1fd83fd07f2257c4a1807b05420a7c1b4807f02c2029c18280c501260bb213dc58d12d103161fc83fb0f560ff44af829307ee009419580df0882255419c849106860bb404a83f480ff0ffc1fd83f9128601fc62583fd12be01ec1b4829f0f560a4c00d82bf000a0c8c1fb82df0882132c4aa80c504f625a42c684730aee271446f827f0b9224840cc890c84f70fec1fc895507ee135c1c7896b12e6162426440c5868a297203fc3fb07f2031203dc3f907f60ffc4a182930ce60fe41fd87ab07fe250c1fe895f003600140af890f06e615c427d8309004f0b7c220401b87fe0fec1fe83f90036009c03f895f12860cfc00d802707fe0fec1fc807f128601ec15f832304f6312c052834905ad0d8e19d835113790d261fd83f9104a21e41d4805908e601a419d898a85af0cec529427b87f201fc01383fb018b0ffc251894281670c24185857102be0dd203fc0b3004e006c00283fd07f2031416b8293069209ec4b387b500fd09ee059801b06c60fac13d4363804e1f1416b434987fa0fe4625830902b20d7c2f5896685af031405980270036) (q (ReplayFast.packedGroup 6 0x142c07f813e85ef09144bd421d879a142c09f8369043a0d3c3cc82f70ea90d3e1e683ed0a1604fc08d80ff8a4e05dc07f42f784ca090c328411b827e142c26b843d08561464273828f06fe1eb41fd811b06ca329c1b78787069e0be417b8c06869f15ec29385cb069d0d962bd8631069f19d469f421d851e0a4c26c83690746010a09fc1090a32142c14782930f3a1c0410e84d90f520c243db813f069e1eca184c3f1095a148210ec51902121c0410e826799921eda10ec5190ec60424380821d0a161e7418487b302360f3c133863b0c620ecc1e782670c7e19a4121833b08c50c2628c8109069e1c02133c58106d213dc206421d85220a4c29185290c461eca084c519021208743db879d191e1b8210ec50b0a32042413385830439099e14882930a4614a46a487b2843b146408484f50a161464084879d0462115c1b283e50f66087466f874a843b0ffc08b828f0526127404e85630c9217cc29687a909b21d8c3708165043904260848231879a0d92084c52b0da214ac02a82670a1615ec293811702ca04241188737088a1dec18484b501321aa2184c369051e0a4414985d10f3227540598309097e125433b444587fe0102118c10902ca142c1b480ad0ef6092c32884ab07fe1e642fd814d04621112295c2670a1615ec293843d0856146427384d70a8e19d42f88a2d0416008c0938011198d14861b4801900220e9420b40558a160a3c14980548a33146428ec29107de0ba202ac4eb09da015228cc3690752010a285c3690a16010a047c08f05d9142e28583a88a1b0cec58a450b887a10ac1b283ef09ce332437e836f0f161e6c01180110dba03d407685030a0a142619d82ab16291416147833b1611140e147829105262c2c58882f5160113fe2c484b289f7016434e417991561a2a0a4c63b0c2618fc31781790532052417e4457851e0a4c275845688870a4414985cb1a461494221422384d6083c11144f7862613d61b7878e8987127430b437f851e0a4c27584ed06fd02ee2d380ba897f0ff41fd879e896b0a3c1488d7a895b0a4400d44ab8496335a253c2670c59126e14782930ea613643bf4379851e0a4c1bc430b86161a92238c28f052603ec07c839288c716041b4828f0526143431b845789da0e4a21fc28f05261cb426c8738885b0a3c149871709b21c2a020c49d00810fa61578508871f0da4021437b8b0a15fc3db436986f60ddc21e842b087210cc1c78369087e1e421c7c42d071e0fa43d24453853213ca221c7ad03021dca1bdc38506f61b421f4c3e908861b421f4c37706d2110c1f4444581361aa2221c39106ee0da41c786dc887f0e44369443787e21afa216c79b07361b42214c76f03021e7a095c169023204aa212c5250afe151a1f4c39b0f350f8e37281cd09610f0e1558c1082bb05742bb43bd81ae19620c7c44f0321035e27c8236810b08ac06b85ed0bb20672021c04317aa0a3c2b9404387d20f0c00c8011051e018c03380af035e0ef40218b4f089e00e40c785d30b461824042865d15b50216149828f1812008c14a833d084a2c0a021c3c30022006403383e3039a06bc155808517522b745bb8b590086114c227803900be07d45c081e705022fba042c2ab077a0f0c008801900ce0f8c0e68063015e00cc0378ba916ee2d6404285a109790ef61488ba505020ef21f1c28f07c60aac56243e3851e303c15f8ac4877b0a445aa8bed089e00e40df81930ba6182414a83bd07c6088461044258276355220bc06307850fde22789a087d30a3c1f483eb969e0aac5ac43e987d20f0c008801900ce06bc1478293089e00e40c985d30c120a5419b8c090556308a1f4c28f181a0aac61443e78afa2f7a1f1c2910526307c19e8b0c878f00ac22489f303250f162be8a4a87870a3c4f643bf8e2e0a6438843bd85220a4c19d8c1e833b114c0ce43b985262c5c1cccb21067a30da1c9c76309b21ea219ac37706690dbe147829106190dae1b5836f0e010e06148845e86ff1d7426c87a286f31a7426c86aa86df1edc1e987b286d70dac1ec83df0f590dae37d83d10ded0da627b8d5086cf083c112436585220ba21b1c4f7073a35421a7c3ed023d02b6255828f052202b4188434986920824101869886931a54103870686870a3c148830a823f047c67b42eb81461bc2084c28f052603e407d80548147025414882ea80ab1d5426c8790800f10942188469000d002e19f84b30016028c5ec8343069223dc025806700aa24445ec810909620a8400685911932341207fc26501fd0d263928cf5134508062bb83bf0665051e10781468147002c0258cf513ce0804051806886671324199434388c2140c4fe400b89620d0c025890b00ce351c00543438b1a12cc19fc4a3102d002e402800a86731a4c1038704830b31b42ee8184865b163c6ce4327840608243fb432393a2088a00fc4a5003d0c1e2818d368607045c133812c8017002c01d8cb285b710dc19942d785562b6a150c431085211d214fc0951b0909fe2c884b28463028c1cc421d81f217020dac57f02320f6410b41b384120924307419b836606d454a4199906a2db20b0c82f1089035e06b84be811b080c046415588e612c20a5c27f0b2212942bb414789f208e2018c44913e600c20a0c51b191904360b781730f91023611f819916d901ee202840702f9017e0cd819280ab) (ReplayFast.packedGroup 6 0x9ac0218223044a146c0758d6503a5018600d820f028e055c07b84f9123e0a4c1488181049a0da406a871b0e5215fc66f813b0e3d008600d828f052613641238291030202bc01082f30236083c06b819f0e361c5c0308713077e016418f8ab482772f7c372826d0cb5046e01082930522060414784d9097e006c27c80ff048e05bc120824d028e083c06a891f01ee035c0cb811b087e05143d48207027605d42f486f3029a09b43c883d502e20c541d783828277081c342411b815e0a4c148818100320044147811b0e7a1cdc18f806300b20a6455a411b803613e410780d7032e051c07b891f015e0a4c148818106d2006400882070d0a17942f1862f0bea046c41582610086089428d806303a5046e1b485570afe0d6c3d9831f0f39008607f82470276006c1478291028e057c08d801b041e035c0cb814702ae03dc27c891f05260a440c0828f09b212fc0b783690e661e0c3c7820702ea1bbc136825703aa07dc2f282230b6a03ac01041758232087a0b8c01b041e035c0cb814702ae0da412b81d503ee179411182250c4e03ac254413b803602b40b840ff848e090400d80ff015a04ec04d875302e31c440cf820f01ad04ee09d8241048e03fc57d869c829325fc00d413b8482091c07f801b0022051c10780d7033e1a544d48d5e81ff03fc00d813b02aa1c1a09dc0970686006c04e87110222347a08dc111062103fe3968099013a1a7425a875281670da435d83e70235023e27c823a80ab15f4207401b8702006c1b4801900220ea420b401b8a3a03fc0598701011e015400d843d0856139c01180110dc203d4076850d0a0502ce059826701ff08c407f411b85220a4c35781810d4103fe02a850b09ae046c07f8055003610f421584e70276008c00882931862309c1f8833d01ea14220a2c291052610a209dc28f180d03fe02a850b09ae15ec05980ff06d20a44149877306fe06043d685250a8e19ec3348d5704961b6a08dc0550a16135c2bd80b3011e0ffc00d843d0856139c1b4828f05220e3c08d813b06fe1d7436d82451aae199c60e8c0705f2110a09dc38f023609a4285874700aa135c2bd801b087a10ac2738369052630c46138437067a05bc6b183f10dd10356648870f041e0ef2059c38f08120ea2047c36f011e015400d80ff0a160da414882930f1e1d9c3c3818107b608743c1863f0c7618bc33486310166126c275831f06b6050c34040b386d213b41218d56811f0a3c148829301aa02cc04740d580aa006c21e842b09ce03fc285829105261e3c3b384d70302309c3c1831f0efe33241b2408f80aa006c07f850b004600441488293011e135c3bc87a90dc2060418487b301ea2054380408f80aa006c21e842b09ce008c0088293184e0cf419b850d18620fc407a405585ea006c1498291051e01545fb82990f2213641778bd080ab006c285879d0af60a4c14880ff0ed606043ca8525011e0a3c06a8bfd075a30041f886f100aa127417b405585260a4407f876b03021e5429283fb0a1615ec02a85cb0bea12ac36840d585260a4407f876b03021e541fd80550a160da414782f9055e0a642e587910cce13642878755048a1b42047c08f00360da4285879d05260a4407f876b03021e543cc83d1043a18ec3098631194e051417e8525076203541fd857b00aa172c24c84970c7e19a4343813b09aa134c2e3862502920c9209dc50b0f3a15ec02a836907d1023e3cc808f0de20da4285801b0f3a0a4c14880ff0ed606043ca83d1043a0fec2bd863b0a4a01542e5849d0e6e126424b843d0856139c14782f905f604ec1d48c128277142c2bd868709aa134c2118601052a28f4016817519621aa2047c293052203fc3b581810f2a0fec285879d0af60da400d879907a2087431d852500aa172c31e85bb0c6210f421584e7024e18e41fa8293052203fc3b581810f2a0b541e886870a160a3c24c82f9182e135426984230ebe180462d401b81fe0a44149813b0ed606040b8879906de1dec18b808f0d520fd400d408f85220c5c04786a882e304ec3ce828f05220a4c0b884d901661d543bd86d101f20d3c37883f105d50d3e149829101fe1dac0c087950a4a142c2bd8055000a04640b2804105ef337c39b4171827605c417ac36f0ef505c618a86a9074a346a09dc43d0856139c09d817105ea0aac19e802300220a3c07a8b0885eb0a3c0b8843d0856139c17a41718276008c008828f05260cec1a882ab01ea2c0209dc0a30a160f341f8813b09ae0cec1a887b70dc2115c1b4828f052605c423886610c7e16d4317810f06b609141c942f585260bd209dc28f087a10ac273829302760bd61558c0a82770fb41f8834f087a10ac273850b067a04ec1d1831f05ed04ee147829105ea2c2409d82ec85ef0dbc3c7849b0f0e0bdc36743a386de1e0a1b2c28f05220a4c1aa80b309361e3c3778d690d9d0bde27682f6869f0a3c1488293069e0cec1558bf8869f10f421584e7051e0a441558bfa843b1604206413f8a6209cc640411f851e0a4c3b784d90e9d042660e854117d503fe0848cc901fd0426011801101ea0424378843d08561464273850b05261afc08f86e9048a058208fc109087a10ac28c84e70de20da41dc811b851e0a4c26c83a481ff046c084850b027e1bec07f86f0823704fc10e811f069e1e643d683d502350d3e10e810905d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf46c68bac83af02cc0c4806504d609145b780ad01321c3439380d503ad091605681f3040a0ce2027c04f13c902f605e855919b6169a055c0ab004908d612a8ad9122102ee56682c11859023e24881fa8023026c07d8059011e02ea003c011000d08c600882a8845b004444a422580223302070c01101c1088e008854a834300440d0421f802227da108c011042108760088c888203004408041fd8022312202ec01100b90096008802483f7004422041f78a7e10820b7c0b3014609e4375415581660984056818d031209dc13a87610eee1bfc35c816f060e045c04c82870f4e05542fd41d5816609dc36f415d83aa0bb20adc15b02b907a60b583c4824715fc09140ff84d203fa0dac27318e506c613481b4833706c40cd40c5886203120f0c039097901de03b8c9682ef14bc649410d82ee04320a5c401029501fe1ce807e83b309bc427416582ca200a043c583010d075617883ed05c906ee0208b2b166e06ec53c41ad888e122207cc18d031203e407d8709060e1c520d5c203015906662c58cd4830306641ef818083331bd41e886f883030f643d541798bea178c2fd809902e631d4117814c82e315fc4158a230d1d05561fe8cfc829306340c480d6828f005c0c4800f0899051607b82348277149c0bb83f9022e18d41ef863b139217c42c9822d049d048e132882a815b02b40c4818b03f9047e18c8c9a815b062c0f580ad04ee1d22056c26102221b9c135872f022e047c39f83df1aea020c05689ca823f09ac3978591096e35d413f87310106024434b809b023e0c540eb411f84121c1408dc155003d02b62df80ac822309d404a81e881ff0f6421240eb84ee02ca06ac0831ae902ce0c581ea815b05ac1ef864700aa15f433e818d04d202cc2fd85bd015a03ac11384d1084a151c39d852700321cba059c269031a02cc39780190e76109426880cb84d60892059ccd704d206340c485270a8e141c258874508e6035c382823f0e5500660918018815b09a41ef816b094e1d7c4e6872f0e76045400c40a3831a062c1378258811f0a64309862b0602157c571406788b607340d5404386be1c92011cb17066a0e62010c9ed058a0af41568ab280370f5c1f083dd12d500660c6818b0a76097a008c28f00421f0c00d847300860064008806700420a3c0118aa480870ac402140618b0a05e2021c021051e0b045e3402385562a9a010c02100360a3c011828f0022006403380210fa5008e23987cc8043008c021802104121b0a011c02300421a32021c14900421b1c0118021040e1a32011c0210086008c36182030d8d008e66f8043096a0a14141802106d210f4215843908660a3c14986c30d9e1b6c0e581c9047e0c4c16886c90532008a021c149050a0a0c010801b06d210f4215843908660a3c14986c7143211cc36781d11886136436984c319721b6a011c4d90da500860118d7300360904010836900320044033804300c20744051808f0b1a3252047c01b003210cc0d684f9011e163428f40a39972008a047c28f0526134442383a106aa136408f875d0ec61d54132838c80c3004400c806708e6006a020c19b0331008e0118041048e016434a40418046010464880190022018c00d828f0526090412383490e162a5c26c808f077e057c1a14041804600640088063051e02b4120824718f610b434a831505320164559402380320044031801b08e6074a010c241048e008438580230d3a052439680410eba161427d831919f616a42ff40418482008400d83630eae008c27d869d048e1c2c149829103021d640a4872d040e006400880630eaa0c7c54d4023848200841238afb0e16006c00c8433035a11cc0e840218042006c27c80ff02de0904149829103020a3c0a3891f01ee057c011804106f6044418886a518de0da43c1878717be1bba020c061096a01043bd40618036051c0af828f05220c2a020c01b09f2163c0a380f7123e0a4c1488181051e136425f84b50f06126c3c78c5f0dde28c408c859e8047006c10780d7048e03fc0108061028e13e448f828f0526136414881810082008c05180b30d5d028e010801b028e091c07f80610082163c0a880a3079a1072051c021041e006c27c891f028e091c07f806101ae0104147829309b2008c05182410166006c10780d7033e0a3c14983790d321a4418f829904da2f9c14081708167006c2c7815f02a2317c1f180ca8147006c2c786a918be1bc2011c0f705260a440c084bf02de008c08c85930b3616e431780b307b209a405188030d5102ce1b487a90f3a0c7c1ac40a382de03dc08c85930b72057c134812d0106273a011c0230022049c07a829305220604126801b06d20a3c0a2879501da0a645818b010a0a2bfc28d82bf1609010600d820f01ae067c27c891f051e0a4c26c816f05220604126836906f6010439e87ad09860512020c01b041e035c0cf8197028e055c07b84f9123e09341b480410d761a6435983d1093a02cc0f086910c7609b42f181fb04ad010600d84f9123e0dec10780d7033e065c0a3815f01ee0a4c1488181051e136425f816f049a028c3d187410d121edc24e852518de1bec1b5811904d2164c2e185c5008219d431985e709de13c433281d90c71028e00d84f9123e0dec0b78293052206041b480d5081e0f34051836a81ab006c107814701ee05bc1b4863f0b6a) (ReplayFast.packedGroup 6 0x12cc23682b881470244051819f1432002c06340a38122028a0efc1bf1539077655381c1168d028e0c6819f00ce032406381ab096208ec55b80a30092116c42d81df03ba084c10881fb007a1144126845f05ca320c1d483b7032a008c11982cf037e0faa167c8db049620f20e1c1c317ad08966ac8224833f02440cf41d59aa607ea0cfc0670962067c0ea420584ee0812033c09100ce35ca0efc1df10b5019e03381f085370a6c41e42cd8cba169463842cb848e08fc42a406783da12c403384930c19093e127884281c315d407042c983fa0dc215dc1fd06be014a0cfc19f0925075606380c90146075215cc21304390ad60208b3714f606e4596419b8b121542020c041033607040df8a8c85670acc5ca423393f22cfa10bc2170a8208ca159caa903822d22157c0f101e600920ebc49f0942075a154cd07110d0a7641f824111950a6e12088c8843f0f741ed888e81c704e427340e181c20094071821e85330f3c4594293857a0f0a148c2bd05ad097e15e825e800f16340038d13095e147c147c49f00ad0a2e48887d284732e441558b8e81b300dc56f40c3835608e202ec0c300b9030617682f107ca020202ec0c101b20172142c44b089e111c5b54283868e2c9213cc10b0b59054e2b8815284e72c1c1588a72817702ec16282bd158d09b65ea82c11551099e55582b11799097e1558b4e827704ec63e422f845e03e212cc7bd04821f8a127c241119d09361bb8d78829b0d340a64245829a0d44466423d84421ad2032c065079e0f444104231876e020209bc137083205fa117c50109fa07ea10bcaa305622f0a102c4e10b0e153a100c32907e907e619e83f683af015c6954101800a04040eac23b0357159c2b884b28323317432f405f85360a7402f418b8a8a150c619418984061fe20c0cbdd03ed05e624f84b282e3081c45f415b8782056a0b7c2310791023642c883f011a21320b1c7e7062a0c6446a415595620ac45f44061872e0c6403040b987c202e2097c12f01d505360a6833706962c720a6c7bb1649023e224819080f701ec047414980f608020a3c07b0665051603d848e80eb01ec03a413b80f6132209cc07b11f5048e03d89c481c701ec071411180f6144a06cc07b01b103e603d857681d701ec0b140b98af634c2027c07b009e0a9a03dc9b5017201ec2008405080e2adc15582bd074228e205cc9b114920ab407c80eb0c21028e02481cd195d027613489c880f702741bb8401080a0e8403d409d817201ee03d809d0c2101ee03d80a28173044405c86110592262205cc07b01722612088c2cf05760b2c30880f980f628ca051c0a3147103de0e083c681730aec05c40eb85920ae416789ac813b292416682b5013a263a06ac3d11111028e051898f01730acc4c440a385760adc524409d936628e204cc0090271019640d83db105100460b6801080b7362410e84b280af138c26e81fa803b16240d084b28033081c10488c0801f034c19e8324800b0014056801901d602cc0c4800f04d61ddc2bf801d011a1d3200ec0b304c206340c4830702921db4365877501f60e1c02b8247188d003e00280ad0032081404c80eb0166098413a8173001e1bfc0b885fb0b56007406a80b8803b015c35e400f9aea045c00c80b304ea05cc00280ad040a03ac00782610106016c25184b1096e09fc23385790b1a1ed410b837d0f72102c288801c80b7020c00280ad0032081404c80b304c205c42fd85ab00b602e200cc0eb000a06bc059826103561ae4135827502e21a7c34785fb02d216f46ba808300320c0a00ec0b304d6075412581548033003c1ef86b107b227543564005828e1a4c059826b0e1a09d437182770e4e006451185f5022e05a40568099003a001407c8592803b02cc13a86e304ee1c9c00c8a230bf6190c00786350e3a27540eb8718803302b40f9818a802f14bc65f400f816609dc0598275001e006400b83150dd9005e0078019002e0c543c64017801e006418a800f02ce02b404c8019000a02cc130820702e217ec1358765022e053407b8017063209fc3c24017824617d42bf80ad031a06242b88495047a348c0bc8750801f044400786a3003202cc135868f0d7215fc056849d0d3e01940d5811b002d003e00c86a3001e005e18986b0801f162400b801d087610d400783ef06560a9c03189bb05d20b9429787d30a9a046c0a04065822e02b404e83ff016609840c6818902d20a2c2fd85f513e2178c69180f703f213a4117823d0d3500660598065022204ec0a2801904d61dc200cc16f01660984056820719360f7c1e983dd0ed2006405187b082df02cc13080ad0dd605bc00c86ff0302081c64d414582761a7c13580b28277044403280b304c204ec0a2868f0d62326c1ee86a6828b051405680b304c2161406a837c828b0194059814504ee1ed20a2c06502761e1408886f9022e02b424e83ff016609840b882450afe17d40bc8d22827702b4103811100ca02cc05686a30d620ffc04e813b04ee1ae209dc68f022e05ac0598261031a062431a813b0c761a6c0a28592848b02cc13080ad031a06243c2875b0afe0c1c41587a10bf6186422941d781aa06c2032c0b304ee01920c5c203067103e607c86c080cb06240eb818b00ca1a4c5b781ab83561a4a0c5c11b0315075e0eb82450237046c13f424583ae062e0d7818b16f6)) (q (ReplayFast.packedGroup 6 0x2c0134001962a000455b802785562c22000cb29039a0bcc57b8ae903c2173c63485d30c3a18240d7844f00722c5415e8c65055606e4210848d16422c24587847900e205341738ad103e202d41308001004e0c6a0e8c2ab1671072e1fb8b3c832f2b3c1588c1481eb00fc07a8067001904d62e481970012019c006813482f70e44669412f801a21d41d48d55008e01140bd812e83931144262821c820b084c08241c7997608320e1c2b7153906fe23581d2837b071413c41bb99160022050c067014106e6224883903c10436086828c80d3019c6458069001103e60e8822281c7114407c822d01c503ee07d838511dd02fe0b680590736160c12588f5017d06de6ac8237098e07ea070c35107ed02ce59b8b9701c22e62046c08d016506b6239886a834b0eec174418196662cbc0fa8b3c82f306ec0df81dc81af035c0e581c281af2eac59e81c71721023606b808d11c90586191822880a7014c60141498a720602014c02b00522b4a048c25f0121025e4548245012d04d604a8d5482672a141a58a88820b10c427e810482630cec26d40ab906e092c461406580ca02aa006c00d1a010496053830e822b0fdc5a540e985720a6c5d440e186960fda06dc58f0bc1032e07981fd0195035e10f80b2815702ac40e40d591ce238c1ef888c815720b41ea8824806f00b401b8a6e8133032c04c40a7814e02aa065c133026203aa05bc82104d21f62047c08f11fe2da2059c2a911b1025e45a83d5115d023e1a5833716c900ce0198ad2811b0f8444540778b1202cc259405f88422f74047405385560b0453e401390fe013c1538013024900461a5853f035900262588009012e00242c884b7011a11cc05b839d096635dc47b807708d20ddc23680670106017c3e9805302a60964141801102e101de0048097001202342398469016e050447b80670b2212dc259839d1aee11b4002821d0a2a226c2c884b300ce3324049823900ee027c113833102c1031e0ef82d6811b023400480978b2212dc06081ec811b073c00480b7074a21dc2c884b308aa02dc0a083a5096e06ac03380051992022c04981fd011a06f46aa8375002a279a046c2a1034a089c00a80e918ee0dd203bcd550d6e036c03b823d03d50206120891c80bf019c00281790356075202ac3610291002615280090083019c002800680130a94004858d00ce001406380d680130a94236858d00ce001425984b711ee087400482ed04fa0102029c7d3039206dc54882ab151d01060f789ff042a0202004c2a508da019c002858d0966087424f8473016e146c47b84b7113606ac23484670476032c500801d05ca098413a81350b6201040b18be3011a08fc141829d0afa00240298a7f15222a4c168803903ea017a029c067000a0a942398469016e06ac44d858d096612dc28d846d043a23dc24f80cb047600741728275026a0984020808d0012058c14e85b1047e15f420a863b0c260a0c13a84950116024c02980971ade0bfc6018ce308f603da029c067000a038400a80531aaa089a029c57d082a18ec30982610106082c4fa821b00aa014c173814d0499014e17483cb079a04540ab840300a60a5c0dc405581aa0152004c7d3057600244f3408d82c62a9c159805901190b9628d80cb140207aa15dc7d3187e279c6b78d771ae20aec267824d0d6e1b12065c21501950b6e1558aba856b11f412e42a5839e0a943228877074e02da0d6c1ad18c90ace61d87ec854b08ec1d4826c85331f3c13487f0851f11f44c041e991fa0c641c541ad98d606b202ac0550c7617c40f488890b2a220a0f4c85103d103561ef80d484770ddc0e780b7816e12c20dcc88509e622020a9c23b0f7902de05b81b90b22019c0028152837302dc66f81b904aa00820dcc1b9016e164425b841b03560f941478195113221aa147c0b71aba09fa12ec44913e63182127c1390345077e12382490f9506060f1825c816f02dc03380050b1a054a05bc0b70712019c0ef82d70c8a06ac010818113b906e60dc86448477081c41b41b990ee06ac010823b08b223b205bc46707122e540ca8aa917c2322c5ba81b9016d089610388c2816f2e540338005003a2f5405b87ed0fde1ef43f88d270afa34d43e78275178a15142a08d16837f06fc0e48a7e8303024c045818d00a20892046c08d0f7a20ec41b8317040e2e420bec4490302064a026c04d02f908fe11f824e82a712cc234828f02a5094648882a48423094410841df8566077c15981c9053106ee59e8a99038a2e42020c1bb056a010453b42a590ee0a8c152846104750b5e3de824b0fdd0b56241848502210a6654e81c5167d077e0ef8a82848b006c1ed8298829b053412242b985721f72118c23103d90b3e16d82e485970edc19741cb839606fc5ae42b9857a0a6e1618baa8387070c5a3427d84d61d0a117c27d045d08fe123823f10b9096e02b8152810327fc12d808084630bb411882f0850720ec12088c6849b0b2c14d423395ce0cf45b8422380ce01a2008c315002105d60b48174842305ac335417587f605d203ac01300e906162238184833f202c3ed418d9ab20842059c0b3044503260688b3481470d041a28282813f0c9c3f48207117902465a68b5880cf02440338d1d0b2212dc13f89cf013e117c1f2848080cf024406480a30186019a051c0a30b1a063403384b1018f) (ReplayFast.packedGroup 6 0x3a009c36d06e2055c0a8815f00f2013a001c04700b6297c02d847300f6015400f8003002601cc01b8ae1026a01fa01bc47300f60154023805b006e007c001846b00ce00144c08477013e1624028405b88e6015400f800308d606bc227818f0b9e31a402d807d00f6011c004808513c22c6c0218272810b033c03ec07b008e0024009807d16462b3c5f281bd1872010c0cb407d835e063c2e78c69089e11cc02a801f000611ac02dc05100ce001403e4055808e01ec001801308de11cc23581af00ce00140698055089e063c2e78c6900b62a7c5df8af3172e06f45d98d29039201f629e8589013e11dc245405b80f6000c00981af07ee278406c800f0a7a017a02acb4114f22d0c56f8b37088e0d340858295133a0a3c3058b3b166216bc63f80ef098e0322001c04700b6297c02d807d00aa02cc23982850026000c01680850c0a31a40fb8088810b0a5407f808f04f62d42001c0b308e6011c02d807d010a007c142801308de11ac0014055816611cc023805b00fa021400f8285002611bc23580ad0562000e544813303ee193c32a861f0c120a5462d800314de01541d38a8106aa27ea056c04700b602b2059c04700b601f4042847300e5021653c8b43168a00b4040c1f718d603fa03ec05b008e004c54282c116b5016e0d783f700f6004c239805b02790156033800501be01541d4407b808e01a6034800880ab164402a405188e60482009c46f08d6019c00280510b22040c20c84b30356226c10e83e519920fbc042807b05460d7c0278013099e01f412981ea80f711cc023807b00a101fe237847300ce001407185891a51016e03983a880ab015409d812b02de0d840ad404788e60ea403380c110ea011c62e81cd007604040d5803508e611ac0d780050b22040c073805b00fe0204114822704ea0ba413584cd074a04dc1f280ea81030b9c09e80810165030623981ed0752040c06040ad85622a1a03dc7d300e716440734069839a01a4081891102361f4a034c02500a311cc1d4402588e607340cf801f00ce00140d580210e4a2444028806900e600fc16480df004901a623981cd033e007c13f8473039a019c0cf802105da039c48882e10b120b7418282f1000a032c1fa40358a361144034851b01ba164401a8085028900d60d5846b00ce001422884df00f5003e23984511a52068c25c84c100ce001404280e30b22003c4e881af176a2e2c577844901a200d40c985cd019a061c0d782c115360fdc5c981cd045608ca007c473035e2e9c5768bad006a350c2e6861f0b5a003c4ad835501590216092812f094611cc00f81a30982114469489d108d606bc083845d035a2e7c5d88b73171a02145ca412f894611cc00f81a30982114469481cd122204941b681ad173e070c5d441258946146c00f84511a5227440d7812f044204940e6833f0472051c0e88b3c828f0fdc0c782330b9a175c0a382ab033a08ac5c44147973a0cf4575412f894a128c28d801f030611440338161024a04bc0c8412585160022090c145023b16441d440ff88962122079c209044903c603380050439036657a834d177d034e01c80d8817f011c32040ad87422ea2051c0a303ba000458f409f88a203fc0fd407f80ce04ba017c1c10325001e05f80ad000e00bc03380bf00c311cc04f402f817e00bc4258247117a02b40dc8d1e805f019c3fb884b02da02fc06982870bf217ec2da85ab0be6018402c80fb12020e74017867111f202fc1ce832d0656275444b807f1212240c18e8412805f019c3fb831511f20cac017406180ce1fdc030884a81a7212c03387f701a60186030890481a702fc0ba80d302aa2422073c01f096502fe073890700ce1fdc07888f9062a212c0e380be81cf241c425839b00ce1fdc02c816d01e223e418a89050752160420a80e70c7e23a4317835d03aa2402078c907028e05a448280670fee241c18c80f10c2a212a078c0670fee241c2c08d0b0c8e17f425184ff04c2241c03387f7036622f425180ad121209a4132889711e2362408e8535096605840a481fb024203c407982af037e012c092417591e2098c13283f3121100be017890882d3128c27f8909005e05561348cc9112d00be66489d5038e225c48181b107b200ba0a3c39b109504be0ef812e81c7077c07140cb83be032a04cc1df013101560ef80548027077c009414583be093a09dc1df027504e60ef82d4809f077c027407b83be01ea095c1df028d04460ef814481ff077c09c40fd83be044204bc2a10345006e04b895d003625641ef895480030d3400040eb83be03f41ba80eb03ca0a9a07ec15f0351034e2988204813b0f7c04e406f82aa0ab41628aae80030d2c000402f944617dc32685fb0be616f42fa857f02d20fec2a48525025632a420980ff0cca00bc0378c710976034c166864f18a2187c16c8325013605d41ab80fd0b96104424e8734838f019c08d809e809b128c026830c82b3076c12b8159038d07862df862881030204125824310a90206040887083bf15d42b584b2816f207c05b88190f821f1a0eec35101460d3461e413586c20e7a02ec13500b9075e2238c7080eb04d403a410180ce0402009c4310025015602a813a809b116402641d584a228520dcc47303ad05361fb8b4680e3119407c400180022c52013c1af0445000616082bf14ea2c9c5728001162a))) (q (q (ReplayFast.packedGroup 6 0xd444d859d0336025404640138022003c1e6800309620034033801b006a007c44d859d0042066c0098095043e0454140814c8037003c01f8003012a20c2008c02f02f1003e0f880038962003c008802f0092000c5af8b5b14fe2d8401480808007000c008c023003e003c0068011185e006c1118ac6803712c40e082c507ee30b41a58035186500460118039003e079c00784b1005e006c0088a9303820b140be8b81006a2e1a008c039096211f414780f700220d0456480351581006e561801b1705008e0f3800f001a2d7c5ad8b3308fa088c5af84b114fe00b400880451979006e23e80f6801f00ac00f81e7004600bc227801b004a17342e78c4f18d20b9c227800d001e338c11a80328037008c01c802b03ce00bc00d402b8006008e011804b0c1a07b2011cb5f005e079c1738b33001a2d4c0c281f303020954029401b958e0ad454940198032008a007cc7100562dfa001c02f0096003c25880030092010c00d400f801a12c4007804b005e002412a84d119ba338c15089f90062071400b84d700bd012e47b84b107560474010403180622b1c53f8ac904ba27e4667847b06760d2c5388abd157e11fc561400f91ee000c007800908da226c01d404983e207b401a80210c19011e29380b8808b00d45b0401983160062005c00b00870954004401d80ce001400e403d84aa1f4a01dcc8b034e163408280f1024500be00682228047008c5fa402b889231b2012c02b005d005e01288e3002e33244464017824e019c3f7802511c6337c0798017004b00f4473804311a60a7c446872100ce1fbc01d80f3004a084201dc29f081200f406a88e700762232021c29f081200f406a88e7111a010c03387ef01e600ea021c03d11ce0a7c20480d5111a076c13480670fde177c46b8317008a326a01ec0670fde162414f888d08121c8c42088db0fbe323c469813f0a620684272803d0c8a07640f1822e807b161464286470bfa03b41ee816b0812044c08680b10c7e18f42da85bb021e050c0944017802e238a01dc0670fde09a408f4017911a236c03387ef002e0f341f083d71996239c470814f033205dc4ea82f104c20b4c46b8083062a00ea00bc8db111a21042c88017022e046446988e107ca332c20d815106ee00f44738cd30c8a083c061403d84de066200bc8db111a2104076859100ce1fbc0b3804311c20f94665841b029e0ddc01e88e70332005c03582f104c2134418e8083025a07841a9404391b6223442080ed00ce1fbc0b3804311ce0fbc14482e901060b4c09485b90c620ed451388d2808722340218840808b12940da80670fde03cc66f80670fde03cc473888d04d21c8447180d506322724668864511a6083c13581588087046446d803d944609a4670816480672de45c289b7183500c601c8032804f1144018401f803e003c013401f803e03a2013c19f003f007c0138044803f007c0218015004e1f4a00ac45906be3494151801518fa132c15084a30221007e5d3801f175e0cec01381790395007e01382c7003e1f4a013c03d15da009c021403d80ce00f403182230096000c3e64043967a113c01c80d7008e202411180f9130e01243e6864108ca010c4888c3f015e02945d382f3009a2b544e7806d16f62eb41fb851706762e8c1d48baf090e015a026c07500b9011e06b804715d9009e01a8027167a03845d74047858e011c59e8bab05862ea41fb833d174e34b43e6404780e21f32022c00303a500ee0b9809b017a293a01bc42f084e00c200dc01b043100c6001847480472fcc29f8bf08043008404984a5004207fc012800304460eac2b388f7004609b2010c0250006088c47b806713ba031c0ca8020804b0eac2c888f70711008e32280a90319008600181ba803f1164001814080370b0416d4019985e15046184013803206243f6400f8006088a006c4b10007000c007800d004a073c17880670c82011405f8098801f025400680f500d20036010800d001e11cc0738589035601cc1c4801f08d6000c0d78023012a024c00982e705ba006c1fb8b6680470084006800f08e6039c2c481ab00e6007c23580030062024c00982e705ba006c011401380ce001462582e9009a004c10080a6806302540104023801e06ac23980730712007c0018b1f01460cf403f8c3480430034007847301ce162403983890006019c01189d918ba073417682f119ea0b7416f802080470034007847301ce1624039800300ce0bb41c481af05c20b7416f8065004600c40e682f119ea0082011c38900ca0b046168b5915ba008c614403194da2a0c5668acb0047112419083f4804309c41fa400d88d600dc1518003004211ac01b82a30076003c17882ed08e6039c2c4807308de000c2338067035e317400681cd05960e241518bc90356019c0488047052207a414980b5006211dc0ae81b7004602da023cb1303f2308a01dc00f08e6039c2c48073071211bc001806713da31740e6803b02022f2404881e90072058461682b503ce2e0201bc00f08e6039c2c481ab00e611bc235800300ce00140838037008e07ec04a808b012605fc6a0886f009e0b8c0d24047818a21fc04a808b07ea0b3c1744037835608c4083400f88e6000c235800f03560e2443581030b22107c0a8837314ae202a007c00315e22eec59f844f000606bc52083f70b9e039419e8c690cc6) (ReplayFast.packedGroup 4 0xb4002824919ae17dc3268047000d006644082070049000e46282070005005645c82070045003e0b8802a8003163400083ab096e007401982030412006c00a83130032036c007801f0062091c0bd40338002163425b84b10066036c00e846d096603c41d5804b007e011400180250722334c082804280971634103804980020c541d584b71175011603380608087019c12c403f80ce054a01cc067053100ce03381628063019c193402d80ce1fca015c0670fd500a603387e0804b019c3e7402380ce1f9200fc0670fa1006e03387fc8033019c3fc401580ce1fd2009c0670fd1004603387bc801f019c3df400580ce1fea001c0670fe100060178179000612c40068067000a00740008035012e226c0f5846901fa04e412d40018002000c1144001800607c400784b1000200d45f1800d0446000c00886570ca61754325818f16962d842a0813100a600545ab40118006075c210801905ce0422007c00d09620004111803516be30cc1fb8ce3067600546124001807e00340008c2d01760ab40508c0480030004173803f001e075c32b85d5031e32f400680a10121003e0068c19058a0ab455e80a117ed000601f8001001a30a416282ad158602846004001802600441e68003001a003c00c855300022372007c0030022003c1e684b1001a)) (q (ReplayFast.packedGroup 3 0x95422d8267004e085a008c02f0011003e1048003802223040148319002a2204009800300222304000800f11a2005c0148837015601646628615116e09946ad88b8801f004c00180111182000400b8029072a343431f86690b6a119c04388b7106e02ac30a80fb04ca003c69c88b8802b004c001801111820004055809c8027001c03b4011802a00a2003c007002200a400988c1002b16440244013800e004413b80030e0600540098001003e005a00ac00704ea0062009c00704d60052008c207000e09d400c82770006000400b80111ad6004a003c209000d007e1ca8210800f080c13b826b04ea0984000801f0036) (q (ReplayFast.packedGroup 2 0xc236800d0ade129401d800880070104000c0011026003400481ab1136052c01e4001801a000425880210752003466f80018006081c00084b1000e001401a8223006e00240d38caf06ce2272002c01d000a00bc14f8039000e002c03740058406000e2588001001e001400180070492007400d802f0022) (ReplayFast.packedGroup 0 0xd044600042c684b30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17911 : (runProg 6 (evenMask 217) (s17911,get4 s17911 0) p17911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h32 h34 h36 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u120 (R u102 (R u86 Z2795 86) 102) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s17911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4834,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1180 u88 88),Z6282,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7778 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3632⟩,⟨⟨(R u65 Z239 65),Z5058,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1617 32),(R Z6758 u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u113 Z2738 113),Z3881⟩,⟨⟨(R u79 Z550 79),(R Z5488 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2002,Z7139,Z2002,Z2002⟩,(R u127 Z3062 127),Z4188⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5994,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2248,(R Z7469 u104 104),Z2248,Z2248⟩,(R u63 Z3270 63),Z4630⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4888 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1333 90),(R Z6483 u92 92),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2510 49),Z7811,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3701⟩,⟨⟨(R u79 Z331 79),Z5167,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1809,(R Z6803 u88 88),Z1809,Z1809⟩,(R u127 (R u120 Z2837 120) 127),Z4004⟩,⟨⟨(R u79 Z658 79),Z5643,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2104 u33 33),Z7166,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3120 u92 92),Z4245⟩,⟨⟨Z951,(R Z6054 u92 92),Z951,Z951⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z7536 u88 88),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3375,Z4678⟩⟩,⟨⟨⟨Z88,(R Z4935 u76 76),Z88,Z88⟩,⟨(R u32 Z1400 32),Z6592,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u113 Z2540 113),Z3761⟩,⟨⟨Z380,Z5218,Z380,Z380⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z6864 u104 104),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,(R u113 Z2940 113),(R Z4054 u76 76)⟩,⟨⟨(R u15 Z730 15),Z5827,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 Z2147 34),(R (R Z7211 u82 82) u88 88),(R u34 Z2147 34),(R u34 Z2147 34)⟩,Z3195,Z4356⟩,⟨⟨Z982,Z6155,Z982,Z982⟩,⟨Z2340,(R Z7563 u88 88),Z2340,Z2340⟩,Z3460,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5030 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1500,(R Z6683 u118 118),Z1500,Z1500⟩,(R u113 Z2634 113),Z3847⟩,⟨⟨(R u65 Z446 65),Z5305,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u102 Z1901 102),(R Z7047 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u90 Z3004 90),(R Z4120 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2218,(R (R Z7277 u82 82) u104 104),Z2218,Z2218⟩,(R u63 Z3242 63),Z4466⟩,⟨⟨(R u86 Z1057 86),(R Z6214 u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2367,(R (R Z7680 u92 92) u118 118),Z2367,Z2367⟩,Z3525,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1199 32),(R (R Z6354 u88 88) u92 92),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2454,Z7782,Z2454,Z2454⟩,Z3639⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5068,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6763 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R (R Z2774 u38 38) u56 56),Z3958⟩,⟨⟨(R u79 Z557 79),(R Z5493 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2024 u104 104),Z7144,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3092,Z4202⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2253 36),(R (R Z7494 u88 88) u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 (R u120 Z3292 120) 127),Z4642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4897,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6511,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2527 113),(R Z7823 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3715⟩,⟨⟨(R u79 Z343 79),(R Z5174 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1815 u100 100),(R Z6824 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2849 127),(R Z4024 u106 106)⟩,⟨⟨Z693,Z5681,Z693,Z693⟩,⟨Z2122,(R Z7172 u118 118),Z2122,Z2122⟩,(R u63 Z3140 63),Z4252⟩,⟨⟨Z966,Z6098,Z966,Z966⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z7547 u88 88) u104 104),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3395,Z4692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4958 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1412 32),(R Z6636 u104 104),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u49 Z2548 49),Z3765⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5240 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u36 Z1835 36),(R Z6868 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u113 Z2952 113),(R Z4072 u76 76)⟩,⟨⟨(R u15 Z735 15),Z5833,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2152,(R (R Z7233 u82 82) u92 92),Z2152,Z2152⟩,Z3201,Z4366⟩,⟨⟨Z987,(R Z6170 u82 82),Z987,Z987⟩,⟨Z2345,(R Z7655 u92 92),Z2345,Z2345⟩,Z3465,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5035 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1516 32),(R Z6703 u118 118),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u120 Z2678 120),Z3860⟩,⟨⟨(R u65 Z452 65),(R Z5436 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),Z7067,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118)⟩,Z3018,Z4140⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5864,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2229,(R Z7289 u82 82),Z2229,Z2229⟩,(R u127 Z3250 127),(R Z4486 u106 106)⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z6226 u82 82) u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2378,Z7700,Z2378,Z2378⟩,Z3542,(R Z4777 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1264 90),(R Z6387 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2477,(R Z7789 u118 118),Z2477,Z2477⟩,Z3665⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5089,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6772 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2778 u22 22) u38 38),Z3980⟩,⟨⟨Z590,Z5505,Z590,Z590⟩,⟨Z2029,(R Z7152 u104 104),Z2029,Z2029⟩,Z3097,Z4224⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6015,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z2257 36),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u127 (R u120 Z3298 120) 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4906 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u31 31),(R Z6574 u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2531 113),(R Z7829 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3733⟩,⟨⟨Z365,Z5185,Z365,Z365⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6834,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),Z4034⟩,⟨⟨Z704,(R Z5817 u106 106),Z704,Z704⟩,⟨(R Z2133 u106 106),(R (R Z7188 u82 82) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3154 127),Z4338⟩,⟨⟨Z971,Z6106,Z971,Z971⟩,⟨Z2316,(R Z7552 u88 88),Z2316,Z2316⟩,Z3432,Z4706⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4965 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1471 u31 31),Z6659,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2569 113),Z3813⟩,⟨⟨(R u1 Z414 1),Z5253,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u36 Z1843 36),Z6900,(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z2965,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z743 79),(R Z5839 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u34 Z2156 34),(R Z7264 u82 82),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R Z3227 u118 118),Z4438⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z6186 u82 82) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2351,(R (R Z7660 u92 92) u104 104),Z2351,Z2351⟩,Z3493,Z4753⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5040 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1534 86),(R Z6741 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2688,Z3866⟩,⟨⟨(R u90 Z491 90),(R Z5447 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),(R Z7090 u88 88),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118)⟩,(R u63 Z3035 63),(R Z4164 u106 106)⟩,⟨⟨(R u15 Z765 15),Z5931,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2238,(R Z7314 u88 88),Z2238,Z2238⟩,(R u127 Z3257 127),Z4498⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z6238 u88 88),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 Z2389 102),(R Z7714 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3589,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4883 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1287,(R Z6402 u92 92),Z1287,Z1287⟩,⟨Z2493,(R Z7798 u104 104),Z2493,Z2493⟩,Z3686⟩,⟨⟨(R u15 Z308 15),Z5098,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u36 Z1770 36),(R (R Z6799 u88 88) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u63 Z2823 63),Z3992⟩,⟨⟨(R u15 Z622 15),Z5628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z2048 36),Z7159,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3109,Z4234⟩,⟨⟨Z922,Z6027,Z922,Z922⟩,⟨Z2261,(R (R Z7511 u88 88) u92 92),Z2261,Z2261⟩,Z3324,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4924 u76 76),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1390 u92 92),Z6584,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2535 113),(R Z7838 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3756⟩,⟨⟨Z374,Z5210,Z374,Z374⟩,⟨(R u36 Z1826 36),Z6853,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2912,Z4046⟩,⟨⟨Z714,(R Z5822 u106 106),Z714,Z714⟩,⟨Z2142,(R (R Z7206 u82 82) u88 88),Z2142,Z2142⟩,(R u127 Z3165 127),Z4348⟩,⟨⟨Z976,Z6135,Z976,Z976⟩,⟨Z2327,(R Z7558 u88 88),Z2327,Z2327⟩,Z3451,Z4730⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4987 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1495,Z6671,Z1495,Z1495⟩,(R u113 Z2623 113),Z3823⟩,⟨⟨(R u65 Z434 65),(R Z5294 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6977 u92 92),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z2989 u26 26),(R Z4106 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5846 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2211,(R (R Z7273 u82 82) u104 104),Z2211,Z2211⟩,(R u63 Z3234 63),Z4452⟩,⟨⟨(R Z1048 u22 22),(R Z6202 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2358,(R Z7673 u92 92),Z2358,Z2358⟩,Z3500,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5047 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1546 86),(R (R Z6750 u82 82) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2705 49),Z3875⟩,⟨⟨(R u15 Z518 15),(R Z5481 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1989,(R Z7112 u92 92),Z1989,Z1989⟩,(R u127 Z3051 127),Z4174⟩,⟨⟨(R u79 Z786 79),Z5951,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2243,(R (R Z7381 u104 104) u118 118),Z2243,Z2243⟩,Z3264,Z4512⟩,⟨⟨(R Z1154 u31 31),(R Z6266 u104 104),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7770,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3616,Z4809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4836,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1187 32),Z6290,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7779 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3633⟩,⟨⟨Z247,Z5061,Z247,Z247⟩,⟨(R u32 Z1623 32),(R Z6759 u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u113 Z2739 113),Z3885⟩,⟨⟨(R u79 Z551 79),(R Z5489 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2015,Z7140,Z2015,Z2015⟩,(R u127 Z3063 127),Z4193⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5995,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2250 36),(R Z7470 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 (R u32 Z3271 32) 63),Z4632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6490 u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z7818 u104 104),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3703⟩,⟨⟨(R u79 Z334 79),Z5168,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1812 u100 100),(R Z6818 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 (R u120 Z2840 120) 127),Z4018⟩,⟨⟨(R u79 Z660 79),Z5645,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2105 u33 33),(R Z7168 u118 118),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3124,Z4246⟩,⟨⟨Z952,Z6078,Z952,Z952⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7539 u88 88) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3378,Z4680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4936 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1401 32),(R Z6595 u118 118),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2541,Z3762⟩,⟨⟨Z390,Z5220,Z390,Z390⟩,⟨(R u36 (R u34 Z1832 34) 36),(R Z6865 u104 104),(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,(R u113 Z2943 113),(R Z4056 u76 76)⟩,⟨⟨(R u15 Z731 15),Z5828,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2148,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2148,Z2148⟩,Z3196,Z4361⟩,⟨⟨Z983,Z6159,Z983,Z983⟩,⟨Z2342,(R Z7634 u92 92),Z2342,Z2342⟩,Z3462,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5031 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1503 32),Z6687,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2635 113),Z3848⟩,⟨⟨(R u65 Z447 65),Z5308,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u102 Z1905 102),(R Z7049 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u90 Z3006 90),Z4122⟩,⟨⟨(R u79 Z757 79),Z5856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2219,(R Z7279 u82 82),Z2219,Z2219⟩,(R u63 (R Z3247 u31 31) 63),Z4468⟩,⟨⟨(R u86 Z1058 86),(R Z6215 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2369 u38 38),(R Z7681 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3536,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z6371 u88 88),Z1235,Z1235⟩,⟨Z2465,Z7786,Z2465,Z2465⟩,Z3641⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5069,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6765 u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R (R Z2775 u22 22) u56 56),(R Z3974 u76 76)⟩,⟨⟨Z579,Z5497,Z579,Z579⟩,⟨(R Z2025 u104 104),Z7146,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3093,Z4204⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6007,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2254,(R Z7495 u88 88),Z2254,Z2254⟩,(R u127 Z3293 127),Z4644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4899,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1343,Z6519,Z1343,Z1343⟩,⟨(R u113 Z2528 113),(R Z7824 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3716⟩,⟨⟨(R u79 Z344 79),(R Z5177 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R Z6827 u92 92) u118 118),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,(R u127 Z2852 127),Z4028⟩,⟨⟨Z694,Z5683,Z694,Z694⟩,⟨Z2125,(R (R Z7174 u82 82) u88 88),Z2125,Z2125⟩,(R u127 Z3151 127),Z4318⟩,⟨⟨Z967,Z6099,Z967,Z967⟩,⟨Z2295,(R (R Z7549 u88 88) u104 104),Z2295,Z2295⟩,Z3397,Z4694⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4959 u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1413 32),(R Z6642 u104 104),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u49 (R u34 Z2549 34) 49),Z3773⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5243,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u36 Z1836 36),Z6874,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u113 Z2955 113),(R Z4074 u76 76)⟩,⟨⟨(R u15 Z737 15),Z5834,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z2153 34),(R (R Z7241 u82 82) u104 104),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3222,Z4368⟩,⟨⟨Z988,(R Z6174 u82 82),Z988,Z988⟩,⟨Z2347,(R Z7657 u92 92),Z2347,Z2347⟩,Z3467,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5036 u76 76) u106 106),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6707,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R u120 Z2680 120),Z3861⟩,⟨⟨Z459,Z5439,Z459,Z459⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z7086 u88 88),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,(R u63 Z3024 63),Z4142⟩,⟨⟨(R u15 Z762 15),Z5865,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2230,(R (R Z7292 u82 82) u118 118),Z2230,Z2230⟩,(R u127 Z3252 127),(R Z4488 u106 106)⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z6227 u82 82) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 Z2382 102),(R Z7705 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3553,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1265 90),(R (R Z6395 u88 88) u118 118),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2478,Z7790,Z2478,Z2478⟩,Z3680⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5090,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6786 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3982⟩,⟨⟨Z591,Z5508,Z591,Z591⟩,⟨(R u36 Z2035 36),(R Z7153 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3099,(R Z4228 u106 106)⟩,⟨⟨(R Z887 u22 22),Z6019,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2258,(R (R Z7506 u88 88) u92 92),Z2258,Z2258⟩,Z3317,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4913 u76 76),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1366 u31 31),(R Z6576 u104 104),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2532 113),(R (R Z7832 u104 104) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3735⟩,⟨⟨Z366,Z5186,Z366,Z366⟩,⟨(R u36 Z1823 36),(R Z6849 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),Z4036⟩,⟨⟨Z710,(R Z5818 u106 106),Z710,Z710⟩,⟨(R Z2134 u106 106),(R (R Z7195 u82 82) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3162 127),Z4340⟩,⟨⟨Z972,(R Z6114 u88 88),Z972,Z972⟩,⟨Z2318,(R Z7553 u88 88),Z2318,Z2318⟩,Z3433,Z4708⟩⟩,⟨⟨⟨Z139,(R Z4983 u76 76),Z139,Z139⟩,⟨Z1479,Z6663,Z1479,Z1479⟩,(R u49 Z2610 49),Z3814⟩,⟨⟨(R u1 Z415 1),Z5256,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1871,(R (R Z6910 u82 82) u104 104),Z1871,Z1871⟩,Z2966,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z5841 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2159,(R (R Z7265 u82 82) u104 104),Z2159,Z2159⟩,(R Z3228 u118 118),Z4440⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z6190 u82 82),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2352,(R Z7662 u92 92),Z2352,Z2352⟩,Z3495,Z4755⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5042 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1535 86),(R Z6746 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u120 Z2691 120),Z3868⟩,⟨⟨(R u90 Z502 90),Z5450,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1977,(R Z7091 u88 88),Z1977,Z1977⟩,(R u63 Z3036 63),Z4168⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5935,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2240,(R Z7315 u88 88),Z2240,Z2240⟩,(R u127 Z3260 127),Z4500⟩,⟨⟨Z1129,(R Z6246 u92 92),Z1129,Z1129⟩,⟨Z2390,(R (R Z7716 u104 104) u118 118),Z2390,Z2390⟩,Z3613,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4884 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1320 90),Z6447,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2501 u104 104),(R (R Z7801 u104 104) u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3690⟩,⟨⟨(R u15 Z309 15),Z5100,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u36 Z1771 36),(R Z6800 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u63 Z2824 63),Z3998⟩,⟨⟨(R u15 Z634 15),(R Z5633 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7161 u118 118),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3111,Z4236⟩,⟨⟨Z940,Z6031,Z940,Z940⟩,⟨(R u36 Z2262 36),(R (R Z7532 u88 88) u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3325,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4929 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1392 u92 92),Z6587,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2536 113),Z7839,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3758⟩,⟨⟨Z375,Z5214,Z375,Z375⟩,⟨(R u36 Z1827 36),Z6855,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u49 Z2920 49),Z4048⟩,⟨⟨Z715,Z5823,Z715,Z715⟩,⟨(R u34 Z2144 34),(R (R Z7207 u82 82) u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u127 Z3166 127),Z4350⟩,⟨⟨Z978,Z6146,Z978,Z978⟩,⟨Z2328,(R (R Z7559 u88 88) u118 118),Z2328,Z2328⟩,Z3452,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4989 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1496,Z6675,Z1496,Z1496⟩,(R u113 Z2624 113),Z3830⟩,⟨⟨(R u65 Z437 65),(R Z5296 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7004,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R Z2990 u26 26),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z5848 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2212,(R (R Z7274 u82 82) u104 104),Z2212,Z2212⟩,(R u63 Z3235 63),Z4454⟩,⟨⟨(R u86 Z1051 86),(R Z6203 u82 82),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2360,(R Z7677 u92 92),Z2360,Z2360⟩,Z3505,Z4764⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5049 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6752 u82 82) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2706 49),Z3876⟩,⟨⟨(R u15 Z519 15),Z5484,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1993,(R Z7113 u92 92),Z1993,Z1993⟩,(R u127 Z3056 127),Z4176⟩,⟨⟨(R u79 Z788 79),(R Z5962 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z2244 36),(R (R Z7404 u88 88) u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3265 63),(R Z4624 u106 106)⟩,⟨⟨(R Z1155 u31 31),Z6270,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3618,Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1188,Z6291,Z1188,Z1188⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7780 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3635⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5065,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u32 Z1624 32),(R Z6760 u82 82),(R u32 Z1624 32),(R u32 Z1624 32)⟩,(R u113 Z2744 113),Z3886⟩,⟨⟨(R u79 Z555 79),(R Z5490 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2016,Z7142,Z2016,Z2016⟩,Z3071,Z4194⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5996,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2251 36),(R (R Z7472 u104 104) u118 118),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 (R u32 Z3274 32) 63),Z4634⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4894,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6491 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z7821 u104 104) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3704⟩,⟨⟨(R u79 Z335 79),Z5170,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1813 u100 100),(R Z6820 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 (R u120 Z2841 120) 127),Z4020⟩,⟨⟨Z669,Z5648,Z669,Z669⟩,⟨(R Z2107 u33 33),Z7169,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u63 Z3127 63),Z4248⟩,⟨⟨Z960,Z6079,Z960,Z960⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z7541 u88 88),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3380,Z4688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4953 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,Z6599,Z1404,Z1404⟩,(R u49 Z2546 49),Z3763⟩,⟨⟨(R Z400 u88 88),Z5221,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u36 (R u34 Z1833 34) 36),(R Z6866 u104 104),(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,(R u113 Z2946 113),(R Z4061 u76 76)⟩,⟨⟨(R u15 Z732 15),Z5830,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 Z2150 34),(R (R Z7214 u82 82) u88 88),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3197,Z4362⟩,⟨⟨Z984,Z6166,Z984,Z984⟩,⟨Z2343,(R Z7638 u92 92),Z2343,Z2343⟩,Z3463,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5032 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u32 Z1504 32),Z6691,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2636 113),Z3854⟩,⟨⟨(R u65 Z449 65),Z5309,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1923,(R Z7052 u82 82),Z1923,Z1923⟩,(R u90 Z3009 90),Z4124⟩,⟨⟨(R u15 Z759 15),Z5858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2223,(R Z7282 u82 82),Z2223,Z2223⟩,(R u127 Z3248 127),Z4482⟩,⟨⟨Z1075,(R Z6218 u82 82),Z1075,Z1075⟩,⟨(R u102 Z2376 102),(R (R Z7683 u92 92) u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3539,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4876 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1259 u26 26),(R Z6378 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2475,Z7787,Z2475,Z2475⟩,Z3656⟩,⟨⟨(R u86 Z287 86),Z5071,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6767 u92 92),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z3976 u76 76)⟩,⟨⟨Z587,Z5499,Z587,Z587⟩,⟨(R Z2027 u104 104),Z7147,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3094,Z4206⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6011,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2255,(R Z7496 u88 88),Z2255,Z2255⟩,(R u127 (R u120 Z3295 120) 127),Z4646⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4900,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1344,Z6530,Z1344,Z1344⟩,⟨(R u113 Z2529 113),(R (R Z7825 u104 104) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3718⟩,⟨⟨(R u79 Z346 79),Z5178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u36 (R u34 Z1820 34) 36),(R Z6828 u92 92),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,(R u120 (R (R Z2906 u104 104) u118 118) 120),Z4030⟩,⟨⟨Z695,(R Z5688 u106 106),Z695,Z695⟩,⟨(R Z2130 u106 106),(R (R Z7176 u82 82) u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3152 127),Z4320⟩,⟨⟨Z969,(R Z6102 u82 82),Z969,Z969⟩,⟨Z2300,(R (R (R Z7550 u88 88) u104 104) u118 118),Z2300,Z2300⟩,Z3417,Z4696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4962 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,Z6655,Z1447,Z1447⟩,(R u49 Z2550 49),Z3774⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5245,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u36 Z1837 36),(R Z6876 u118 118),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u113 Z2958 113),(R Z4090 u76 76)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5837,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u34 Z2154 34),(R (R Z7258 u82 82) u104 104),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R Z3224 u118 118),Z4422⟩,⟨⟨Z1006,(R (R Z6178 u82 82) u88 88),Z1006,Z1006⟩,⟨Z2348,(R (R Z7658 u92 92) u118 118),Z2348,Z2348⟩,Z3488,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5037 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1532 90),Z6726,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u120 Z2684 120),Z3863⟩,⟨⟨Z472,Z5441,Z472,Z472⟩,⟨(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),(R (R Z7088 u88 88) u104 104),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118)⟩,(R u63 Z3025 63),Z4158⟩,⟨⟨(R u15 Z763 15),Z5868,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2236,(R (R Z7308 u88 88) u92 92),Z2236,Z2236⟩,(R u127 Z3253 127),Z4490⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z6230 u82 82),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 Z2383 102),Z7707,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3555,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1268 90),(R Z6398 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2479,(R Z7792 u118 118),Z2479,Z2479⟩,Z3683⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5094,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6794 u88 88) u92 92),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2806,Z3984⟩,⟨⟨Z618,(R Z5591 u106 106),Z618,Z618⟩,⟨(R u36 Z2037 36),(R Z7157 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3105,Z4230⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6020,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z2259 36),(R (R Z7507 u88 88) u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3318,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4917 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1388 u92 92),Z6579,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2533 113),Z7833,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3739⟩,⟨⟨Z369,Z5189,Z369,Z369⟩,⟨(R u36 Z1824 36),Z6850,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u120 (R (R Z2910 u88 88) u104 104) 120),Z4042⟩,⟨⟨Z711,(R Z5819 u106 106),Z711,Z711⟩,⟨(R u34 Z2138 34),(R (R Z7202 u82 82) u88 88),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u127 Z3163 127),(R Z4341 u106 106)⟩,⟨⟨Z973,(R Z6122 u92 92),Z973,Z973⟩,⟨Z2319,(R (R Z7555 u88 88) u118 118),Z2319,Z2319⟩,Z3434,Z4718⟩⟩,⟨⟨⟨Z141,(R (R Z4984 u76 76) u106 106),Z141,Z141⟩,⟨Z1490,(R Z6667 u118 118),Z1490,Z1490⟩,(R u113 Z2621 113),Z3816⟩,⟨⟨(R u1 Z424 1),Z5288,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1885,(R (R Z6952 u88 88) u104 104),Z1885,Z1885⟩,Z2976,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z5843 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2189,(R Z7267 u82 82),Z2189,Z2189⟩,(R Z3229 u118 118),(R Z4444 u106 106)⟩,⟨⟨Z1023,(R Z6198 u82 82),Z1023,Z1023⟩,⟨Z2354,(R (R Z7668 u92 92) u104 104),Z2354,Z2354⟩,Z3496,Z4756⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5043 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6747,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R Z2697 u100 100),Z3873⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5452,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1978,(R (R Z7093 u88 88) u118 118),Z1978,Z1978⟩,(R u63 Z3037 63),Z4170⟩,⟨⟨(R u15 Z767 15),Z5939,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2241,(R Z7338 u92 92),Z2241,Z2241⟩,(R u127 Z3261 127),Z4506⟩,⟨⟨Z1130,Z6250,Z1130,Z1130⟩,⟨(R Z2397 u106 106),(R Z7717 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3614,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4885 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1321 90),(R Z6470 u92 92),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2504 u104 104),(R Z7802 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3694⟩,⟨⟨(R u15 Z320 15),Z5101,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u36 Z1772 36),(R Z6801 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u63 Z2826 63),Z4000⟩,⟨⟨(R u79 Z647 79),(R Z5636 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2083,Z7162,Z2083,Z2083⟩,Z3114,Z4238⟩,⟨⟨Z941,(R Z6034 u82 82),Z941,Z941⟩,⟨Z2274,(R Z7533 u88 88),Z2274,Z2274⟩,Z3326,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4930 u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z6590,Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z7845,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3759⟩,⟨⟨Z377,(R Z5215 u106 106),Z377,Z377⟩,⟨(R u36 (R u34 Z1829 34) 36),(R Z6856 u104 104),(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,(R u49 Z2921 49),(R Z4050 u76 76)⟩,⟨⟨Z718,Z5824,Z718,Z718⟩,⟨(R u34 Z2145 34),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3177,Z4352⟩,⟨⟨Z979,Z6147,Z979,Z979⟩,⟨Z2329,(R Z7560 u88 88),Z2329,Z2329⟩,Z3456,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4990 u76 76),Z173,Z173⟩,⟨Z1497,Z6679,Z1497,Z1497⟩,(R u113 Z2632 113),Z3842⟩,⟨⟨(R u65 Z440 65),(R Z5297 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u102 Z1899 102),(R Z7017 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u90 Z2995 90),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z5849 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2214,(R (R Z7275 u82 82) u104 104),Z2214,Z2214⟩,(R u63 Z3239 63),Z4456⟩,⟨⟨(R u86 Z1052 86),(R Z6210 u82 82),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2361,(R Z7678 u92 92),Z2361,Z2361⟩,Z3517,Z4766⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5050 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6755 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2707 49),Z3879⟩,⟨⟨(R u15 Z530 15),Z5486,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1999,(R Z7117 u92 92),Z1999,Z1999⟩,(R u127 Z3057 127),Z4184⟩,⟨⟨(R u79 Z793 79),(R Z5963 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2245,(R Z7429 u92 92),Z2245,Z2245⟩,(R u63 Z3267 63),Z4626⟩,⟨⟨(R Z1177 u88 88),Z6274,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7776 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3619,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4845,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u32 Z1190 32),Z6347,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7781 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3637⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5066 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z6762 u82 82) u118 118),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u113 Z2745 113),(R Z3946 u106 106)⟩,⟨⟨(R u79 Z556 79),(R Z5492 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2019,(R Z7143 u118 118),Z2019,Z2019⟩,Z3087,Z4196⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6002 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2252,(R Z7473 u104 104),Z2252,Z2252⟩,(R u127 Z3291 127),Z4636⟩⟩,⟨⟨⟨Z35,Z4896,Z35,Z35⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6510,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2526 113),(R Z7822 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3710⟩,⟨⟨(R u79 Z341 79),(R Z5173 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1814 u100 100),(R (R Z6822 u92 92) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2846 127),(R Z4022 u106 106)⟩,⟨⟨Z671,(R Z5680 u106 106),Z671,Z671⟩,⟨Z2121,Z7171,Z2121,Z2121⟩,(R u63 Z3128 63),Z4250⟩,⟨⟨Z965,Z6091,Z965,Z965⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z7546 u88 88) u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3392,Z4690⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4954 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1411 32),Z6611,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u49 (R u34 Z2547 34) 49),Z3764⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5239,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R (R Z6867 u104 104) u118 118),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,(R u113 Z2947 113),(R Z4064 u76 76)⟩,⟨⟨(R u15 Z734 15),Z5831,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u34 Z2151 34),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z3200,Z4364⟩,⟨⟨Z985,Z6167,Z985,Z985⟩,⟨Z2344,(R (R Z7653 u92 92) u104 104),Z2344,Z2344⟩,Z3464,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5034 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1510,Z6698,Z1510,Z1510⟩,Z2647,Z3858⟩,⟨⟨(R u65 Z450 65),Z5312,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1959 102),(R Z7054 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z3012 u106 106),Z4130⟩,⟨⟨(R u15 Z760 15),Z5859,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2224,(R Z7283 u82 82),Z2224,Z2224⟩,(R u127 Z3249 127),Z4484⟩,⟨⟨(R u86 Z1110 86),(R Z6222 u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2377,Z7699,Z2377,Z2377⟩,Z3540,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1262 90),(R Z6383 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2476,Z7788,Z2476,Z2476⟩,Z3661⟩,⟨⟨(R u102 Z288 102),Z5072,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6770,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3978⟩,⟨⟨Z588,Z5504,Z588,Z588⟩,⟨(R Z2028 u104 104),Z7151,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3096,Z4208⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6012,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z2256 36),(R (R Z7503 u88 88) u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3296 127),Z4648⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4903,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1361,Z6571,Z1361,Z1361⟩,⟨(R u113 Z2530 113),(R (R Z7828 u104 104) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3719⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6830,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u120 (R (R Z2907 u88 88) u118 118) 120),Z4032⟩,⟨⟨Z702,Z5698,Z702,Z702⟩,⟨(R Z2131 u106 106),(R (R Z7181 u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3153 127),Z4322⟩,⟨⟨Z970,(R Z6103 u82 82),Z970,Z970⟩,⟨Z2313,(R (R Z7551 u88 88) u104 104),Z2313,Z2313⟩,Z3420,Z4702⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4964 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1470 u31 31),Z6658,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u49 (R u34 Z2551 34) 49),Z3810⟩,⟨⟨Z406,Z5246,Z406,Z406⟩,⟨(R u36 Z1838 36),(R Z6879 u118 118),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2961,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z5838 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2155,(R Z7260 u82 82),Z2155,Z2155⟩,(R Z3225 u118 118),Z4424⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z6182 u82 82),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2349,(R Z7659 u92 92),Z2349,Z2349⟩,Z3491,Z4751⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5038 u76 76) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1533 90),(R Z6731 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u120 Z2686 120),Z3864⟩,⟨⟨(R Z483 u26 26),Z5442,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7089 u88 88),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u63 Z3030 63),Z4160⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5883,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2237,(R (R Z7313 u88 88) u104 104),Z2237,Z2237⟩,(R u127 Z3254 127),Z4492⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6231 u82 82),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u102 Z2388 102),(R Z7713 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3572,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1271 90),(R Z6399 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2492,Z7793,Z2492,Z2492⟩,Z3684⟩,⟨⟨Z300,(R Z5095 u106 106),Z300,Z300⟩,⟨Z1765,(R Z6797 u88 88),Z1765,Z1765⟩,(R u63 Z2820 63),Z3990⟩,⟨⟨(R u15 Z621 15),Z5626,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2039,Z7158,Z2039,Z2039⟩,Z3108,Z4232⟩,⟨⟨Z917,(R Z6023 u118 118),Z917,Z917⟩,⟨(R u36 Z2260 36),(R (R Z7508 u88 88) u92 92),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3322,(R Z4658 u106 106)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4922 u76 76),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1389 u92 92),Z6583,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2534 113),Z7836,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3745⟩,⟨⟨Z372,Z5209,Z372,Z372⟩,⟨(R u36 Z1825 36),Z6851,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),Z4044⟩,⟨⟨Z713,(R Z5821 u106 106),Z713,Z713⟩,⟨(R u34 Z2141 34),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u127 Z3164 127),(R Z4344 u106 106)⟩,⟨⟨Z975,Z6126,Z975,Z975⟩,⟨Z2326,(R Z7556 u88 88),Z2326,Z2326⟩,Z3437,Z4720⟩⟩,⟨⟨⟨Z158,(R Z4986 u76 76),Z158,Z158⟩,⟨Z1494,Z6670,Z1494,Z1494⟩,(R u113 Z2622 113),Z3817⟩,⟨⟨(R u1 Z426 1),Z5290,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6954 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2977,(R Z4102 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5845 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2205,(R (R Z7272 u82 82) u104 104),Z2205,Z2205⟩,(R u63 Z3233 63),Z4448⟩,⟨⟨(R Z1046 u22 22),(R Z6199 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2355,(R (R Z7670 u92 92) u104 104),Z2355,Z2355⟩,Z3498,Z4760⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5045 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6748 u82 82),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,Z2700,Z3874⟩,⟨⟨Z512,Z5453,Z512,Z512⟩,⟨Z1980,(R Z7094 u88 88),Z1980,Z1980⟩,(R u127 Z3050 127),Z4172⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5943,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2242,(R Z7378 u104 104),Z2242,Z2242⟩,(R u127 Z3263 127),Z4510⟩,⟨⟨(R Z1150 u31 31),Z6258,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2401,(R Z7769 u104 104),Z2401,Z2401⟩,Z3615,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4887 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1324 90),(R Z6479 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2505 u104 104),Z7803,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3697⟩,⟨⟨(R u79 Z328 79),Z5166,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1808,(R Z6802 u88 88),Z1808,Z1808⟩,(R u127 (R u120 Z2834 120) 127),Z4002⟩,⟨⟨(R u79 Z648 79),(R Z5637 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2084,Z7163,Z2084,Z2084⟩,(R Z3119 u92 92),Z4240⟩,⟨⟨Z948,(R Z6035 u82 82),Z948,Z948⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7534 u88 88),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3372,Z4676⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4933 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1399 32),Z6591,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u113 Z2538 113),Z3760⟩,⟨⟨Z378,Z5216,Z378,Z378⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z6863 u104 104),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,(R u49 Z2932 49),(R Z4052 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5826,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2146,(R (R Z7210 u82 82) u88 88),Z2146,Z2146⟩,Z3194,Z4354⟩,⟨⟨Z981,Z6151,Z981,Z981⟩,⟨Z2338,(R (R Z7562 u88 88) u118 118),Z2338,Z2338⟩,Z3458,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5029 u76 76) u106 106),Z179,Z179⟩,⟨Z1499,Z6680,Z1499,Z1499⟩,(R u113 Z2633 113),Z3845⟩,⟨⟨(R u65 Z441 65),Z5303,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u102 Z1900 102),(R (R Z7039 u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u90 Z2998 90),(R Z4118 u76 76)⟩,⟨⟨(R u79 Z751 79),Z5853,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2217,(R (R (R Z7276 u82 82) u104 104) u118 118),Z2217,Z2217⟩,(R u63 Z3241 63),Z4464⟩,⟨⟨(R u86 Z1053 86),(R Z6211 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2364,(R Z7679 u92 92),Z2364,Z2364⟩,Z3524,Z4767⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5052 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6757 u82 82) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2719 49),Z3880⟩,⟨⟨(R u15 Z531 15),Z5487,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2001,(R Z7138 u104 104),Z2001,Z2001⟩,(R u127 Z3061 127),Z4186⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5966,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2246,(R Z7461 u104 104),Z2246,Z2246⟩,(R u63 (R u32 Z3268 32) 63),Z4628⟩,⟨⟨(R Z1179 u88 88),Z6278,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7777 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3620,(R Z4831 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17911 ok17911)
