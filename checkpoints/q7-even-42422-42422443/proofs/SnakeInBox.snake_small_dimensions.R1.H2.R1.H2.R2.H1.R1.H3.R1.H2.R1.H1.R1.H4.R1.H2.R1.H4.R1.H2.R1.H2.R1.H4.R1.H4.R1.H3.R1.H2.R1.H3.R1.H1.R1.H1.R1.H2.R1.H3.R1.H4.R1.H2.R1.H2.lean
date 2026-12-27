import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s21066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116971880478785552) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 9298276005921082507318) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 65426781003847) (lf 8707610877302113878028) (lf 65426781003847) (lf 65426781003847)) (lf 141304224719069)) (node (node (lf 11476770955) (lf 102260219002904) (lf 11476770955) (lf 11476770955)) (node (lf 16443154611) (lf 1135039055815114830) (lf 16443154611) (lf 16443154611)) (node (lf 68725718556701) (lf 7969759141945038684196) (lf 68725718556701) (lf 68725718556701)) (lf 3522845)) (node (node (lf 46730922074117) (lf 918820091125661724) (lf 46730922074117) (lf 46730922074117)) (node (lf 532543) (lf 122606553202724) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 1062960569982451786) (lf 16040943819) (lf 16040943819)) (lf 3309923)) (node (node (lf 1319055) (lf 1117024657037197356) (lf 1319055) (lf 1319055)) (node (lf 6241755211) (lf 8117233999950018412552) (lf 6241755211) (lf 6241755211)) (lf 136905641320629) (lf 702640708586242064))) (node (node (node (lf 1089541) (lf 837755296490422296) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 963875879145603136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120901719) (lf 8707854071681992327180) (lf 8120901719) (lf 8120901719)) (lf 2056431)) (node (node (lf 86321394720907) (lf 1080973869248479256) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653868811560468630) (lf 9298276025712291807322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 8117477209723059650596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 14429642899) (lf 8855419025868775440412) (lf 14429642899) (lf 14429642899)) (node (lf 15369576581) (lf 1004413779524010034) (lf 15369576581) (lf 15369576581)) (lf 139104396091621) (lf 3449251)) (node (node (lf 2214797329) (lf 819754093865517108) (lf 2214797329) (lf 2214797329)) (node (lf 15906611405) (lf 7748380183268449107976) (lf 15906611405) (lf 15906611405)) (lf 16712130775) (lf 8043483056850111528976))) (node (node (node (lf 1351813) (lf 117653515894808) (lf 1351813) (lf 1351813)) (node (lf 16174817425) (lf 1135017065582280776) (lf 16174817425) (lf 16174817425)) (node (lf 16644776136) (lf 8117333085738890510356) (lf 16644776136) (lf 16644776136)) (lf 17249050873)) (node (node (lf 9731956871) (lf 117653516222488) (lf 9731956871) (lf 9731956871)) (node (lf 8120606745) (lf 1004392886252634124) (lf 8120606745) (lf 8120606745)) (node (lf 7852630117) (lf 1062939679261524004) (lf 7852630117) (lf 7852630117)) (lf 3227975)) (node (node (lf 12550643867) (lf 102260219002924) (lf 12550643867) (lf 12550643867)) (node (lf 117661167575174) (lf 1099000918181838922) (lf 117661167575174) (lf 117661167575174)) (lf 16040943791) (lf 981874338628845584)) (node (node (lf 1351717) (lf 8855355988668131672116) (lf 1351717) (lf 1351717)) (node (lf 925773) (lf 9002920909869565952008) (lf 925773) (lf 925773)) (lf 140754200477940) (lf 7527082309176361648144))) (node (node (node (lf 4899086345) (lf 98961281417240) (lf 4899086345) (lf 4899086345)) (node (lf 8929043885775664726162) (lf 1117004865827668044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029609626) (lf 9002983966861419020308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449)) (node (node (lf 5570207763) (lf 85767141818396) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1004418175557320724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 8707836073776157229098) (lf 16577781927) (lf 16577781927)) (lf 3424597)) (node (node (lf 10537361557) (lf 1080976068271767596) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (lf 16443662515) (lf 819754099167117364)) (node (node (lf 1035927981061849222) (lf 9298276004821570879540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133055269986450) (lf 7969660049559096819724) (lf 133055269986450) (lf 133055269986450)) (lf 16846315707) (lf 9298023783451228373008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943082922999824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 9150666026733141884986) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415315) (lf 765688909446594572) (lf 135804250415315) (lf 135804250415315)) (lf 16980549853)) (node (node (lf 13624369291) (lf 900825483422728216) (lf 13624369291) (lf 13624369291)) (node (lf 16443154597) (lf 1117010363385823316) (lf 16443154597) (lf 16443154597)) (node (lf 139103053652125) (lf 7969795170742057713700) (lf 139103053652125) (lf 139103053652125)) (lf 3227941)) (node (node (lf 83418980840614172431630340) (lf 8855355975473992138780) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 1004400584578973734) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 9003002015344788996178) (lf 15772246187) (lf 15772246187)) (lf 3260781)) (node (node (lf 1269903) (lf 9150395804158429397038) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 6125057697579801018376) (lf 51132458688525) (lf 51132458688525)) (lf 136905641205941) (lf 79170071887888))) (node (node (node (lf 1409392645) (lf 981870486713761816) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1135012667535818816) (lf 11745452199) (lf 11745452199)) (node (lf 5973385289) (lf 6125057704176870785044) (lf 5973385289) (lf 5973385289)) (lf 2023615)) (node (node (lf 112709673787525) (lf 112155823800344) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120623157) (lf 1004384089891045384) (lf 8120623157) (lf 8120623157)) (node (lf 1876131) (lf 7969939285930133831716) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 95663149137964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358017413252) (lf 1004413780866187334) (lf 125358017413252) (lf 125358017413252)) (lf 9298240007368016167116) (lf 3391869)) (node (node (lf 10805813393) (lf 9150422829054728552500) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097464460) (lf 7305676339897124077576) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577781975) (lf 837748699420786704))) (node (node (node (lf 9597689991) (lf 138546786959384) (lf 9597689991) (lf 9597689991)) (node (lf 131954281660560) (lf 8855401035659521736776) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278171) (lf 891794097059708948) (lf 51133398278171) (lf 51133398278171)) (lf 17249018049)) (node (node (lf 1187857) (lf 138546787287064) (lf 1187857) (lf 1187857)) (node (lf 991257) (lf 1004418175020449804) (lf 991257) (lf 991257)) (node (lf 1941733) (lf 8707628905994274553894) (lf 1941733) (lf 1941733)) (lf 3162443)) (node (node (lf 12550627467) (lf 981890277923356716) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1062972121699680338) (lf 1646665) (lf 1646665)) (lf 7584194665) (lf 10939105304)) (node (node (lf 125356406513826) (lf 1080962874132250676) (lf 125356406513826) (lf 125356406513826)) (node (lf 925713) (lf 9002956938666584981512) (lf 925713) (lf 925713)) (lf 140754200461528) (lf 8043591143241168617488))) (node (node (node (lf 110510650499205) (lf 1080962874132037656) (lf 110510650499205) (lf 110510650499205)) (node (lf 3557187621) (lf 8855419052257054507084) (lf 3557187621) (lf 3557187621)) (node (lf 6241869901) (lf 1098959680724336660) (lf 6241869901) (lf 6241869901)) (lf 3326221)) (node (node (lf 12013707411) (lf 1134992876326191132) (lf 12013707411) (lf 12013707411)) (node (lf 12550840477) (lf 1062972117538930708) (lf 12550840477) (lf 12550840477)) (node (lf 8121098345) (lf 1062942977796407338) (lf 8121098345) (lf 8121098345)) (lf 3490139)) (node (node (lf 10805813389) (lf 131948912164908) (lf 10805813389) (lf 10805813389)) (node (lf 99740291233317385855918146) (lf 7305541231908302716936) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16846315699) (lf 963872585778118714)) (node (node (lf 7046750245) (lf 864791189650931766) (lf 7046750245) (lf 7046750245)) (node (lf 64327403610195) (lf 6567779557548658819084) (lf 64327403610195) (lf 64327403610195)) (lf 9298289549712696230074) (lf 8855337954478412857360)))) (node (node (node (node (lf 1335429) (lf 8855419019271705673744) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 918839882334961728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191327264458147414166) (lf 8707754992490189996044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056887)) (node (node (lf 24740152582155) (lf 963875879145439256) (lf 24740152582155) (lf 24740152582155)) (node (lf 1499191) (lf 1135026961187029076) (lf 1499191) (lf 1499191)) (node (lf 1135028616763637916) (lf 7453376408669798318116) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3424553)) (node (node (lf 98966516703378) (lf 981870486714171420) (lf 98966516703378) (lf 98966516703378)) (node (lf 1441222253865320480) (lf 1004423674323501094) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930605) (lf 990910672257384536) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)) (node (node (lf 1826967) (lf 918829986730311726) (lf 1826967) (lf 1826967)) (node (lf 7315496973) (lf 7453223270889304653832) (lf 7315496973) (lf 7315496973)) (lf 1135043461982863540) (lf 1080943082922508304))) (node (node (node (lf 10000343173) (lf 95660598984728) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 918844280784126024) (lf 16040452263) (lf 16040452263)) (node (lf 8120901705) (lf 7748371182666264117268) (lf 8120901705) (lf 8120901705)) (lf 8658067577)) (node (node (lf 918813498284261508) (lf 1117004865827602456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 450585) (lf 1004413776705437704) (lf 450585) (lf 450585)) (node (lf 1990891) (lf 9002956954059747770404) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 5972893705) (lf 1080962874132037676) (lf 5972893705) (lf 5972893705)) (node (lf 47833655336967) (lf 122608834904134) (lf 47833655336967) (lf 47833655336967)) (lf 1135037413930598604) (lf 3383707)) (node (node (lf 303139) (lf 8855301945472603127860) (lf 303139) (lf 303139)) (node (lf 647245) (lf 9002812823478508863496) (lf 647245) (lf 647245)) (lf 8121147497) (lf 1080943082922672144))) (node (node (node (lf 11208351879) (lf 963865983540641816) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 112155823816780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 7969939277134040809492) (lf 121510733439131) (lf 121510733439131)) (lf 3187075)) (node (node (lf 9731956873) (lf 1135024762163740696) (lf 9731956873) (lf 9731956873)) (node (lf 12550824107) (lf 1062972117002059788) (lf 12550824107) (lf 12550824107)) (node (lf 1876133) (lf 8707836071577133973542) (lf 1876133) (lf 1876133)) (lf 3342667)) (node (node (lf 1286173) (lf 918844280247222316) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1062972122102333528) (lf 48933166964745) (lf 48933166964745)) (lf 140753663541484) (lf 102265520603160)) (node (node (lf 1368103) (lf 1080962874132299828) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 9002983960264349253640) (lf 63228026216531) (lf 63228026216531)) (lf 8389615675) (lf 837748700763078672))) (node (node (node (lf 109960827576454) (lf 900819985864507416) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 119852807913550) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 7969741127546529169444) (lf 68725718605853) (lf 68725718605853)) (lf 3277077)) (node (node (lf 12013756563) (lf 9150395794262824747036) (lf 12013756563) (lf 12013756563)) (node (lf 16980123829) (lf 1004396186398179364) (lf 16980123829) (lf 16980123829)) (node (lf 1925227) (lf 1062947375842918450) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 14832345229) (lf 119852807913516) (lf 14832345229) (lf 14832345229)) (node (lf 120410282221707) (lf 630578721601978376) (lf 120410282221707) (lf 120410282221707)) (lf 68727329415253) (lf 112161125417036)) (node (node (lf 303113) (lf 900819986267308086) (lf 303113) (lf 303113)) (node (lf 64327135158293) (lf 7969732107153134878732) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227619420) (lf 8043699229632225706000)))) (node (node (node (node (lf 1204363) (lf 9298275985030361579536) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 105558754050112) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 945832894541742092) (lf 1777753) (lf 1777753)) (lf 2105583)) (node (node (lf 42334217805837) (lf 1135012667535654936) (lf 42334217805837) (lf 42334217805837)) (node (lf 855784546461073558) (lf 9150566962934502342742) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761945) (lf 891802893152731172) (lf 761945) (lf 761945)) (lf 3522861)) (node (node (lf 1237015) (lf 1080949679992766492) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1004421475568648234) (lf 614467) (lf 614467)) (node (lf 110016824868412175078228012) (lf 9003074078436385194076) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539313)) (node (node (lf 2214830105) (lf 1135002771931168814) (lf 2214830105) (lf 2214830105)) (node (lf 13758980237) (lf 738665112659066888) (lf 13758980237) (lf 13758980237)) (lf 8121147479) (lf 6641530507245635469328))) (node (node (node (lf 11074117765) (lf 105557411594264) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 963880277192065096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564376776) (lf 8707601874500905631764) (lf 14564376776) (lf 14564376776)) (lf 8658034801)) (node (node (lf 1171471) (lf 119852807864344) (lf 1171471) (lf 1171471)) (node (lf 4362510361) (lf 122604674154504) (lf 4362510361) (lf 4362510361)) (node (lf 1876069) (lf 9002983975657512042532) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 3959644179) (lf 100060793061420) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 1004421477716131914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449731119) (lf 864780748316999696)) (node (node (lf 1351843) (lf 9150485879449511854132) (lf 1351843) (lf 1351843)) (node (lf 925775) (lf 8707754990291166740488) (lf 925775) (lf 925775)) (lf 8121032793) (lf 783705505234534416))) (node (node (node (lf 13356032135) (lf 837768490630152216) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 1135019264605536332) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407790235) (lf 9002956945263654748180) (lf 138003407790235) (lf 138003407790235)) (lf 3285391)) (node (node (lf 10805715081) (lf 1117024657037197336) (lf 10805715081) (lf 10805715081)) (node (lf 16845856939) (lf 1004396185324437524) (lf 16845856939) (lf 16845856939)) (node (lf 6912794663) (lf 891806191687614506) (lf 6912794663) (lf 6912794663)) (lf 3227987)) (node (node (lf 10478164982626875818004) (lf 1117002666804314156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490512009) (lf 1099000919389798492) (lf 13490512009) (lf 13490512009)) (lf 7718199347) (lf 100066497314860)) (node (node (lf 127005875298439) (lf 8855419039062914973748) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605361377491) (lf 1062924286098735112) (lf 133605361377491) (lf 133605361377491)) (lf 16980599019) (lf 864770298527350800))) (node (node (node (lf 5033271307) (lf 963870381587218456) (lf 5033271307) (lf 5033271307)) (node (lf 7852171285) (lf 1080981565829988430) (lf 7852171285) (lf 7852171285)) (node (lf 8389369933) (lf 9002758795676143108132) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 1220629) (lf 8043645193033766928412) (lf 1220629) (lf 1220629)) (node (lf 138551351525556) (lf 1004418176631062564) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040960235) (lf 1062958370959196230) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 516111) (lf 1080981565829988396) (lf 516111) (lf 516111)) (node (lf 128656552321162) (lf 6124985639985762959368) (lf 128656552321162) (lf 128656552321162)) (lf 68727329169461) (lf 131948912164899)) (node (node (lf 1333122666856742920) (lf 1080963973643878454) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 64327672045589) (lf 9002749775282748817420) (lf 64327672045589) (lf 64327672045589)) (lf 139105067245789) (lf 79170474983440))))) (node (node (node (node (node (lf 90117) (lf 1134986279256702992) (lf 90117) (lf 90117)) (node (lf 102816082649227) (lf 918836584202731578) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834326425623) (lf 7305676342096147333132) (lf 47834326425623) (lf 47834326425623)) (lf 17249050869)) (node (node (lf 13624254603) (lf 963872580610506776) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 1135043453861691470) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103053766861) (lf 8117333094534983532580) (lf 139103053766861) (lf 139103053766861)) (lf 3490079)) (node (node (lf 46732801155093) (lf 918820091528314908) (lf 46732801155093) (lf 46732801155093)) (node (lf 516155) (lf 1062972118612672548) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 9003074068540780544074) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 1564833) (lf 1135039055815114796) (lf 1564833) (lf 1564833)) (node (lf 7315497035) (lf 666607518621007880) (lf 7315497035) (lf 7315497035)) (lf 139104664576181) (lf 810727101253746704))) (node (node (node (lf 872488965) (lf 864776894657298456) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 981890277923520576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5973401625) (lf 9003001976861882023948) (lf 5973401625) (lf 5973401625)) (lf 2056415)) (node (node (lf 112709673787531) (lf 1117002666804314136) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362526773) (lf 9298276037806919712880) (lf 4362526773) (lf 4362526773)) (node (lf 1892581) (lf 909817291662245924) (lf 1892581) (lf 1892581)) (lf 3522863)) (node (node (lf 12282159239) (lf 9298140883638609985564) (lf 12282159239) (lf 12282159239)) (node (lf 15369609349) (lf 1004423675128807474) (lf 15369609349) (lf 15369609349)) (lf 132507057823949) (lf 3187075)) (node (node (lf 270361) (lf 7896026217641687826484) (lf 270361) (lf 270361)) (node (lf 14832738445) (lf 7969741112153366380552) (lf 14832738445) (lf 14832738445)) (lf 16712130743) (lf 8855139796094808195088))) (node (node (node (lf 2617319431) (lf 119852807585816) (lf 2617319431) (lf 2617319431)) (node (lf 12886327440) (lf 963880277192114248) (lf 12886327440) (lf 12886327440)) (node (lf 1794139) (lf 765693307493105684) (lf 1794139) (lf 1794139)) (lf 17249050865)) (node (node (lf 11745239183) (lf 119852807913496) (lf 11745239183) (lf 11745239183)) (node (lf 532505) (lf 1004393985764278284) (lf 532505) (lf 532505)) (node (lf 7315693605) (lf 1098968476817358884) (lf 7315693605) (lf 7315693605)) (lf 3260743)) (node (node (lf 14698127515) (lf 1080966172666970156) (lf 14698127515) (lf 14698127515)) (node (lf 126457260597382) (lf 1004421478253002834) (lf 126457260597382) (lf 126457260597382)) (lf 16040911023) (lf 1080953530431176720)) (node (node (lf 3557138469) (lf 9150503893848021368884) (lf 3557138469) (lf 3557138469)) (node (lf 630801) (lf 8117513223126915891208) (lf 630801) (lf 630801)) (lf 1153058410315284696) (lf 810727102998806544))) (node (node (node (lf 4899151881) (lf 98961684070424) (lf 4899151881) (lf 4899151881)) (node (lf 8929061900174174208146) (lf 1135019264605585484) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956382669815962) (lf 990873288862040084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 5570453523) (lf 85767544471580) (lf 5570453523) (lf 5570453523)) (node (lf 12953542837) (lf 1004421474092253204) (lf 12953542837) (lf 12953542837)) (node (lf 15503777959) (lf 990885383489945642) (lf 15503777959) (lf 15503777959)) (lf 3408215)) (node (node (lf 10537361549) (lf 5637783596) (lf 10537361549) (lf 10537361549)) (node (lf 50033081294923) (lf 6051162634893771505672) (lf 50033081294923) (lf 50033081294923)) (lf 16577880275) (lf 1116991671687872547)) (node (node (lf 8486322024707295297670) (lf 7379562420672666271798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133055538421906) (lf 8117234002149041668108) (lf 133055538421906) (lf 133055538421906)) (lf 16846250203) (lf 7527172381168909221904)))) (node (node (node (node (lf 1106053) (lf 1116971880478834704) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 900825483825446976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311441748119) (lf 801717706465624076) (lf 119311441748119) (lf 119311441748119)) (lf 16980484317)) (node (node (lf 13624500363) (lf 918839882200645656) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 1135024762163740756) (lf 16443154581) (lf 16443154581)) (node (lf 138553297944780) (lf 8117369123332002562084) (lf 138553297944780) (lf 138553297944780)) (lf 3260709)) (node (node (lf 83418980840616371454885892) (lf 9298077833243826683932) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 1004413778718703654) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 1062964968028962898) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)) (node (node (lf 1564827) (lf 837765193840148526) (lf 1564827) (lf 1564827)) (node (lf 59928551710733) (lf 6272631650169745866760) (lf 59928551710733) (lf 59928551710733)) (lf 139104664461493) (lf 79170474541072))) (node (node (node (lf 2483134469) (lf 1080949679992307736) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 9150666030031676768320) (lf 11745452175) (lf 11745452175)) (node (lf 8120901717) (lf 6567779561946705330196) (lf 8120901717) (lf 8120901717)) (lf 1958111)) (node (node (lf 112710479126669) (lf 963882476215304216) (lf 112710479126669) (lf 112710479126669)) (node (lf 532535) (lf 1004392885984198664) (lf 532535) (lf 532535)) (node (lf 1925351) (lf 8117513238520078680100) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 1677893641) (lf 864790088797028396) (lf 1677893641) (lf 1677893641)) (node (lf 15302459524) (lf 1004418178912763974) (lf 15302459524) (lf 15302459524)) (lf 1135039063399416036) (lf 3416479)) (node (node (lf 12953329821) (lf 7379562419573154644020) (lf 12953329821) (lf 12953329821)) (node (lf 5302214727) (lf 7748398197666958622728) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 900799095143497744))) (node (node (node (lf 10134560903) (lf 810743593928343576) (lf 10134560903) (lf 10134560903)) (node (lf 16107700368) (lf 9150548940839411433544) (lf 16107700368) (lf 16107700368)) (node (lf 12765696388745191374874) (lf 7969903248337021779988) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17248952513)) (node (node (lf 1140957193) (lf 981902372551442456) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1004421473555382284) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 909818391173873702) (lf 15906676901) (lf 15906676901)) (lf 3195211)) (node (node (lf 14698111115) (lf 1080969471201902636) (lf 14698111115) (lf 14698111115)) (node (lf 7047028807) (lf 1099000918718709842) (lf 7047028807) (lf 7047028807)) (lf 13577380161132323242088) (lf 95668450738200)) (node (node (lf 125355399856260) (lf 1116991671688085556) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716463577138528272) (lf 8117540244724680163336) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 2056315) (lf 8855247882485865283600))) (node (node (node (lf 79174032212100) (lf 1116991671687872536) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187605) (lf 9298140910026889052236) (lf 3557187605) (lf 3557187605)) (node (lf 8389369947) (lf 6272640672762163413028) (lf 8389369947) (lf 8389369947)) (lf 3457297)) (node (node (lf 14161191059) (lf 783712102706954268) (lf 14161191059) (lf 14161191059)) (node (lf 16980074677) (lf 1099000914557960212) (lf 16980074677) (lf 16980074677)) (node (lf 7584161865) (lf 1098971775352242218) (lf 7584161865) (lf 7584161865)) (lf 3539291)) (node (node (lf 10537312397) (lf 136347495546924) (lf 10537312397) (lf 10537312397)) (node (lf 99739700883462732043010058) (lf 7453115184498247565320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16309182643) (lf 1116994973108994106)) (node (node (lf 319497) (lf 8855301946572114755638) (lf 319497) (lf 319497)) (node (lf 48933972369429) (lf 7305649320498383061004) (lf 48933972369429) (lf 48933972369429)) (lf 2072701) (lf 9298059812248247402512)))) (node (node (node (node (lf 1138823) (lf 9298140877041540218896) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 918839882737614912) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 7969903243938975268876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093889000144529899582)) (node (node (lf 24740152582149) (lf 981890277923356696) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617327796375) (lf 1117024657037197396) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297830044) (lf 7748524313849688014884) (lf 138553297830044) (lf 138553297830044)) (lf 3162411)) (node (node (lf 98966046916740) (lf 1080949679992717340) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581217) (lf 105014501376038) (lf 1581217) (lf 1581217)) (node (lf 68726792233005) (lf 9003002018643323879512) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 1564815) (lf 95663149400110) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 7748371176069194350600) (lf 59929625468941) (lf 59929625468941)) (lf 1117027414004498612) (lf 1116971880478343184))) (node (node (node (lf 11074084997) (lf 98959536521240) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 8855355999663247949896) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973286937) (lf 7969732111551181389844) (lf 5973286937) (lf 5973286937)) (lf 8658067569)) (node (node (lf 918820095555379338) (lf 1135019264605519896) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 991287) (lf 1004418174752014344) (lf 991287) (lf 991287)) (node (lf 1925283) (lf 8117540260117842952228) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 84628054144109948558278664) (lf 1116991671687872556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 47834057990151) (lf 1062972120894373958) (lf 47834057990151) (lf 47834057990151)) (lf 1135039063399366860) (lf 3506559)) (node (node (lf 319523) (lf 9150449850652492824628) (lf 319523) (lf 319523)) (node (lf 7583948877) (lf 7748524298456525225992) (lf 7583948877) (lf 7583948877)) (lf 66528306077785) (lf 1116971880478507024))) (node (node (node (lf 13355835527) (lf 1080959575597105176) (lf 13355835527) (lf 13355835527)) (node (lf 102816619602099) (lf 963882476215320652) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139035) (lf 8117513229723985657876) (lf 138003542139035) (lf 138003542139035)) (lf 3195139)) (node (node (lf 88520417976457) (lf 1080983764853276696) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824091) (lf 1099000914021089292) (lf 12550824091) (lf 12550824091)) (node (lf 7047274567) (lf 990883184466690086) (lf 7047274567) (lf 7047274567)) (lf 3211601)) (node (node (lf 15944730714125) (lf 109956397858860) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 1099000919121363032) (lf 57729259986953) (lf 57729259986953)) (lf 1990771) (lf 105564055535640)) (node (node (lf 3154436103) (lf 1116991671688134708) (lf 3154436103) (lf 3154436103)) (node (lf 50033618214931) (lf 990866691792273416) (lf 50033618214931) (lf 50033618214931)) (lf 8255266907) (lf 8855274904083629555728))) (node (node (node (lf 109960827576452) (lf 918834384642424856) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412501) (lf 131948912214094) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820749) (lf 8117315080136474017828) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 14161240211) (lf 8855274910680699322396) (lf 14161240211) (lf 14161240211)) (node (lf 16980123805) (lf 1004400584444756004) (lf 16980123805) (lf 16980123805)) (node (lf 7315742795) (lf 1098976173398753330) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 8117288054694580748428) (lf 131948912214060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206375243915) (lf 8707493781512778776584) (lf 129206375243915) (lf 129206375243915)) (lf 68727597867093) (lf 112155823800355)) (node (node (lf 860197) (lf 8855337975369133785142) (lf 860197) (lf 860197)) (node (lf 64327672078421) (lf 8117306059743079727116) (lf 64327672078421) (lf 64327672078421)) (lf 14020102025499227553884) (lf 8855355968876922372112)))) (node (node (node (node (lf 1335435) (lf 85764859985944) (lf 1335435) (lf 1335435)) (node (lf 1351139264859291684) (lf 1080969471202017344) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5973401685) (lf 972854492306014220) (lf 5973401685) (lf 5973401685)) (lf 2105567)) (node (node (lf 81000833945388945089052676) (lf 109956397858840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974220161190) (lf 9150666042126304673878) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1056861) (lf 8707755005684329529380) (lf 1056861) (lf 1056861)) (lf 3359023)) (node (node (lf 3691192343) (lf 1116978477548601372) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 1004423674591936554) (lf 680003) (lf 680003)) (node (lf 139104396091627) (lf 1099008059235991656) (lf 139104396091627) (lf 139104396091627)) (lf 3178869)) (node (node (lf 2214830097) (lf 9150666020136072118318) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629963) (lf 8707601867903835865096) (lf 130306960629963) (lf 130306960629963)) (lf 7986667575) (lf 7526974222785304559632))) (node (node (node (lf 1155205) (lf 109955994976280) (lf 1155205) (lf 1155205)) (node (lf 12953444497) (lf 981894675969982536) (lf 12953444497) (lf 12953444497)) (node (lf 16644776150) (lf 9002749779680795328532) (lf 16644776150) (lf 16644776150)) (lf 1056881)) (node (node (lf 3154255887) (lf 131948912164888) (lf 3154255887) (lf 3154255887)) (node (lf 8120705077) (lf 1062972116733624328) (lf 8120705077) (lf 8120705077)) (node (lf 7315726437) (lf 990882084955062308) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 6107389979) (lf 100061195714604) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 1004423676739420234) (lf 127008023060679) (lf 127008023060679)) (lf 16175194347) (lf 918823943845543952)) (node (node (lf 1368227) (lf 918833285265195060) (lf 1368227) (lf 1368227)) (node (lf 647185) (lf 9002902895471056437256) (lf 647185) (lf 647185)) (lf 136905775554777) (lf 783705505637187600))) (node (node (node (lf 1122313) (lf 864790088797028376) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 963882476215369804) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 8117540251321749930004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 720655664502898824) (lf 1135039055815114776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16845856923) (lf 1004400583371014164) (lf 16845856923) (lf 16845856923)) (node (lf 16040911047) (lf 8707755008982864412714) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 10478164982626875817996) (lf 112155421147180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502125705) (lf 129757338239080) (lf 119310502125705) (lf 119310502125705)) (lf 16577896691) (lf 136350381572140)) (node (node (lf 819750800901554310) (lf 9150566944242804670516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 1098953083654569992) (lf 120410953375891) (lf 120410953375891)) (lf 16980599003) (lf 864770298930003984))) (node (node (node (lf 5033517067) (lf 1080963973643681816) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 1080983764853276750) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241755165) (lf 7305676355290286866468) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 46730922074131) (lf 900805692616146972) (lf 46730922074131) (lf 46730922074131)) (node (lf 138551351525532) (lf 1004421475165995044) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846266603) (lf 1098987168515031110) (lf 16846266603) (lf 16846266603)) (lf 3162467)) (node (node (lf 10551816850932691550222) (lf 1080983764853276716) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1053962173263995018) (lf 6272559592575707807752) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 112434528969722038816768052) (lf 131952334995534)) (node (node (lf 1400875) (lf 1116992771199713334) (lf 1400875) (lf 1400875)) (node (lf 12544308438262711230546) (lf 6272640659568023879692) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16980599029) (lf 963849490866487312))))) (node (node (node (node (node (lf 548869) (lf 963849490866536464) (lf 548869) (lf 548869)) (node (lf 129205167055019) (lf 102260219166778) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104419557713788950) (lf 7969759128750899150860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249050861)) (node (node (lf 11476787339) (lf 1080966172666970136) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 981902372551442516) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510733389981) (lf 765702103586127908) (lf 121510733389981) (lf 121510733389981)) (lf 3522847)) (node (node (lf 46732801187861) (lf 7896125283639350624284) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 1099000915631702052) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 8117540285406610391122) (lf 16846250187) (lf 16846250187)) (lf 3178861)) (node (node (lf 1826977) (lf 1135043453861691436) (lf 1826977) (lf 1826977)) (node (lf 5167996941) (lf 8707529810309797806088) (lf 5167996941) (lf 5167996941)) (lf 139104933028069) (lf 864770297587499024))) (node (node (node (lf 1409359877) (lf 85767141687320) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 1080969471202066496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106505241) (lf 1062926485121990668) (lf 48934106505241) (lf 48934106505241)) (lf 2023663)) (node (node (lf 112710479093899) (lf 1135017065582231576) (lf 112710479093899) (lf 112710479093899)) (node (lf 450613) (lf 122609103093823) (lf 450613) (lf 450613)) (node (lf 1925349) (lf 8707773020082839044132) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 14429642887) (lf 9150666010240467468316) (lf 14429642887) (lf 14429642887)) (node (lf 15302492360) (lf 122607492726834) (lf 15302492360) (lf 15302492360)) (lf 139104396091597) (lf 3219847)) (node (node (lf 270353) (lf 8855256909476329340980) (lf 270353) (lf 270353)) (node (lf 15906480269) (lf 747672311913824264) (lf 15906480269) (lf 15906480269)) (lf 16577880279) (lf 9297861653864642740240))) (node (node (node (lf 4764803079) (lf 131948911886360) (lf 4764803079) (lf 4764803079)) (node (lf 16107700398) (lf 1080973869248577608) (lf 16107700398) (lf 16107700398)) (node (lf 51133398278219) (lf 801722104512135188) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817)) (node (node (lf 11745222795) (lf 131948912214040) (lf 11745222795) (lf 11745222795)) (node (lf 991297) (lf 1004396184787566604) (lf 991297) (lf 991297)) (node (lf 7852564517) (lf 9003074047650059616292) (lf 7852564517) (lf 7852564517)) (lf 3293511)) (node (node (lf 12550627475) (lf 900825483422728236) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575462789254) (lf 1004423677276291154) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1080995317913796782) (lf 1116982327450206224)) (node (node (lf 88255274414894044026257412) (lf 98961684283444) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 925769) (lf 945830695518486536) (lf 925769) (lf 925769)) (lf 136905708437720) (lf 810727103401459728))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8929061901273685835922) (lf 8855401037858544992332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 8707854076080038838292) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 10134659219) (lf 981870486713892892) (lf 10134659219) (lf 10134659219)) (node (lf 12953542813) (lf 1004423673115541524) (lf 12953542813) (lf 12953542813)) (node (lf 1108016365720617126) (lf 8707854088174666743850) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067)) (node (node (lf 121506572230797) (lf 117653516173356) (lf 121506572230797) (lf 121506572230797)) (node (lf 50032947060747) (lf 6124949611188743929864) (lf 50032947060747) (lf 50032947060747)) (lf 16577880243) (lf 1116991671687995444)) (node (node (lf 319525) (lf 7527136373262611120182) (lf 319525) (lf 319525)) (node (lf 1089990970954113170) (lf 666609717644263436) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846250171) (lf 900799095546380304)))) (node (node (node (node (lf 1138821) (lf 1134986279256752144) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 8855337980866691924032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 7969885229540465754124) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228)) (node (node (lf 7453250302387237781643) (lf 105558351282200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 1080983764853276756) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510666272924) (lf 801730900605157412) (lf 121510666272924) (lf 121510666272924)) (lf 3309861)) (node (node (lf 810733704834072708) (lf 85767544750108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1098993765584797778) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 1826971) (lf 864786791604420654) (lf 1826971) (lf 1826971)) (node (lf 7315628109) (lf 6567779555349635563528) (lf 7315628109) (lf 7315628109)) (lf 1135043461982863588) (lf 963849490866044944))) (node (node (node (lf 2483200005) (lf 1116978477548142616) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 9298239982621621616704) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 7305649324896429572116) (lf 5973385241) (lf 5973385241)) (lf 1958079)) (node (node (lf 702640716170477700) (lf 981896874993221656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362526745) (lf 1004393985495842824) (lf 4362526745) (lf 4362526745)) (node (lf 1990887) (lf 945846088681275428) (lf 1990887) (lf 1990887)) (lf 3473723)) (node (node (lf 48929945329673) (lf 98961684070444) (lf 48929945329673) (lf 48929945329673)) (node (lf 15302492292) (lf 1004421477447696454) (lf 15302492292) (lf 15302492292)) (lf 1080994218402152652) (lf 3539325)) (node (node (lf 12953329809) (lf 7527136372163099492404) (lf 12953329809) (lf 12953329809)) (node (lf 7449731143) (lf 765686710423339016) (lf 7449731143) (lf 7449731143)) (lf 16577650871) (lf 918813493921415184))) (node (node (node (lf 11208302727) (lf 819750793317302296) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9150666034429723279432) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191309338) (lf 909808495569223700) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1157563659344281792)) (node (node (lf 10035172900632860393480) (lf 1080981565829988376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 1004423672578670604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2007269) (lf 945847188192903206) (lf 2007269) (lf 2007269)) (lf 3244363)) (node (node (lf 14698373275) (lf 1116998268757737516) (lf 14698373275) (lf 14698373275)) (node (lf 4899528713) (lf 1004423677678944344) (lf 4899528713) (lf 4899528713)) (lf 16175194349) (lf 98966985670680)) (node (node (lf 1026919682161262724) (lf 1135006070466002996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728595) (lf 972852293282758664) (lf 1728595) (lf 1728595)) (lf 8389615731) (lf 9150395787665754980368))) (node (node (node (lf 900799099506311300) (lf 1135006070465789976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852171315) (lf 9150666036628746534988) (lf 7852171315) (lf 7852171315)) (node (lf 6241869853) (lf 7305658340891777351716) (lf 6241869853) (lf 6241869853)) (lf 3490065)) (node (node (lf 12013723795) (lf 9150368772665060474908) (lf 12013723795) (lf 12013723795)) (node (lf 16980074653) (lf 860278799299035172) (lf 16980074653) (lf 16980074653)) (node (lf 8121032777) (lf 972875383026942002) (lf 8121032777) (lf 8121032777)) (lf 3318163)) (node (node (lf 121506572181645) (lf 138546787237932) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 7748263089678137262088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007157) (lf 105564055650368)) (node (node (lf 860199) (lf 9150449851752004452406) (lf 860199) (lf 860199)) (node (lf 64327672045651) (lf 7453223273088327909388) (lf 64327672045651) (lf 64327672045651)) (lf 68727329366109) (lf 918813494055895056)))) (node (node (node (node (lf 1204359) (lf 9150666003643397701648) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 8855355995265201438784) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061472918) (lf 8117477196528920117260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105595)) (node (node (lf 24740957921293) (lf 1080969471201902616) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 1135039055815114836) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 7969885242734605287460) (lf 1827035) (lf 1827035)) (lf 3326251)) (node (node (lf 810733704834072708) (lf 1134992876326469660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2105537) (lf 1062972118746890278) (lf 2105537) (lf 2105537)) (node (lf 110016824881924623630630988) (lf 1062968266563846232) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3482023)) (node (node (lf 1826959) (lf 1080959575597416494) (lf 1826959) (lf 1826959)) (node (lf 14832738507) (lf 7969732104954111623176) (lf 14832738507) (lf 14832738507)) (lf 1135041812513980596) (lf 1134986279256260624))) (node (node (node (lf 1122437) (lf 100059182366744) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 9150503904843137646664) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901657) (lf 8117306064141126238228) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 918820095354028164) (lf 5637783576) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120623129) (lf 1004421473286946824) (lf 8120623129) (lf 8120623129)) (node (lf 1990819) (lf 972867686445547556) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 3959660571) (lf 1135006070465789996) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 1099000917913403462) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1957999) (lf 3539327)) (node (node (lf 352291) (lf 900818886755680308) (lf 352291) (lf 352291)) (node (lf 5302231057) (lf 7969885227341442498568) (lf 5302231057) (lf 5302231057)) (lf 8121131113) (lf 1134986279256424464))) (node (node (node (lf 11208417415) (lf 1116988373152940056) (lf 11208417415) (lf 11208417415)) (node (lf 100617462112403) (lf 1080976068271784012) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 945837292588253204) (lf 120410684874907) (lf 120410684874907)) (lf 3219847)) (node (node (lf 9731940489) (lf 1117012562409111576) (lf 9731940489) (lf 9731940489)) (node (lf 16845856947) (lf 1004392886789505044) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 1062940778773151782) (lf 7047274535) (lf 7047274535)) (lf 3244369)) (node (node (lf 18143888187405) (lf 109956800512044) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028745) (lf 122610311299164) (lf 7047028745) (lf 7047028745)) (lf 7852679251) (lf 10939383832)) (node (node (lf 100617059360903) (lf 1135006070466052148) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 8707854069482969071624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8255135803) (lf 7379562399781945344016))) (node (node (node (lf 1138699) (lf 100060793061400) (lf 1138699) (lf 1138699)) (node (lf 3557072917) (lf 136347495596110) (lf 3557072917) (lf 3557072917)) (node (lf 8389369941) (lf 747687705076613156) (lf 8389369941) (lf 8389369941)) (lf 3326229)) (node (node (lf 14161436819) (lf 9150422815860589019164) (lf 14161436819) (lf 14161436819)) (node (lf 16980025501) (lf 1004411579561197604) (lf 16980025501) (lf 16980025501)) (node (lf 7315742763) (lf 945864780378947654) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 270363) (lf 136347495596076) (lf 270363) (lf 270363)) (node (lf 128657491853515) (lf 9002641686692668473352) (lf 128657491853515) (lf 128657491853515)) (lf 68727597867061) (lf 1080976071694614604)) (node (node (lf 7046733833) (lf 9150485880549023481910) (lf 7046733833) (lf 7046733833)) (node (lf 51133264076821) (lf 738667311682322444) (lf 51133264076821) (lf 51133264076821)) (lf 14020102025498824900700) (lf 9150503874056812068880)))) (node (node (node (node (lf 1335443) (lf 783712100156669976) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1116998268757852224) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 8707836057283482812428) (lf 48934106603545) (lf 48934106603545)) (lf 2105535)) (node (node (lf 81000834017446539126980612) (lf 109956800512024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161174) (lf 9298276023513268551766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761889) (lf 9002902910864219226148) (lf 761889) (lf 761889)) (lf 3408175)) (node (node (lf 5838675991) (lf 1134992876326518812) (lf 5838675991) (lf 5838675991)) (node (lf 15369609417) (lf 122606955855914) (lf 15369609417) (lf 15369609417)) (lf 132507057873101) (lf 3277173)) (node (node (lf 4362346525) (lf 7084369478396991160372) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849485) (lf 9002749773083725561864) (lf 121509793849485) (lf 121509793849485)) (lf 16712130803) (lf 702640711941718032))) (node (node (node (lf 11074183301) (lf 5234851864) (lf 11074183301) (lf 11074183301)) (node (lf 16174817455) (lf 1080973869248528456) (lf 16174817455) (lf 16174817455)) (node (lf 136354006221000) (lf 747678908983590932) (lf 136354006221000) (lf 136354006221000)) (lf 8657969217)) (node (node (lf 5301985295) (lf 136347495546904) (lf 5301985295) (lf 5301985295)) (node (lf 434201) (lf 1099000913752653832) (lf 434201) (lf 434201)) (node (lf 7852597349) (lf 8707854084876131860516) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 10537361555) (lf 1080963973643681836) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497927) (lf 122609103339594) (lf 118210990497927) (lf 118210990497927)) (lf 16175194343) (lf 89619861979152)) (node (node (lf 1400995) (lf 918833285667848244) (lf 1400995) (lf 1400995)) (node (lf 7583948817) (lf 909801898499457032) (lf 7583948817) (lf 7583948817)) (lf 141303956283609) (lf 6862999522521609830416))) (node (node (node (lf 1677795335) (lf 900818886352863256) (lf 1677795335) (lf 1677795335)) (node (lf 6863008549520194945170) (lf 981896874993287244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191345281055680184474) (lf 972858890352525332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 1204243) (lf 1135043453861691416) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 1004411578487455764) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 9002920928561263624234) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 10478164980977407000588) (lf 112155823800364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564270217) (lf 134155384815720) (lf 14564270217) (lf 14564270217)) (lf 16846332147) (lf 819750800632234030)) (node (node (lf 1035927981531652258) (lf 9298140896832749518900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133055538446547) (lf 9003074032256896827400) (lf 133055538446547) (lf 133055538446547)) (lf 16980598971) (lf 8855301925681393827856))) (node (node (node (lf 9597722763) (lf 1116992771199516696) (lf 9597722763) (lf 9597722763)) (node (lf 12148170917) (lf 1135026961187029070) (lf 12148170917) (lf 12148170917)) (node (lf 8389369885) (lf 7453250307880231714852) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 29139004497941) (lf 8043681221830785957916) (lf 29139004497941) (lf 29139004497941)) (node (lf 138550948823196) (lf 1004423674189283364) (lf 138550948823196) (lf 138550948823196)) (node (lf 15906726091) (lf 8707836091368343273546) (lf 15906726091) (lf 15906726091)) (lf 3195235)) (node (node (lf 1319067) (lf 1117012562409111596) (lf 1319067) (lf 1319067)) (node (lf 128657491845258) (lf 7748299118475156291592) (lf 128657491845258) (lf 128657491845258)) (lf 112434676543674628493180980) (lf 117658683621460)) (node (node (lf 32438747504683) (lf 963870381587464246) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 7305658327697637818380) (lf 1761367) (lf 1761367)) (lf 16980599021) (lf 981863889644404752))))) (node (node (node (node (node (lf 155659) (lf 981863889644453904) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 1116994970222968890) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441748167) (lf 8117333081340843999244) (lf 119311441748167) (lf 119311441748167)) (lf 16980549869)) (node (node (lf 11476885643) (lf 1116994970222805016) (lf 11476885643) (lf 11476885643)) (node (lf 12148056213) (lf 1080981565829988436) (lf 12148056213) (lf 12148056213)) (node (lf 139103053766813) (lf 7453286336677250744356) (lf 139103053766813) (lf 139103053766813)) (lf 3178789)) (node (node (lf 83417800140907063963435012) (lf 8043699236229295472668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581247) (lf 1004396186532397094) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 9002984000946279481426) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 1269911) (lf 810743596075876398) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 9002677715489687502856) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028021) (lf 918813493921251344))) (node (node (node (lf 2483101701) (lf 85767544340504) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1116998268757901376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882073) (lf 1098955282677825548) (lf 66526426882073) (lf 66526426882073)) (lf 2023647)) (node (node (lf 86321394720901) (lf 112155421147160) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421721) (lf 1004379691844468744) (lf 3691421721) (lf 3691421721)) (node (lf 1990885) (lf 9002920925262728740900) (lf 1990885) (lf 1990885)) (lf 3309875)) (node (node (lf 14429905047) (lf 9298275991627431346204) (lf 14429905047) (lf 14429905047)) (node (lf 13691846788) (lf 1099000916571226162) (lf 13691846788) (lf 13691846788)) (lf 139104127590605) (lf 3375485)) (node (node (lf 532513) (lf 9150404814656219037748) (lf 532513) (lf 532513)) (node (lf 130306960629901) (lf 8707610875103090622472) (lf 130306960629901) (lf 130306960629901)) (lf 16577880247) (lf 810727101253910544))) (node (node (node (lf 4765048839) (lf 136347495268376) (lf 4765048839) (lf 4765048839)) (node (lf 16107552912) (lf 1117002666804412488) (lf 16107552912) (lf 16107552912)) (node (lf 67626206978131) (lf 7969885233938512265236) (lf 67626206978131) (lf 67626206978131)) (lf 17249018097)) (node (node (lf 11745222791) (lf 136347495596056) (lf 11745222791) (lf 11745222791)) (node (lf 8120705049) (lf 1004413776973873164) (lf 8120705049) (lf 8120705049)) (node (lf 16443613413) (lf 765703203097755686) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 14698111123) (lf 105558753935404) (lf 14698111123) (lf 14698111123)) (node (lf 126458200121478) (lf 122609640210514) (lf 126458200121478) (lf 126458200121478)) (lf 1974385) (lf 1134996725959720976)) (node (node (lf 98967120789636) (lf 981883680853704756) (lf 98967120789636) (lf 98967120789636)) (node (lf 598033) (lf 8707809033486695284744) (lf 598033) (lf 598033)) (lf 140754200477912) (lf 7896017190651223769104))) (node (node (node (lf 110510650499207) (lf 981883680853491736) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 9150548943038434689100) (lf 1482805) (lf 1482805)) (node (lf 6241869909) (lf 1062930883168501780) (lf 6241869909) (lf 6241869909)) (lf 3293453)) (node (node (lf 10403094675) (lf 1080949679992438812) (lf 10403094675) (lf 10403094675)) (node (lf 16980123835) (lf 122605479460884) (lf 16980123835) (lf 16980123835)) (node (lf 8121032807) (lf 9003001993354556440618) (lf 8121032807) (lf 8121032807)) (lf 3391835)) (node (node (lf 10805813397) (lf 119852807864364) (lf 10805813397) (lf 10805813397)) (node (lf 58829979607051) (lf 6272523563778688778248) (lf 58829979607051) (lf 58829979607051)) (lf 16846315731) (lf 963870386754863158)) (node (node (lf 2617548809) (lf 864791189248278582) (lf 2617548809) (lf 2617548809)) (node (lf 51133264076883) (lf 6125057699778824273932) (lf 51133264076883) (lf 51133264076883)) (lf 16846119099) (lf 8043681215233716191248)))) (node (node (node (node (lf 1204357) (lf 8855401004873196158992) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 9150485886046581620800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571270) (lf 891789699013197836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056891)) (node (node (lf 1155085) (lf 105558753935384) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 1117012562409111636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138553297944732) (lf 9002812838871671652388) (lf 138553297944732) (lf 138553297944732)) (lf 3326245)) (node (node (lf 85771907383428) (lf 963856087936253980) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 1004421475300212774) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 9003074072938827055186) (lf 68726792478765) (lf 68726792478765)) (lf 3285391)) (node (node (lf 1237135) (lf 900815588623450158) (lf 1237135) (lf 1237135)) (node (lf 6241755149) (lf 7305649318299359805448) (lf 6241755149) (lf 6241755149)) (lf 9298276040563618513076) (lf 981863889643962384))) (node (node (node (lf 9463472261) (lf 1134992876326060056) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 918844280381472840) (lf 11745419407) (lf 11745419407)) (node (lf 66526426865689) (lf 7453223277486374420500) (lf 66526426865689) (lf 66526426865689)) (lf 9445859000902036996286)) (node (node (lf 7526974222789667537028) (lf 1080976068271767576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120705079) (lf 1004411577682149384) (lf 8120705079) (lf 8120705079)) (node (lf 1892515) (lf 8707809048879858073636) (lf 1892515) (lf 1892515)) (lf 3506491)) (node (node (lf 5972893717) (lf 981883680853491756) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 1004423676470984774) (lf 1630279) (lf 1630279)) (lf 1135039063399416012) (lf 3359103)) (node (node (lf 105563922071696) (lf 7896071253637961613364) (lf 105563922071696) (lf 105563922071696)) (node (lf 5302181903) (lf 8707628889501600137224) (lf 5302181903) (lf 5302181903)) (lf 2039929) (lf 79170072051728))) (node (node (node (lf 13355786375) (lf 837765192095219736) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 9298239987019668127816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 8707773011286746021908) (lf 121510733439179) (lf 121510733439179)) (lf 3162371)) (node (node (lf 9731956877) (lf 1117010363385823256) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957843482) (lf 122604942589964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 972868785957175334) (lf 16443547813) (lf 16443547813)) (lf 3293515)) (node (node (lf 8043618171440365453450) (lf 1135012667535654956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 122610042863704) (lf 57730333745223) (lf 57730333745223)) (lf 17248952557) (lf 100066497314840)) (node (node (lf 1026919682161262724) (lf 981883680853753908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50033618231379) (lf 8707836055084459556872) (lf 50033618231379) (lf 50033618231379)) (lf 8389615707) (lf 9297969740255699828752))) (node (node (node (lf 109960357789828) (lf 864791188308672536) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 117653516222542) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294557) (lf 7453232293481722200100) (lf 51133398294557) (lf 51133398294557)) (lf 3178773)) (node (node (lf 14161207443) (lf 8855247889082935050268) (lf 14161207443) (lf 14161207443)) (node (lf 12953493661) (lf 1004393987374891044) (lf 12953493661) (lf 12953493661)) (node (lf 108807751488355205487820872) (lf 8707836078174203740210) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375457)) (node (node (lf 14832345237) (lf 117653516222508) (lf 14832345237) (lf 14832345237)) (node (lf 129207314784459) (lf 8117197971152999383048) (lf 129207314784459) (lf 129207314784459)) (lf 66528306159701) (lf 963875884313002048)) (node (node (lf 7046750217) (lf 9298023804341949300790) (lf 7046750217) (lf 7046750217)) (node (lf 51132995624981) (lf 7748371178268217606156) (lf 51132995624981) (lf 51132995624981)) (lf 14020102025499227619436) (lf 918813494458548240)))) (node (node (node (node (lf 1335431) (lf 9298239956233342550032) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 9150503900445091135552) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 909804097522712588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 42334217707533) (lf 1116998268757737496) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 1135043453861691476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 8117459195324550135844) (lf 1827031) (lf 1827031)) (lf 3391789)) (node (node (lf 98966516703364) (lf 981870486714220572) (lf 98966516703364) (lf 98966516703364)) (node (lf 581699) (lf 1099000915765919782) (lf 581699) (lf 581699)) (node (lf 110016382146554406048989228) (lf 1062970465587101788) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506545)) (node (node (lf 8191210140627507527822) (lf 1116988373153251374) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906480331) (lf 8117306057544056471560) (lf 15906480331) (lf 15906480331)) (lf 1135043461982748852) (lf 702640709660016656))) (node (node (node (lf 10000375941) (lf 102258474057752) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 109956800561224) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043081) (lf 738671709728833556) (lf 136903762043081) (lf 136903762043081)) (lf 8658067521)) (node (node (lf 918820095555379332) (lf 117653516173336) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 532533) (lf 1004423672310235144) (lf 532533) (lf 532533)) (node (lf 1089999768121016482) (lf 8707836070477622345764) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3506497)) (node (node (lf 6107144219) (lf 864791188308672556) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 1004418179181199434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584210991) (lf 837759150552727568)) (node (node (lf 417827) (lf 8855337974269622157364) (lf 417827) (lf 417827)) (node (lf 647241) (lf 891787499989942280) (lf 647241) (lf 647241)) (lf 8121131097) (lf 7527055287578597376016))) (node (node (node (lf 13355901063) (lf 819754091852234776) (lf 13355901063) (lf 13355901063)) (node (lf 133602945179827) (lf 1117004865827618892) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 8707809040083765051412) (lf 138003407855771) (lf 138003407855771)) (lf 3227907)) (node (node (lf 10805715085) (lf 1135026961187029016) (lf 10805715085) (lf 10805715085)) (node (lf 12550758555) (lf 1004393986301149204) (lf 12550758555) (lf 12550758555)) (node (lf 7449927719) (lf 1098969576328986662) (lf 7449927719) (lf 7449927719)) (lf 3162451)) (node (node (lf 51129237020685) (lf 1080973869248479276) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270279) (lf 1062972122370768988) (lf 14564270279) (lf 14564270279)) (lf 7852679219) (lf 136350381572120)) (node (node (lf 127005875364007) (lf 8855401024664405458996) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 9003001974662858768392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599027) (lf 7527136352371890192400))) (node (node (node (lf 2885787659) (lf 100061195714584) (lf 2885787659) (lf 2885787659)) (node (lf 7852171301) (lf 138546787287118) (lf 7852171301) (lf 7852171301)) (node (lf 6241820701) (lf 8707610890496253411364) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 864776895999770652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565599989916) (lf 1004413778584485924) (lf 105565599989916) (lf 105565599989916)) (node (lf 7181262891) (lf 972886378143219782) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 221199) (lf 138546787287084) (lf 221199) (lf 221199)) (node (lf 119860459298954) (lf 6051198663690790535176) (lf 119860459298954) (lf 119860459298954)) (lf 66528305913909) (lf 5637783587)) (node (node (lf 860169) (lf 9150503894947532996662) (lf 860169) (lf 860169)) (node (lf 64327403610133) (lf 8707601870102859120652) (lf 64327403610133) (lf 64327403610133)) (lf 139105067245805) (lf 9298077826646756917264)))) (node (node (node (node (lf 729663413244969092) (lf 810733698323546136) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 25841409253391) (lf 1135012667535769664) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973401673) (lf 990868890815528972) (lf 5973401673) (lf 5973401673)) (lf 2056439)) (node (node (lf 81000834017453136196747268) (lf 963880277192015896) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974220062870) (lf 9150666044325327929434) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585337443753328672) (lf 7969903257133114802212) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3440943)) (node (node (lf 12282159251) (lf 8043744272225569259548) (lf 12282159251) (lf 12282159251)) (node (lf 13758963845) (lf 1062972119015325738) (lf 13758963845) (lf 13758963845)) (lf 139104127639757) (lf 3252619)) (node (node (lf 270365) (lf 7379517383576880857140) (lf 270365) (lf 270365)) (node (lf 130305886871693) (lf 6272640657369000624136) (lf 130305886871693) (lf 130305886871693)) (lf 16712130791) (lf 702640712344371216))) (node (node (node (lf 1220741) (lf 5637505048) (lf 1220741) (lf 1220741)) (node (lf 16174669969) (lf 1117002666804363336) (lf 16174669969) (lf 16174669969)) (node (lf 136354006221000) (lf 7453250299084138692628) (lf 136354006221000) (lf 136354006221000)) (lf 1056833)) (node (node (lf 9731956875) (lf 138546787237912) (lf 9731956875) (lf 9731956875)) (node (lf 991285) (lf 1004384090159480844) (lf 991285) (lf 991285)) (node (lf 7047258149) (lf 9003001990056021557284) (lf 7047258149) (lf 7047258149)) (lf 3211591)) (node (node (lf 10537361547) (lf 1116992771199516716) (lf 10537361547) (lf 10537361547)) (node (lf 126458200129735) (lf 1062972121162809418) (lf 126458200129735) (lf 126458200129735)) (lf 16175194287) (lf 89619862028304)) (node (node (lf 1466531) (lf 8043699249423435006004) (lf 1466531) (lf 1466531)) (node (lf 630857) (lf 8707773004689676255240) (lf 630857) (lf 630857)) (lf 1153058410315284696) (lf 7379508356586416799760))) (node (node (node (lf 1677860873) (lf 918833285130780696) (lf 1677860873) (lf 1677860873)) (node (lf 8929061901273753084066) (lf 1080976068271833164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675162) (lf 8707836061681529323540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 3422724115) (lf 810733698323677212) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 1004413777510744084) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 945849387216158762) (lf 16577781959) (lf 16577781959)) (lf 3342675)) (node (node (lf 10478164982626875768844) (lf 981896874993221676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118760746303624) (lf 1099008066416705644) (lf 118760746303624) (lf 118760746303624)) (lf 16443662547) (lf 1116988376039227438)) (node (node (lf 1035923583015338118) (lf 9150666023434607001652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119861130453138) (lf 6051198665889813790732) (lf 119861130453138) (lf 119861130453138)) (lf 16846315739) (lf 9150449830861283524624))) (node (node (node (lf 10403029131) (lf 1135007169977434136) (lf 10403029131) (lf 10403029131)) (node (lf 12148170901) (lf 1117024657037197390) (lf 12148170901) (lf 12148170901)) (node (lf 51132995575837) (lf 7748398213060121411620) (lf 51132995575837) (lf 51132995575837)) (lf 3490077)) (node (node (lf 46731190542357) (lf 8855337961075482624028) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351476380) (lf 105014367158308) (lf 138551351476380) (lf 138551351476380)) (node (lf 15906726059) (lf 990902975675990090) (lf 15906726059) (lf 15906726059)) (lf 3260771)) (node (node (lf 1319063) (lf 1135026961187029036) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 7969660047360073564168) (lf 1679437) (lf 1679437)) (lf 139104933028083) (lf 136350381572180)) (node (node (lf 90068884478223274941366282) (lf 9150666024534118629430) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106587207) (lf 747674510937079820) (lf 48934106587207) (lf 48934106587207)) (lf 141304224719085) (lf 1080943082922950672))))))
set_option maxRecDepth 524288 in
private def p21066 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3960de80e4844b0c1411241ff836a07fa19ac3170669089e182822684430c14110436d86320db2111c305044507160d881c484a306dc12843d586360f5219bc317066d197e35d865e8d731aec35c46a38d761a8a34cc6bb0d3105ee37c817a8cff1be433f46b18df21ba2336c6f90cd9002635880088d1f1ac434746698d6219a232dc6ed0cb5199e37686668dbb1bb436e46a18e2a1a82370c7210dc11c3e39587288dcf1cac37346ab8e561aaa34bc72b0d2d1bf639886fc8dcb1cc437246a98e621aa2380c70f0e391b5638f86d48d9b1c7c36646658e3e1992369c7250da51a1639186848c9f1c8c32746d78e461b5a309c7350c251bfe39986128dfb1cbc30944a18dfe128237dc6fd09411a1637d84a08d071c04250417b8d0605ea32fc68502f5002632f80088cb7196c00446578cae0022329c6530011193e32780089b9700fc19642cd86060b32167c303059d0dae18c836a86d30c641b443d786360f5a08bc495022d36460dd8d909b3f06f46cf41c78372071a1f2c56b07c9351e2618d469ab70c0c6ad4339862e0ce269ec03b1a7908e61868238839306e40e44209837a0822106c1bd0419082e0de820a88b7125422d429b86160a6a14fc30b053d0a8618582a085c30c2417041e1837607820eec1bb03b9078e0dd81e2841f06f41074233810a08ca12ec1bf04b909860df826083b706ec0ed4417892e105a20ac4970829104e24b841285330c2c14c429d86160a72132c1bf04c9097e0df825e84c706fc1314211837a0842207c497081d104624b841088c71254231445f892a117a22ec49508b9118624a84609b93132c6ae4d83837a360a146c4cf051907360dc81cc9a67125c6994d55837e35526a0c30b1a81371e01f8d2e9b8b1cac39485f09b8705bc08846778e4219da6e0c47513a51a4639086909b7f277c12087cc9b7b13842e0470389921c0a6ddc51b0a4212da11bc62f046e065a6d4c05909c60d1a063c0c7018a007a34dc3c10d3525ae1dc896a833b18fc216847701fe36a46b4819c9b7336ac2a84db788ee357a6dac1b90066364425181ca833b06746d9c13502b136c60a580bf032d1a0635d86809abf069c6af4daf879e112a6d6c035065536ae29e853b096d36a60cf8477093d369e16482b3058a21ba6d2c04d006201aa6d1c22904152f262688bc89b3315ac6d149ed93da36626d1c0f507c136863218d591b1a12da6afc63f093e357c6904d9f8a1212da69dc03b1a751a5635886949b3b0e5419649ed85860ac44f64d9b80820cb26ccc87d0556225a6cbc01500d536561f5835d15f5364e24b843a9b2301340f04d8f892a125c1ee4d8d89c21374317424f836e093a6c5c0eb07c135663218d589b13132c0e546618dda19826c3c29f024601ba6c2c0bb044d360e284808b041d269e2a18541096d08060da807704010aa61548d831b0a267416389a69b0b0ab415a89b29b070aa44358857055e216a6c0c61f0c2a171a6bfc3090aba158417041cf8372073a0e6c4d1008207326bec0e1005a09ec1f88d390d931b2408446738dda19ca0e3c039038d073e01c81ce9ae718242c846758d6219d25ebc4cb0aa12f2602081ca97872f0c1fc83ef17912f0e5e183f117ad349625584ad0bd10c462718d24860318d418081a706210a360dc828d1ae535ee03b8d4c9af3130c27a81b500ee351c0ff86930d0d35de6b386410c5d35d624b83468d4b1c8c3524d73807a07321f2c0f507c935c620d8423115135be20d8423119135b604183769ad7125c299801f027a065a34dc3c907721fb20c9c7310d35060e0c1819301b535a6378867b8e5619ea6b3c5d91acb175c25b40b78a021512059c0b3001a02da0efc1bb03bd358e04183789a4b06ec6924d6181060dea6afc6b70def1be437b4d5d8072072a6adc5d502760b326acc53b0c5d355e24a83090bce18ba6aac56b01ea09826a9c55b096e167c2c9433989b2011c19c45c981aa01aa2e2c5c90c2e17126a8c6430c19353e38386888a3317b41c985189a9b008c1c880cb0139352e25087050e461bea6a4c5ed07f215f26a3c1b1005608640e24d4589ea085c28b47078e3e1c1a6a1c547048d034e0b480d3015935062d68127053934fe2a485169a7b129c69dc3a30659042e1f880e1021534e6262827b038934ce2d6812708251b2634586718e1e19c208bc5db08bd044608b800f022101ce04080ac80e301cc005807080070e0c001410d800a0432073c50901160de2072c08104520832002c0e701ca065a001c005000634ca362c6ed0d891af639186c88ca3194435e4c7d89ea13cc63e46938e461a4a69ac6bf0d951b6e0dc8d348cb3196436d4001800a000426983368e070e8419646558caa1c0a69bc1b9004234d614381c68d7f195435f4d3389e60db2698c6cd0e3e1b62697c4cd06591b3e0dc81c68cbb197436741cb8372072a696c4d117e934ae0dc81ce9a531bd4335c7150cd514ce0908125003d14be29984a50a5d349e091811f003d349602c81e082f305e40bb85d1059e17cc691c6a90e621c9a690c3010621165e04a80cc8b23165c25385908553348469182c1055221ba691cd2113da0a9c44b4d2185760a8c15c887c846706ec11982089a3f10b4215841b119d299e458842314cd347668e8d1f0046009c5ef4d1f9a3a2ddc0158b609a3b0094014802d16c5) (ReplayFast.packedGroup 6 0x16cc1fb857a9627133469d4aed97922bb40f98b129c0b0e941964e038abe1632700c0f50ad609926ffc035065137f601d832c8ccb199404e4dfb94560ad44f54df9899e072a336c309061a19b26fbc56104bd199633286889beb0c2418382f89be702041044df189920e841924def8ab2038c1ea4ded81d6044a6f5c4cd1bd30d746d64de7838a15ec380868a9bcb00cc2678d2a8fd30c2c18686fd809a076a181c3030ba21bf23f2c7e907920ee43f247e98fd20eec51e45658ad215926f1c5d10be5074e31a81d29bc302fc060801e859b04d42e882cc9bbf07f4167483d877220f254ec43508462a72526cd27003e095414e4a3f949a0f141dc8a3e9bb30f141db891291ff0ee447f4d59833e04dc2368d59093d374e6e988c70852228a525cdd914952396472897f08da23a2472c46b08fa23926ecc4331bb1377609384169bb711ac4174a4b9bb6292c21a889e9bb7108421188a29bb310c420f88ce94cf10d45334dd781e603bc0cb4dd591ba10844684a47886610b45234dd3886210ac44e4dd188f211ec239891c90030f0c1d888009b9f0c240a0819686df050c1b784609b9b29d41dd880a9b8b11d42168d5e949b29341db8a7e9b8318ec28885cf08d617ca40acdc1102a0eec53f4dc187920ee44004283850619e26dbc1670009369e01f81128d57348435586b49b4313fc1064d7d834e35f26c3c3b107860efc3f24d79805e02b269cc4a7039d338e283820e980b03f40cc815893bf11d40d189de93c3049c20a49df885a074e24f81d30be105e60fe817893b70dc40a5846093a7051c0cb49cb806e02b24e1c137089526e632a86fa936700c4024801e93532f6c4c4c1f3173924ce024806a91e3074c24f47cd806a0c9a386c5250aa11b96188835e8d67129425885928d63133c0e4413f8dce1bc209ec13d027e007a357c197052608e2340c4cd0b2519fe334870c8cfb169431745658aca18ba112c539044919e601e8d2a859f04d42e882ce8cdb13fc105466b899a0caa2e6cd210be615c638786b482b700ec19340cd9a4e0a7a05cc6e50cf1024e340872c8123277c04980910b9a033417982ed02b626cc0d38d7d0d66064c24485250c8612646c38933135208fc0d480ab13121ac40fe80b901b608841ae8d39137104ee09d85d5059d0886602821919c1056e24485250c86361c49989a9047e02ac4c486b103fa301c10c8ce4819b23c435787cd0ae2067c06689b31afa1adc336867f1b4235e2066c19f13be024c04882e7047a24cc4d48989012a04d405d81fd02b619e433e81930cd608840f380cc8d5f23c42b889df0482369a049c09313c237046d340b98172089429c89ca8127277c04889e11b6e1f3411e809305ca37044998989135207f41e189c3034a1abc35881f319c51bd602681de8d63082c1048d830a3a02941d446af8ba218d424289db13a604ec16786af0d521bdc3588727093e112c1f485f08127277c4998db70f9a23c44f0847d047a262405d81a50c6a36840cd866b0dea024c24f4dbf89920c926dbc24113bd36c626581c89b5f050c23044718312036a226c13708e2173c2264da79366024c6af41778e22064c3548177044905e62e885f302f21c9c0c9822493bf277c1dc89ca9b4705342f3846090d703fc0ac4093812621aa6d0c05f10d5361e12181a18a7e1542048c09103420bcc4d982c310d535f631f8d209ab335a40ad41a191e215c4478886b03421f3402f89d301fe10b46db8d59136534e61db89ca8ecb04d40ad41a191e206842b8c47713a506862b880910b9a21ac0d0893305ce08ec4d4898903fa34e43b2851f0a4e082c0e48c829a73071c051820919051d961d48d83039a320a3b1c083016915c643588f1012215c42e6c9c30762272a2b8c465033e120c4ed89d3026e03fc21681591abe19ec4d986f1093e18ec12089de82ef05dc167409190d602440d04227826e173c6d7409181220f141e38dbe812f14e4113409190d606840e685cd012227844358097034637042b845cd839a34e22b8c6350b9a106424f89d30de215c46e244d7893e17cc0e9c70f0de10246435809103430b0c4d94139815605ca049c42d13a502460e68d3913c221ac04b8dc101210126024804b032d024620c82e51352174449987650ec635f43e681a100be18d424f86ef0de21bd40c986a90e1e19ac39485f30a22143c4ef823d131202ec0fe82250442033416784d703a6024404981391b0b196c3414d7d848235f431989de812f21ac4f08dc1034618d417289a90ba224cc6be87cd13a610b4659849f02e21bbc3788bf10d521c3c04b85f31386085c24282cf0276276a6bec5d1047609044c489df03fa144410d85f30d321cb26bdc17b0dfd35660cf8933012a057c33e866b03360f2405d89df047a262269cc9b91a720d746ac4d79926602540cd817702b5356643588f10222274c07f842d1865352601780ad002601aa69cc86b11e204444e980ff16ee07dc61b49ed8a2230e239ac0330d9d1cce31a847d093d1cc65bb83f117391cbe07a856b04c51cae005801502291ca62f884c10be51c960dd8da0846f0c3411b47238616361a2cbc4c11a91146626085188337066c2cb4721892a36c22ecc5d91ab11c7e0dd8da28e3b0c146c247159b4e27b237cc1b11af91bb610c8d788dd3085c6bd46bb805a34e2069c02f01a5)) (q (ReplayFast.packedGroup 6 0x15b43068277177e2c0268dc28d1601331624b8cc5116d33ee5bd8550989b125c45b8841189a33161dc88cc989b33ec24b88b7092a232c4558cc5189a0d8c5678b5b167a085c0738b1c99f7125c45b8495119618ac30d855107761434292878d11a209042358891034e1732626c497116e12544658b7b1899331624b88b7092a232c6b68c4d91560d8c59e4bdb97b62b3a075c497092a03aa624c5c11b25310e2af8d8e81d703ac1ef4bdd8c1605bc2474bdb83e607dc5608aa7179f00cc6c44bcb8b5e364a5dfc4cb0cf12ebe2658b87850e19e25bdc49509fa0dd25bcc4950c16122a5bac04f068117d631a85f491ff24742e7c46b122d173631b85cf0b9923ee6ec88ff11f526266ed882888e3191c2e3417d82fa11c2398c4bd1c0d1be610c86ba8ddb084c5d746dd80f213cc70446958962083a33ac6dd0d4d19c631285508cb3352c2cb44e7879a1194273450f8bb6116a273c45b088a0e2452e44a189fe14c21b2c43511510c8e10684ab03bd0c86284837a800f00ec01a8041007e003400584b9094a133426483230642001c1b283f10942139c5ee873116ea09d42874597872234fa287cd470d121c1c10c802106f22f02273c00b06ca0fc40fb84a18946346c6618c2717b609d4250409d80f20e2c04e44a18016079c66b81df043a08a43768cea86cb128c1b28c6718d230dc5c18be504ee079c61e81df043a08a43768c4286cb128c0fb8b8516ee2e1c5b0827703d22de40ef821d04521bb45bd43518916050c24942018916124c0a18462804313cc2a48e1c800f001c010820106a207d45ef435186a207d461c433185a2098a02ec07909e60172100c4b9170a2ddc5c38b610aaa09dc6a3868b0e0234d2010c4a7094a12e42518021001e003400580e106ca15540fb84a117362d8c19886df0dae19d434a871b09ce099c1398b8d04c60b2c16882011715139e5cd8555021615f42cb81510bd6124c5cb433186360f541eb83fd08860d141bd8b8f1722134c03c84f3071628c43b983311b0912862aa80e1063606c413d86f916e6139c1ea83d707fa110c1a2837b16d22dac26984f3088a12845b787010ce215f408584918bd6054424844e784f606c436f86590dae1a3c38d86bb0afa15ec273850f09411be613d81b10aaa1be436f86d70cea1a3c38d810b0d7615ec276809914611be637c855501c20f541eb83fd08860d141bd8bb9177e0ffc03c8bcf18920cc41c28a308df309ec2aa80e119f6351c343868d0d161b5c339870107ae042c2be8e070b2e110c0a885eb09222f2a1a9c4d306a6011419b420189ea085c100436d83de2f9a1b2c36516ea07d45fc436586ca33140fa8bdc86cb26241a8c39106aa28c202ec38b06d9001e25384a509460084007800d0016001c1a8805d1a36330c6138bdb04ea03840108d470d1a19cc095810880bb038425c80210aaa017468a8cb518362f340d8821904f6390435d83d70d1a1a2c22186730e02042c2be859702a217ac2488d1080bb038425284b909460084006800b00ba33045ec8c25036209ec1b286df0cea1a3c084810b0d76026470a43658aaa0384010800d00160f541eb83fd08860d141bd8cf91a02011403c8c4880bb155407084a50972128c6268d2d16e209ec02e8c491c820f541eb83fd08860d141bd8c0f182e0d9437c4e4184f606c436f86d70cea1a3c38d81090d7615f42898e1580c628c202ec0e1008a303c1a283fd07aa1b7c33a805d0211312613d81b10aaa038418d864f00121c6c36f8c48989b09e467d8b990aaa038462683d50dbe1b5c33a871b021615f42cb81510bd6124c65d4c4d99f60ff41a28c4d193133ee2aa80e10362086413d86bb0d0e1a2c36b870118930f542bd83fd0b5e10f2003cc6718d230dc5c18be504ee001c1fe8345189231361c886f9869a28c2003c2190aaa351c343868d0dae199c1ea80071a990d4620c83cd06a20d141fe8d3319f631345ec86f91a3533ee6138b710df304b437c4c4d81c231340968bdb1c2a2e62626c0e10df2330c62686c98d92351a626c26704de098467946f981c215541ea86df0cea0424133827304f60984646435186a2303c64c8cf919f62edc10c812d0df10d4607083ff189a0d445ec8bdb17322dc470ac555036208641ea8e150d753136518889d025a2f645b8838b06f22274626812d177937762d68ddc9c7f006405a4e1781c615641eb46ff9c2e1bfa71ec4c70b2938ee27e85308e131c043844e3981d6043a71ac4a51c2712c42c64e0b802602c2057c00f003202ba6a7c4a7096214c269ac5b50af5146627a85188a2f353c28b4aed9c262bb41d2862d0c3a154471a400386be0caa000c3ab000634d40004aed95da1fa40c18e0a9c6f002c1954e35861a0c1c1224e338abe0f82718c55f096d38be36286829c5b12ac2984e11841638441044e2b898e163425885289c53128c255852c9c4f13f46b1458f8962163a712c00b1c4700540894e218c0e165270fc30906160c340ed801504ca12b40ee4e1395da0c2c1868e130946077270ec3830a2d1a1627a868489ef13dc1b64e1b801e0cb270cc00b0659384e7098aec8d8719643614e17817a05ea70ac6dd0d19384e185830d065a002c0ed4e118956004c0f14e0f89920cb2706c3591b59382e186830704853826343868d0d121af4333870706da02741de85169c0f) (q (ReplayFast.packedGroup 6 0x37ac06d84cd007e0cac1ab8c43168e2d14083cab7020e2cba5a3c08f032a06146f580db099a00fc195835718862c942228ab31656032c1d584670ff12c960478195030a37ac06d8495164a2cf65388b318776201a592c08f032a06146f580db163a181c24a8475077629f258ec49508ea181c4094ae79886023c0ca8185031a12545728adf02e62b842228ae7122e0f9c5718deb1552036c06587a095cf2b7c5728c4315c211140478623092a11dc273847d1522181c1d44acf897e00ac0e24ab9888a385a26cc1a309b129261dc8a488cbf0ffc1d5865e952b10d424b84231511197e24b8613885a29ba083c0cb07561fec3fc40fb81f6041c5aa865f15ce184c07d8deb1529197e32f8a9589322d3a083c0fb18862d1c0838497092a1824247848b02de0e545738b3d0cbe2d3c1f5812d1572234c5988a6787fe0eac537465f81f6041c6f5812b1571184e58e8ab889b3197c1d6849b0c25040602384d9066d03ee080837f01f62b3c1c28391167a2dec5ad4101820203ee68d8b5501f62d7431586230c3622945ad860d0aa217b453b83b91529229601d84c91c09109e6c784a70659040607d81010cae2d3c313861b0b7e109c59e8107114a0e5424c8b54914b125c533442791a62cc40838497075629d42138a6e8caf125c1ae843882032b3c07d8b5d0c46065430d81851572040459e882501b60e541cb80cb16aa2d6c30685ed101904060808ab9159e03ec0ca818501b6032c1d58b31114a195c5aa862b0c361fbc1dc83a10aa2202254cc497092a0f7c6c78015095a35d232bc465088a195c5a348a5892a2a641ab83b70fcd195e5aa8acf030a06340758ae702e6055c3cf410195722b3c07d8195030a036c06587f881f72d740838497092a352c573810107e20fdc1fc80fb168e2d3c5aa83e51b1e0f7c21c88a5164a129c69e800f06ae0d745ad81b71b3a2b3c5988ab9167a0c5c02280790756195c366805c9a972d740ca8497030a03ac5a383ed07d22d545a784391a360d5c1ae8acf01b62cc455c80cb0ff60eac1d38b3c8ff7125c24a87fb079e1ff2624c61b0c4e312254cc1070c36125c3138495169e16fc21a8423153134fe252820e9a5b013c6ba4d1b892a0e8c626c17109192efe46980da870f17b4548436989e60e1c2228368963b07c468d48d3892e234a580c4a31c592a361dc8a8c91af0e946e348d3809e0d641a048b981960eac3fe48b3811e06140c6849501f2055c0b9844507de245a456c3a1115313246e548a5892e12541f88b470e06219e00783de8a33085c28c4843892a24742368a9090531254045850906f91e3e2b08262874f0e54412436381961e7a0e7c609091d054600980ac820f20a45a78c4d032a125c0c284950872041c5a38151159e073c59e886716620d6c06d8ab901961e3c1e7878a839f31340838b4706c60e9c0e7862b0c3612541cd855110920f3c4214867989a041c5a383ab06c7125445c83cf116905460e783a3074d041e1d381cf020e0e8c5674107892a363c258849707be00641be8b3d063212b400a8d75166203ac573855f16ba36645928273036e037425381cf06c617ac247815110522d3c0148079020e19bc32780451bd22ae2414c4190c36189c2e3882890870ee446943a786c617ac0e7849509150d8e1d38363039e313424b8495091a122c42188ad11520f3c5a38d8f1b3203ac2af8b2515ce2d7413982f510bd210e24a848d16b6209459e838b02e22b3a412c49506ee0dd400684a50659122624483b1077222ba244c8a7078222ea1d3c363039e1194626862b0c360e9c5738843091215444248395167a219c4128105083621846af82f11119219e1d58b31189a106c1dc83b7169e0d5c4504849916a0ee4462484386c622fc315861b0772154446d43a7989a12540758b47074e235c1e788c8874f20a40e784890222161c1d34829989a125c21d8b4f1a3e20a21d3c0eb168e186c24b862716ba170421d8b4f07d216dc4634363892a0e9c5bd8b3d1086235c45f83631165210e30581ce9053108446343a7839e182c0e7839b167a0e9c6268195030a22fc1d583bb076e2cc43ca88a501b60d6c6b78b4e8553125c24a83e4839f2d5430d8627092a073c2e082a910520bd442188d508da20b2421c61b0c4e073c2e08b5d0b6e364c5a74829839e188c30d82a90c1a2d745aa882904f22efc5734829892a219c430846910be1494413c3b910d10aa65aa882916aa125442141cf96aa12540e782a91092209c4c4c98908da11f446b4827892e12542c385831b1e10ec5a38b4f07ce230c23688269093073c1548b55092a0bd4414884391ae11d4461482988d6119c46442a996aa1254433846710c5073e5aa849504ce0aa40e78829160209d41348ae7164a05ac2b080e9159e098c1688b1d0426210c235884890532d5415481cf04ce133c4148d2c9a6b15842ca482984ce133c33c41cf84ce12544c488291602133c0e78acf02ae19e4573482984ce34d2154c26716aa0aa44148b011a6b09d40888ae69053099c24a84cf039e2b3c0888ae702ae20a423388268553099c5aa8c4d092a181c1798b5b05521614696816b051a2b3c58082191086119c41f42a98322125c313843b05522d3c14e829f1b3236a45a383ff166134b60c2818d15ce05cc0e78d2c844b02f41124d2d84ea2c025dfc6230c36) (ReplayFast.packedGroup 6 0x2b540f481f515ae2aa42e4c04d005e17222e9c03b06550a3624a83991ad900f61468d1b007905b601e828d02da1254246803d07460a32277c4ef09e626e2146c001051a2afa28ccac510522b1a146cbdb15a203ec30d8627051a17042a4828d15a603ec2da8bdb0c56186c2a880eb1592125c24a8a9f15360f3c549408f836a12ec342403d807a023a28acb3f088a2d22047cae5011e2ba428a8aeb0bda188c30d860d01f6189c28c84670b8216d454b451995d603ec30d8627092a17042da8aa08a2b000455f84e7807237e2047c001175e372455f40018002023c24dc39716f50a1e00c800d021d04060fb80fa811f00041d3828709ce2b8c2b78ad5000220a456c849b15ca023c57585190e1613446f486670dd22aa2047c0fb09360a1c2738ae3011e18ac0ca861b030a310c5708deb0aa22aa406d854901960402273c001074e0a1c24c8ae4850f126c2b78001007a0e9c57e828709322bea143c0fb10522bc427a82170976165c38586670dd20a1a24dc49b15d1100e10c8213163d0a1e32b8aaa8203125c24a84e6813b0eac080400181f607cc000409b8976299c01083ab00cb1c1435e805c8003026c03284030a2a174c000828701f612ec010809d00461c1435e805d0756234c57a45d395ee15be0f980fa8a2b00f404d44e7901220441e7880e813b01e425d80210cfe3532011c4bb15620084382870b0d7a199c02e83bb01390006015800117922bda000c02b00460a1c07d8d3700022aaa143c4e715760a1c07d81cd03ea2c0a273cb3f00620a1c711803100de03ac5a4849711a60d745998b510cbe0eac1ff88b6850f0a2c13380eb169203ec30d862716be170425e85550b6a0a1c5818acf0d161c042bd83e91b262d4226cc29d0e29100e032809b0806126e07d803d03e62c0a0e7c16f092a073a201c09b0432100c01e8af688070864201444989a219e201ec03d0db5100e032809b01d603ec315861b0aa2100c07d849717922bd46d488d315de07bc55544038a9213cc18c84bb092e125426983ab00ba29e43bc8a7b0cba1a0c1e883d397922be2000c8d315ea0d2c00040658136019424a8bdc875f13fc107410789aa134c5778da915e9026e0328adf020e026a141c4950c12122a083c31901f60a0c315861b092e12541c283ab0696041c1d08ae90aa212ec279854900ba28f43bc8a7b14f21b2c35e865d063a1954382868314e613bc28a855307a215bc2d785eb1b1e163462c4107892e294c517810715520d74571841b14a1041e0478195030a016c06580db0fd9026e07d8add092e36a456b88d3075d01960478185031a026c0328ae515be05cc08343af83de2aa2141c49709aa134c56b8da915b9041e57580fb0c36189c0838ae30b7e16cc1f98a8f08da246a083c10715c211140478195030a125414183d315ba234c55480db06aa0eba1e9c49506960eac51d4283811e06540c2849506ae0d7456e8aa901b622e2083c0790632125c24a83e515b6363c1ef81b7095a129c06e80151bd235d45548add00460eac02286530d7e0d4a032c09b011e06540c28495020e03ac032828307a6126c1ab835d01b6100c5958ab30756032c3fc84670ff9100e04d810700ca0a0c1e9849b08060fb4224449b892e10e2224c08f032a06141ab835d166a036c55e84478756032c3fd44038136041c032844505060f4c0478623032a061424a84e714e20ea426484019bd2036c59843d381d6186c31385bf093212545a98b4307da19a2141c107013601940758bcb05050ebe06587e68507125c24a828316a62d2c1f38a688507023c07d85b316860fb45a3406580ca0a0c5a080eb166e0fb4552808f032a186c24b81850c4e12542df843906ae0d745948ab101b6032c3fc878b100e20141d7811d0ba6112420084d88507125c24d843b1671019659280eb166e2d042aa80fb097a0fb418d83d3007e023c311861b071e0a0c34186c50cc20194264860d167e0ea42f68a6280cb2a940478195092e061424a832b1bd20d241ab8ab101b62ca401180cb100a01141a9840308020ebc03288070892111c26c4283836206dc3b98af716420a0c1d443d3892e13542698b0b1b522ca2199c3d30666193a547c495151d2c7624b8b0f1b522cb2573c1f515792a16026806e94d311142108a8494cf125c58b8da9166919a62228a8e820f026c08344cb956e234c59741079676041c45480eb168a03ec315861b092e12545ab838b0aa215245348a65079e297a083cb5901f6023c1d480eb168a2cec0478195030a00fc264832b09962d346f4835701b6041a265c3e914cd0a0e26582828137026c57343ad89fe14aa04dcdc71886023c07d83a9075a2c9404d8b4d168a299c5a680fb092e10b420d8b1d0cd22cba58ec497075622da533c497163a299c5974b1d892e19a66d488d3162207bc55b409b9886026c24c8b428137371c0478495088a2d1c1f3809b01962ad44698b2d075611d41e48a7d0a4a29ea04dc0791b8e0dfc0478195030a2c7406d88d3051a2cb457d83ab00560dac23b86d10cd2026a5a3c445032a061424a8a7109320eac1dd8b2d177e201a592cb390937126459d43ad811e371c1d484cd007e0cac6218195092e06146f5835701b62d1c5528b3716762ac45948b250196112422384670ff2201424d849d075a0ebc20084031af52d1e0478195030a)))) (q (q (ReplayFast.packedGroup 6 0xb740cb4975885a10d44ba49b981e2065a4c2c127053d202662e826f19d905d6078880882bf0b44147415d82ba05d40af496580b215ba4acc8d908462a6a4a2c9c907761f2a48fc17105fd243e1648894920b01540f0433185020cc2471c3a3016902b603f80ac8e33120c30646998d321c6246bca150762286a467c897085a289a45cc14d05c122de02c81de91670edc50d409981322fda3ffc7ff07621fca433c3bb143520462bb8103085e3182407c14d02860bf2404c2d304c51aee35d8dd2900b08343fec00d002601ba0a8c00b02a102b60b180ac8ff701fc0b180b48fcf256416389448fcb0b5c107477982e202ca2bac92d12ee15d44ba4777803202b23b9c10311c51d8e1dd8968873b0e746b14235846a151237dc08101611be62bc857713091ba602783428dbb004c10646c987061b722cbc4bb0b2d1b1e31a89de8d7f03546bc46bb886a291a113c46f044d07fe10b81fe86df12141b7468383621aea0b6c0f902d919e617c82ff02820b82337c03b07321d8a0ffc07709ea07fa334c44f06f5198e2d689e08ca319443f243d98bbe0f621a0c0570681197e0c3817f02e50f660a183d9090a117a32cc50106f919461e383c5076e1ffa2b7c4db0685014e0298196897f0efc1e383b70fd912f60898172888f06a40608196884f079457643d18aca098a1d3c081041d0e4e30c86210c190e2632085be869f12544e94335833e0562199c38307562952141c3df094e386a127c4d11b3504b61ae83e48213155c127409f84f609cc579409b892e1254433842680eb19a418b8185031a125404d8c4307a204245658b43000200a407c8021025a05cc5a681570506111c19a8b3910520ddc5bd8b1900ea2d440da82170726027c48389010666198a19ac4450712241a141c001169a055c315861b1166243459c83970aa20ee448c412d8c56186c1d3828307422ce40968b5082130f4462186690c56186c24c810915922d1400083a705060e840108b37169204b62a883ab0a9229ca084c4990cd20f441ff810901f200042b78acd0cf20e9c563865f1989042633483d109320ffc25e84970bd600840708109074229bc33c83b9150d04262f58021020e19a41e8834f093212f4566812d0d8a2bf413a812f00521b240848b570cde0e5c3288b3b07560cd2096c497156e04b446044bd892e06140c682831b8e05cc25f84bd0762243a25fc49714a618ac30d83ab07722cec67d8a64897b2b3424b809907622592223c497092a2414234891e87a3133462183d10cd22c4c6fe828d0c56186c24b83a50aa212645a28b3b16ae15241d583ff14f10f46589828d1886026c334849516722d345a18445114a19e45a88549075629ea1b3c3b912a50d8e1dc8a3681371b6c0f981f71bd62aaa032ca7307762022011c023007a07cc5774023888e2c34032802100462c3c3348495097a37ac556802506c62c2c1d5836714e212ec2228b1501362c421b1caad01f206540c2818d074e0a3458881731586036c0ab836286cf011418b8107092e12541d5877714de29c41a983d10d8e1afc00483670df512f62238b0d0042008c5878669062e041c58b84bd0aaa0d2c32c8b0b07561ddc51b835d155a12fc1a984f11c5d19663348317020e20a41468825160e2b0c1cb81b5162a085c27a8658897f00943348045088e2c342aa84bd00ca008418b8107092a1ddc1a98a710d8e1afc00486fb00ea0d9c1be8b0a888f008c5878c4318910f9624b84951b1e0f7c253832f801e0caa032c497092a038406f8b0d07ca2c22011c0231586126468d8b10804701940118b1501370e845bc40238002008404d8b0b0cd2125c286802318862c3433c83ff0a922a1a011c6690832186c31385bf00460eac53a409b874e019624c8b1080472c5c2d98b0e8043008425384cd09a2363c0118b0507e22be2011c6690042129c6c784cd0fce132468d83a700ca0fc404d40218cd2008c6f48dad006a1ba43818d3b074e2f24197802107ee0fac0328c4301372d045698b5f0432026a010c4bf16722b2c0108b5080cb12fc5648b37169200861d5806500410cbe6ca8afb15f20fdc6218b04804719a40ca8497030a125419787731a760e9c0118c4307be003c19687030cf20dfc06d844703ea2b0457b86831605111e07c8d1d15562a9c5588abd157606c425f82190dba1be2011c0f91a3a0e9c2238aab15662a9c1f88abd05060e8455d82190045111e1d38195030a07d45608af715f2036c22347738ef21dcc1f78af903ea2aca3f3c7e716b20fc45a247e787f20fbc5a5477998861dcc1fc8ae716091dce57e81f5156d1ba63748c430e162d641fb8b4c8e170fe41fa8b528dd31ba41fa83ef16851ba65a283eb16990cbe19786db85120732197c041065619a41978c4906bd1a0e06583ab0a921ffa334c66911a61a0a362c2891bc9008610c80208d7b05ac4e54685952a231a341c68303e62bd2341c683094600ce01981ca8d0734b40f98bc915e9000e26680028cff0d7401a8a848cf318ac30d8550820f19e401e81068cf319e426984d5163a04bc313861b0b8e16e424b88cf0836231a33cc4d509a6195c334c1f7092e2abc6d48aac820f07cc24b81068adf17ac01e80010ade235c560466781020832330c4c71c411976538847514f91956210843510c9194e06a8da48bd700f400080fb157e) (q (ReplayFast.packedGroup 6 0x248627d852a91f3188430a855080eb01d407d48cf88ee119c47c450388ee119c49042358a0608d240dc5a7103522de2d689848d5f138c45b436f8bc60dba2c5c30d0d5d0e764678ae90b160bc41ce8625006a01bc02687230e29279658a89e5142d2c5615582c513ed279615989e495eb049c21c49e395ea0acc16289e295eb27d41558a0e9537181c14748cf8b162d6a392c72503e607b46384725996a0794667458b873a0d6458a8a9b15ea019c178862517921c9438a8a9f0cc6123414d82570b1636ac18e8a8916f6233c68f8ba585860b144634b7b974a0e444b2cc1b03e62fc22c5c6210c3209145bd858b063a183423289651abe235a5d2ccb703ca334258ac35d07392a2658a8a89142d2c5616282c911152a6e2a68af505e22a6c2938b15048a2dee3128715153e0a6c12b89a69537132454d4b2983da07cc6394a89858622c2460cd1f151210d44604955907e10cc4aa496f907e108c4b74b1d883610b44204b0d92b60ee44b04b0799822c1c6124abf878a0efc1db8a549497004400b806e8adf013c2b7496592b2347c4a9c3b914ea10d445a47e7809a2a5222ac08908aa053a392c0d5073b1c941ce8b0d0482153429f853d12a61f9c3128b1d16511f9e3128b1d12ca2e8c33182eb151e292c553827d157e1f9c110c22116f5254e5868725179214f429f835f116e2c82392cb5b161a0e7412085f30e4a2bd438a47258c42189457a854d0832186440d829f0e4a162c18e860d08ca357c4a982c917492e9e1b688e2974b285c1d88a1c965318945948b20974713740ee49df93be231420d88cc93bf10b44ef4b4f93d60ac444a423589ba08d2586caf505e20e743128b4e86cf0d9c4ab436d961e2c341b68b12961b08645864b89979a2e8c0f48b9486db085c1b64b0f97122c3a586c1e7161908861108c81042e2fc25cfc21319912e2610b821917152dee6708c1d042632da5bcc3910706304a471c8e319aa33040f38bd891c7238c5cd81e9174d238e0fa88e296cf0e542804b5d821e0a3a5a7cb150be62d3a5adcaf508812d561a58bac9143226c45049f393e628ca27bc07b09ed0fd61f583f51a112d1e1fb83f307d2314a58fc12708750db61b68bf48b0732ac61a83f1197d103652f83b914a10e761ce840d1792160c5904ac5994607bc63748e396aa31da2c1c03b0a7e188430c81bb152a2c7c00982f511c61832206c54d073b0e746ae8583081a0e7431086191a7618322c1c2810b062b14590cb21168e2e640f68b88968f07cc0f28ba4964307dc0f581f118e92b1631281bb09ba269c54781dc952b13740ef448d89ba08c40ef440d873a0e9454d439d8b161294590862d0c4218ac30c84c905ea183406780d7162a0e7418e803b15561fec0cb8a9506be1234567840d08c52a5601d8b21063a093c17a8a950b160bac2538ac5168d2d560f78cc0958b1894147898515892d3e14f8714968f2bd421d4b33801e38fa598cbad03d22e7a522c5550af90d8e1b18a44965309f4592c29b0e292c860ad80a9114a2c842c5832a9643188430c83a30c192c7e2c58b1e8e4b18b4310862b0c4a1c9258fc5831b5528f61d88a3c963b161c1c44b179b320a3a51aca31085628d258ac23105e20912589cb1303de07d46354b13990a079c663477d9a3e1df2587cb67042a2d8a157c2af10e92c3610a8bfa960f084c67446ed96e61bb45cd4221842a0882574c6190c4a2ba2537ca6f084622d23bfc12b18651df63bf84210ef92b762b58adc941b11b452e42b5856a279a505c6ad0d420892467c8cf086a2c1a41dc011003602d23f3c7e710750cd609b846d066922ce4598a0b141922ce1e288b293e70ee451749f193e60ee44f84b0b81d2043a584c1fd0445282e1dc8a0a960f10ac4474af58c321894577c5870b812a265448423118d2ba62c385c295af028c0548d2695532aa468845f382fe063c06d40938ba204d404985f2958b2b5c13249e1958a2782573c7c3076e1efa571c3bb14152b863978ddc90d712044354adf82d206ba56ec0f507c52b6e6c384bf0fc52b661db880291370f1444d48f188fa23c256bc62d0c5603b44dc495992b210d421088cc959f136c1a34ac587820ee452b4ac390f60abc44a4a27944e37ea55fcabf06aa0d2c5da4abf979a0d3467b4abb834e067c0d188229013202465a4ab38cc6292a46bc8d707720f0450845018a020de2558c07f00fa065a557c50304192ab60438196918310844604aab8016004c05a4aa98b6a344a553c5030415226e1dc889a954b10b4214883a951f0a7414d812303bd25d65478975108d2a8627c852a953f06ec0df829a953713e42964a958c5a18ac002810e952700dc0874a8f885625d441f4a878e9212da0b2c1650169206e12b829c8ee71dcc419883f020a206a53ec55f0b2529ee2b985f09437120c2304159882a286c207409381260562536c5790121254e44683b1111523c64788de28e43049c390495192a20efc1db895a92a3254c1d8895082bb03fc0ae47b987621ee2534c2d1041526461dd83c31321299e1298d4094cb049c15048df91e217d23b9ca650ee6237a532c0fd01fe24b2529c6190c4a1702523c3c907721eba51dc2e705e2098a51bc63508ea127a513c2c7055a27fa50dc12107c52856230845b028e0f824f0ca7f076229b24efc423150d274e00281289397) (ReplayFast.packedGroup 6 0x1bc21b871505e20bbc3bec58d16b91dee63581ed19091dd614c8a8f030e187c17047718846357a3b7c2410e291db65fb81e918011d7657681ed15fd1d560f680fa8ea7168421b84708e9706ec0de81f303ca2ffc1098cc68e8f062c668474588760d7a39bc19f0e6d1d0e3248b78897f12fc517473f828a342239ec28b1b851cee07889c28e73176c50d41b1823e06c2063c21d029a031a39bc63511e11c360cc886a87eb0fdc1fa46eb896a12a425984af05622a1a351c6a30dd5173610e8d42897b299421d414d8e96053429f823d047e12f439e87390762069c31f873b0e1a191c2a884c50a1a1d1c18086b50e1e173423a873e8b9b378c2e687368e1b08fc11e8739058a1d1225ec74b029a08f41dd84bc898b190c38644bd8eda0b0c3aa414d829a12f43b883b90ee912f61e083b10ef5120e3a984230edd05360a684bd0792120a25ec14d0e860eec3bd448387721cf20a6c75d09061d2c11d814d05f61d2c06184c50c3218940df84a9037602ac0d480db1bd2171c59244838eba120c3a580c3098a0e740a6823b05ee02ac0d48143003a004425e475d8ebe1df43ae4ced873a0bda3bec4a900220cac3a580c3098a189425a835902b21d2c26286190c4a06e40dd85c70efa1c923afc4a900220cac1ae875d83721d060dd8b208e6f1d040a687368e971d2c3af82b10eb91d7e0df81bb18a61d7c164874a983b18cc60e414d829a33b22a0c541047105de0fe853702ee152a684c25905c131c60f781f518e134063238db899fb08a4122486d90d214444364cfb8b7616f43174cf78b3e1392676c1bf037a179c1704ce988c611742ed849299c7191c2df4ce18b4611c2587c3ab19452bbe3208aee8d571aac6ad46ed961e1bb237fc5a3053d127e31a849e8a730c1429c86fe99a306343174cc985160bfa629c5a30535089e187824a827f11f40cf86350836089c09f849e983b14446f14b7b997e09b4645472f84a6094208bc78f0e5e03c408b4b798b460c2c14e829b0322048c246862e905f249c164882e96b310c421a885c96af16242e24b4d901e0b6c692491788d211ec239891693d70cec718841289f313e427d862e9397157c2ca47a187921e824d8c2931395269632085c68ec71d8c3d8458f894a163a153c9a513d60ab415389b0968b189430c85c6967715fc2c284b68f970f0c3e54b2f996a16d465c46e78c921b9a4f5c869054622524d2c9a510f60ae44f5411582de0452591c4df0b420d1a209c5a108250e7e1cf8e268f7326443dc427d850209f4661488f9092223a58dcbf502ae30da588c3bb11752bf62d085c6800f0c9c0038324933b0ac44ce4a658b5a2992572c5e505c1022e045850904192b862b183e2959b113c1f14ab795c23502556c4a50962165233ec4970cf928ae2b2826493a708bc0ef49c385a609924dcca2711b1243e34b869c909321243c583bb1169027e56a809f1609212612088488d33086c34c854a91bf128c25685948dbb07740ed84ab0db91cc615f88628e3f08240428aac8dcf168c2e345e38986178a371c2bd05920242353cadd1bb91a961ae87cc8cff274c0cb465b896612a42984653858a243a327c8d9058628aa1c2c3851a01178e01582190bc5132e5bc8c1d070a33f2262c1bd16f50ca633186af116d0b2e185811f137209462d1829c8363095414c4041808213441944043920611f4531402380462f2457e4023808603ec01181f503d200b455b8653162103960098c528087010c07d80df83d201d2021c043163608541098b57114a2b32021cb5910522cec26280e5159a086403c8b5709fe09ec01680df10522cec18c86e70362125c021871b0dc62c446d4871f165e0944353865b01f60114398867f156d010e4148b3b06321a9432782510e3e2c4402380430995094616582d104a22c8a072c8df0dc6039458848df89561b8c58882290dea2adc0fa80fa8dc707a407d44c581f62b940008acd010205ac0fa86bf156d037e07080df0dc5008e07d81f503d22adc03a802316b21b9c329802104f613142d9867f8cfe2d32329cae50002194c56646e78aae1554371cb2305522d12308c63511bd183e07083f10aaa0f5a0e9c47d033e074a225c46f13851016308860f079e101422586e70dc5052e18685430c5d051e0a581468d731ae42f7472d86ae31ba294c4c70a511ae639686b91a4133161408d4098df133419246d5898e1b52364cc6f0659051e0a3801e8bc71b246a345df8bbe178c25b4c81807e0caa63ac349088131ce11486ae98df00d41af4c61806a0cb236ac4fd096d1b0636a86c08da7153431746cb8da61b2a62ec6470aa12b6e0278ada98b30054087406d806a0d640364c53801a01aa624c08301612b6e1ac806e945f2b6c6c383bb145d30ce18585a30c5d0c860458320868701641a14c138b4217021a1c4e30685018e03180610f0529b616c8ce28ceb159412f44c5898a379a2f8c57314d9158e2b385630c5d0f5669185f0821315742ad862e817b155c07181090cea0f5204bc0bd012d2fee2cf859d096d175e3238dbb0b3a15fc2e043898bb6175c30f8437071216140ac833b1acd2fc6321855097bb168420a4bcb89fa0df25dfc4df0c5d2ed61d48baf89920caa5bdc1bb04712d6e251832a962b131c709852a95d3157c1ee4a17894612ac295406d809e01b24c2c03f064d))) (q (ReplayFast.packedGroup 6 0x23e047861b0322189c19b85bf0c56154407d809b0a922d7c2d989e08137023c30d81910c4e0cdc2df862b0aa2125c4ac408f866e040407d81070c56186c2a888d30322125404d8b53165a2d0c5a883170aaa15241998b3910520a341ba8b19159613c410b808e866f1a94080408f811e1c142cb402b9a8e00ac332424d892e29ba0e7c03d16a22ce42f18aca831b106c216889e830b290c211889c8203125c0c2843b1182040455a41858322186c31385c0822b03a408a40758016077a01ec18504ce03ec01e82790eaa01d439a81f7157906160c280010046063430482670bd609d41358af30ac213342ca418d831a2c1413c8ad4831b09d413b8aea830b189c30d818d0b82364c313818d0c3606142e184971181063600081cf004506165a9827715f5027e1ff809f0d8637ba096c2bd056e222207cc2f30495027e1ff833880030644000404589ce2c82000c00108ca188c30d860d09360112000c00101f2027c42140f988ce125406fc47708ea248a022c001008a037c07c83ab025a119c23b8495076e23f207cc0f908de061206fcb4107da037a0c2c49508ee2442096c12d07da0f9c59a835716a5037e59b80eb01bd04b609683f301be03ac5a18357165504b65a58a99166903e624a84671221037e1fc85ea808b000404f80451085027e000849508fa173a022c75d0a4a01142368514808b1d74292800112320ee448640018eba11940c2818d000205cc05580f9032201140b6809f0322037c5a082790259037e3ae8465031a061400081730322186c311839f0c1a037a0cac7db077628620c8c0fb03da01d204fc191032a03e43ae8465031a061400081730156093404f816c849b06440ca83610eba11940c68185000205cc0558495049a209459e424d81f211940c681850002071c0b9409f892e12541ee8d39013d06560968465031a0614000817307de011462184e715f1011609680450e1506460ca80f90eba11940c68185000205cc0558191092a119c12681c30f91093623380f9032212541dd81c3138d065609680f90eba11940c68185000205cc055827502db27141dd87c4825b00042f540f985ea03e206ec497092a037407083df169503e63ae8465031a0614000817301bf02ac28c404588ca06340c2800102e61d7424b84950bd60fe41f78b4b05520f7454c83e507320e940968b270aa62cd41a48b4116be2af40db8317008a03ec27983ab0976041c19b4001832205b4075816b01f21194311861b092a000406f824d032a1334264860d15a60e1c5684195832a12645654195892a29c40ca81850801037e07580f900022b2456080fb07da037c56942bb801a0064089424d8806119450541918322125423a8467057624bc126897f05e6252215dc2f50cb909360c884670eba125412686ab057625f2355c49512ce18ac1dc897b0a4a3172126c19108ce11d424a897e832312544b8846b12ee0bcc4a382f5125a18fc1768941034e0a8c49d81910c4e0a7412686aa8cbb11d4233897e8a331464233846b14ee0eec4064519892a14641dd865c8a33201c23a88128a2b12545468a708807146428a882908062c0c10b8af08a2b145410c88248a332b445608ac9042a111428c482595ee111457c475d91e21d7417a896e8ebb12543ae89b3120e257c412409f892e125407582a915d2027a412c8f10eba1194311861b092a209412789c315ee18346218dc715f2240c56a495f941a119c0e1895e941b070c4ae4a0b830a06340b98bdb01f200024e1c185031a22944548172936726fc23389bc92df1d7424a8906915735c4455842d14b5241e483847508ce29aa483ca6308d62972481c44507de2972478c75d092a21ae4358477141921ae483846712051df625884a70a591dee303852e8ebb20941c0875d071e229456347758016382a3aec38d07022cfa213c4270eb91b4e2a786d28ed7147429184b68ed3147c2938bfa8c27108c1dc86128ecf00bc49947618b12160425b475f850209822d2c5a50242104238cc5db0e31198633085508eb707f45058dde827312140a181388eb32c744b7405380ae014a3abc9b302e504e60d481388ea301146c245a5881e198c2d28260866f38bc19b474f956e0d0c45b474d8146036a3a4c03f1bd9136e26d8bbe8cab1954048401d803a004408946eb8e9206e4375474b968a31723a4c1b90eb212d43a482c90eb512d60df81bb18a512be5f38c77042e31aa241c14d043a06fc0dd84af037a1dd20dcc74d029a1d2c0fe875f096a005c0dc84a9096606ec0de8011164201ac06a848304820b8c17887690ea214ac2118220890706ec0dc87250ed6120c155874e8e9b05343a581fd0ed61d5c15882a50e991d3e3a784230ecd1d2e3b08011002e1dec03580d50e951dee0dd81bd03722c4c5988b8a8ed7053410e81bf037612bc0de8c5305322a3c0c3861f05c21dac16487508ec306e40dd81bd0ef51d5e3a782bd0ec112d600b81b90376004459084b506ba01ba25ac4b5037606fc532877d062a2bf443586e30ead21ae371874e8efb004400b81bb03722c8403781bf14ca053410e877c896b06ec0df8a65029a087400b81b900222c8403784b50efb09143a98714896b21ac18a8afd09691d5e1598756896b0bbc17884b5037e00740dc84a900221df2435c1bb037e299425a801d002e06e425480111642) (q (ReplayFast.packedGroup 6 0x190c32389c70227286c37640e981d209fc08949c78be6136416889c70661289e0f48b9e85af0b5c01a8bc90482185c3238715153e289c1ae8663145d289e30b8a26945f28bc4608cb6945f23040f98d1485af191c120823f0a8e0b5a513ca85145d259628a82fa85af2f2430b86ab12ca1b3c29c803501b21c5451382d706ba198c4608c0c944f00d406c8bc904320b5c1ae8a271929259601a8bc901161c544b2835d144e08824b2c617150a1c8a02ec39100b91b3e38a80350d9e1c8c5ad86f48d9f1c545e480c906ba198c36788c112c91b3e10c839100ba230464f42d78c3a0b5a03ac1c90d9e128c03a4a5b894612b42c6409d97fe027460b46ab94b629ac5e486ab198129ae5358a7b97920d2c537cc9906aa2e3a1a5c34b069a2e62535cbc90d971b2c29c834b14210cae252832a94b7070452d853906962c1c10a821909ed296e3658a5714b633e41aa8bb894b70d2c1a68bd894af086452b8b7106962da252bc355069a303a365c3490ffa08342528dac89ef14e41a58c0887970eac1e586cb09ed290e1c1809c8d83337413d8c3e813b02741d586c0941f0b241618a0e945f1ff4066445388a6123a515c3291181289e33188c0836f0c2c25b8813036e2a3a02ec3ab00ba1b2c1e54a1b83ee07c45838a1197ea085c6424a0d84121fdc19842d780de1ff402482d70411282e65a81f7172927ee590842701d607724fcc5fd09f614c235ec2870d792786409829c939700fc5d747e5810e1f924e3c1a905f51c7e0d48163014e073c38f45e58212164a2f0c2e10bc217924e1c0830a151fd63fa8330875f36841d7866d017e011a2dfcbfb0b7d26e630384c711730dd429541e39b7a17042d181e285b3141c16c45e78bce22e24dbc02f015a0f924d9c5270a3e204a4d8c145008e03b417049af896612a429547f780261fda16cc2d9041525fe17082fa8bd304e42f444478c92111a4bec49703b525ee50a83dc92e3146c321896f8a4217f44b3c813011d257e30f82d5053925263b085c0928333b417d493b8d9e07240068d3e9267029c38f492f8b462bba496c641046d246e20c8ab2923303ac0f04911811e03ac40981e092070c446628da88b4b35542d2467d8cfa16a425b40298052223c2118a2091fb0eec5084029885a00a2478c1a30f09234e59d8a528bcb179425b489f87721fe2421c24d07c304341f04829952e11f448d482588ea249a409c5ab0b4e12da403cbd9175a08545cc47ff82c20cca230c14708c1142634d83c30ffd081610e814d05a208143b0828e82bf14246c1876102bd2006023867d02511fde00c8128875f0b5c04383ae8feb0b5c02347eb8bfa181404747d58cce12946ae478b8c4e011a3c1cd650a611dfe32387610ecf2fec2e0475d8c3e2bba3abc1d115da06dc14a8375096d059603f81648eab16b4093828d14991c7e0f0813d1a4e011a385c3b70fb11c1630f86150b810d4e1d583530d831b041e546d38fea1fbc2b987f68da32fec06e46c39a622ae2355c34b19351a1614680b08cff11c42e284c717f519d606b80cf008d199626689ca820b199433a8783020a1e0233ac0ff02061e62332c78b0f8a03f43cf465d8bd6107c42e40f78312063c07b46579ace1832317c28d003d18ae5ac80908beb0f142fa462781da04a2311ca27158626e230dca1d055a27ea2fac3b713f117ae4d78865055a268a015c219005515960db82608a3314641db8519078a272222cc45906f914e62b285391822084c66d4539842a086460145058c6a14e21bec50506f9115e22b87468bb32b8c3ea45cf8b9e0f1c56c45cf8fd60eec52045c38bbe11822d9c5db029d165e0a383710119162e32485c28acb2fac64d821718f5158e6418bf3042e32f228cc9b7077226d228ac149028a007a27ccde101b513ce29b8b0889e306a40c8403d890200f226dc573090217d2063c0c70471126e114808a892f01540288046892b0b74023446f810e011a223c5a30b81074e2e881d286ef0de41bb850508bd100e2638e3d155a156c2ae83d10a5510062d084370b8d014e0298131025e2dda029c77f17290006000805287ef000449943e580021d9a1efc00109b50f4e000875687a30004369439f800233ea1c3c0010ce90dd600084f8867300045704337800226c2199c0010cfd0cc6000871e862f0004515414b8002052a165c00105950aa600083d0851b0004558424d8002158a084c001021108de0008c32839f000422341b7800215920cbc0011b6d06460008dce821b00046eb41078002162a024c00100910406000823681f700042ec40eb8002363206ec0011aed026e000810c800b0004002408f800218ba023c001032d00f63188a7a8053106c44840238c0e3322004c561066100060808001004600d438180088043200452b83bb0fe9002604d80010046023c1d183950012073c5e48afa8013002401083e90136064430d862701f616fc2d98684804300240008023011e0e5408088d3032218ac30d8497166a2d7c5a083ff075603ec2a8854914f100260008023011e0e541d1810111a6064401e8b3516be2b4c5a08b4b062e0eac03c80eb055201741268aeb164e03743688029036e03ec0048047004100f604d81910c36189c01e80eb01f617ac2df85b307ee1a1201ec0010046023c1ca83a3007a2d2459b8ac90bc60f4a04dc6570201) (ReplayFast.packedGroup 6 0xb7e16f80f104c90dc6290851b0a9e2fec3b385f707a10b6e263858c854313fc40241398616349c00f804701e20a8208dc4c706e1015e2d18375129100e612085530e82015c32380390272148c28e87670cfe2fec08d85470aa608fc29284390a720bfc17d828114ce0c242f383d1091e04fe16d85051641046e375803900ae04e4292851d09aa10642a987530a8e191c11f852317f61d9c2b6853905fe0bec14083090bce0f442e5859b075e046c09f86c70ae30ac44f743af9abe35f42b883ae8b370cac39743af8a1a18fc2f783af152211dc49145398c8e00e4291851d0ece2fec29280ab030615341e8853902120a2c17481ce89af18d426b450583b625f4005801301ae2f2c5da413f9126224444c813f1045046e55d89e911ee288450c888f14522634511811b0b3604dc282456f85fe0be40a08d7f1c79154e02b8647007204e4291851d0aa6292c5fd843e8aa7015c09c80390a3a0d7426a4547847e00e4291851d037a19b416c8bfb07a114e637584ef88061d9a26ac6eb0cfd0d961748d57091d04e609c88a5007106e61308678828b3864591413980ae05140bf813903520bfc17d872f037200e45808364828b06e401c8139160208fc0c18145164112864fc839e837300e426a81b887a71cec3c540239a9e2c0432d84ef098e1b5414580230e7a12841a38df502c2065c1e944ef8b8218a42d187ff0907001408741b985ae00e209cc0390a42015c28d86070c8e06e43b3409d922e21aa02bc09d0ede04e402b43af88ce11b448e439b88320d7c48d41cf8bd20bea09cc0390a461474292830b04820e6c409832b039e27841e882d51a4a0bec17c827f02710e6e0dd81bf09060a6417d80ab0be5073e25b832b039e2782195cad70be5073e40d825b05f105160ef800b028a125a02bc2410ede027401c823f0372015c580830b1642077c005801300aa05146d081cf05fe0bec4af832a86e304242c64365847e077459041458ff605f204ec0390a9e08fc04e87e90dea128c07589f9072e05120dbc6e306ca0adc15f8896828b08fc120809d0fd2036406880390a9e1bd4075804d03b606ec2a680d5094627e41d780350289027606880d501b200e42a7854d048208fc04e85250a3a148c277839b0ede0c2c3758813053e0f4409181b70a7201a40a283711a4a0b5414d4539853e047c0c3830b0ffa0f4c17f82fb04a60a6a277c039013a148c28e80d101aa03642a7854d048208fc1d780350ede033637588130199136601a8ada875f00e4291851d0a4a0034009801900360d1c33687e505b20ebc047881310021fdc2d4876a813b00e404e84d580d2383a0a2c30b00ae007c6938145008d0db60f28cd686cb024416482c510b5051609e814505f50d1e046813d02920bea16bc4c91bfd027635d84410e49015e185854f0a9a146c4b7404f8a7e1f9a01cc1ef009e015c32382d7007237e42e04057809e07bc11f809d0d5e0b5c6ae84a30ede22dc14f8057068d0b5e02780d505ad0d4e01d853283df185c338404f9792013a0d9c36514c1013e16b81b30c4a02742b7804f06b62b3c5a2876f024e08fc04e86af053e1dba0d9c23f013a06cc0f7431989560d1a0d9c1b30aa2191c30b823f013a1abc18c835b0ede088414f812711810d2e17d82ff0657094c17043198aa202745ba8647047e02743578241116e1c520d9c09d06b206ca16bc23f013a07be3578b208367027411f86e90956201204ecbc9047e090416b8551013a0354590862d01ae2a5424b80131746048c0dd80cf0a7a189438f894105a62a3a04ecbc90366027416b8551047e0c64471409d83660b5c2a8823f1792027429c8aaf00262a5419581ef04320d2c5c7432b981e086464c409d847e0b5c2a881b31792027418cca9500262abc089409d8a8e08fc0d98bc90632032404e808b06d90276195809d06a6290c5f681f516d5027604e84bb8706305a1a9cbe703ea2d92195c2191436271c1a986ec83df2ff40f78b688633295c53d41b383662f2418c8b07047e0b5c2a887e70eda08fc16b85510fce06cc5e48319160e0cac1a6c1ed18ed0cae5138b06863308fc16b8551155e0c643fe835d16890c6616b861d0aa106ce11f82d70aa21f9c29e853b0c4a151c1a68bc9065614e40de808b155e1aac2d787fd06ba338c26684b70aa6136464c8c6d192212ec0d984d5063213ba355c2d70aa20d345e485390c3b08fc29d853d0c4a09045348a8f0e29136610c8c0f03d22ff21a6c2d70aa2189421f823f05ae15443f386250482151c35584d9069913de10a821918110d3601a8bc906991366312808b0d9d10fe2e08deb0b8d0d3638a88b70e460d7419bc8c104410cae1a486cb042a086440284f685af0b5c06a832b066e07dc5e481f119810cde5ec8bc903e62e6a195c23f0482185c30e86430c8e0b5c06a833706560d3421f8675145e136221fc43f06be2c7c38a443f979200ec0dc89e3024e1f54693891b087e0e0c0418c9e94d700145494a2f82c60b4c17d47d595ae2a221a6c1f1042a07cc5d6433781ae033c19b434b83de31b219bc66709561f546f98b2103ba0cdc547432b869200ec5e4834b0656199a1a5c34b069a0854537434d97520d5466c434b869a08541a5434d869a2d521a9c38306a5286e02e8ca2938f01745c846ed958a2e4216bc2d7179208fc12086170c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac415f81c30d7613ac0308b94825b171409682b7083d04b609686e710360a9415e88708bd7008c3df44118dc6228c15f885c881f34cc188840f082213844824245860e091220fc6b108510ade20f8b451b020adc413824b0c8e17ac23848278c921b9c2e385a112110ade15282bd056e209c1258ce110dd209e32486e70b8e1684413441f8d6210a420f812d11232c846c089168853282c0f881f31799107e20f842911f9107e35882a5057a0adc5908b451b02245c437892d083e224248bc6490dce08ec2d44891856e0af4152886f048622440618127047d112641984eb0dc60afc22488a300c301843c9444997a209dc13c8b9508922dfa419c6e3108e0afc41944eb8dc6008c0db81c3057e228c46c84eb179a32d40f5823b121701d466749099212107c4324909884a0ac44d14827857a0a94438841f10f1206e4cf82b110b917ae11b85a10bd5201607882628cbb201441345eb8bd6109432e430d8dc60afc40d4245861a090e122824281bb168c4d380dc8dfb12c437e48fd8866218a47bccb718be09bc67748e587860ec43ec48178a0215423dbc9910f6d1cfe40b83b90792200a2a3c41b085a2342170c2e10e7e151a1c4c5a1073a19041c4808e91c70ec453948d78dd614ca334c4ab1b22150206ec66901b9233e12181a1049509160118244915f35bc54548a78c9a22e2450c3b712d11e263c483c9162104e62d1813888bf177c22f489b8b121b2244cc16902c6011a44bc76f01212256353843a902f205c1dd8a8091270b24158893e91170ec44b440f181da03c2444c4190e6d21ae1588a0090bf14f4272483981d61bd23b7c2c90edd208e26383750bee14aa334c1d719ed09ce6178ca704e6321a32cc6591045115e33484b115990ce622b8338904f24ac16188329047217c16189ac90370a9443e4805857a0adc41c4801857a0adc152886e8fff19042e047fd911a0ee444a47e9904e218232cc2bd056e222a209c3db08250df61be8659046d1f7e450889b076e22ea34dc69b0fe60eec52a47d7957e27ca3eac9bb077227023e1c94507920ee43e1457187622722096c12d0ae226aa3d6c9c5077227423c8c23712311e263c883b90f111e2e15b877f857a223a3b7c2b310ad1db63c383c9115d0c2e18585a306e91dae4e083c90f811d9e1c8838318291d7e32087668e9b0c2c4b3474185860aac43f473392960b0c42246538e661312327c6530c9d1cf61718d828e77122416188d68e6700a416182ab0e47106c43c41c9839224dc1588838898b13144f482b1111d0c5e32083168e3f2bbc50b46fd894e14aa376c91307761e8a374c90907722402049c19901fe120404946cf9a4a03aa365c00f1b2d1b1e1ce87ea8d5715843af467d817e1d322b4c19f0e65113e375876a85bf15a416f4395889e0e54252837b0032129c1f146718dd612da075c1d101d519b64f58bdc8cc32a7c526465b8776229a31fc8fd0fad18763d683bb12b5184616487de8baf29441dd87ee8b7f04d46024571858621722b7c29d153e349a14cc9e103760a6227fc4ab09e3004c0ef44ef858a0b0c45e40f181e2011a262c2c3055621da250c6470b81109e2b88898808737440214339821a0ce2021c04308ea11dc48543af8cfa023a1b2c53f17450c5e5fd85bf0bee023a150c49703bd090605080a7003d08fe17f84f105f1072616182ab1069060e5528954828b2e246388ccf03ce32d209fc1a90156036a01cc28115ea0942011c039048204f401181830c8e08fc09f8145164207242d185c1099a38dc18b41c983061bac11f81c8828b04fc0118183084e191c21f81ef05ae191c3758241047e0a841b885230a3a15bc3b3413f8046060c21386470dd608fc0a28b210392168c2e084cd062e002c091832d053a04fc2b08daa862f077c54a84ad0cc1072659084270c8e27ec5d181dd0e0a23e42fb813f1601060e32386db0392294c5eb41458ea6191c01186eb04820364068873500ce109c21f835d0c3e07bc2ce85a30cfe0dc41e984ff0cf104fe3238551098a147429184ee8047008c1208039027b04f44a682c3108d04f616282c91071015e09e8964804700e437586470bd215440a2850d0482008c18582370b460dd402b87051b021574580856d051610640e782e91aae2aec47286111abe253a011c6eb0c8e17a42a88145048208fc01183170942168460986db0b120a2c2c083af0a3a37a40c182fb06120d946ab813f07a1128637586470bd215440a2802308720c5a1d7c42709410c5e32380390dd617a42a8867f0a3a25420a2c5d70b3e2bba011c14508321d4c32380390dd617a42a8850d048208fc011851d0a462fec3b3877f0ada0a2c2c0861d03060bec55d83091aae0f442e583af129e251c467861083070ba405581cf0306023a011cb0103ba0c5c17d83090942008c316cbc91641008e6a780d901aa03440338069179e008c316431785d21a9418b86db16410c5e2e0862917921324196800f062e22a4147462d8b820a3c31483d28c3b1bf41ad84e48bd314ec29e876114a512862c484a0828b191c37585c5168a11c45ab85810aa2167c3b581450d9116a60e881dd01d72bb4075459b82c619d22a9c3971c75151e044801e8a73283c44482c5114500e65e480388a43074457680d70cea2b5c4be4505828e117206fc46701bd13560c3808d1a4d) (ReplayFast.packedGroup 6 0x13de5838a1109ee2c1a331cb0d0782222a0d3ccbb03ca334a0d2c1a70349169633185a48d571aac1e48866834b069447846bd812e1c743f645658d7a15923abc37708b91d5648a83bb0f491d0660f8b6f03ea2fca398c5ab02950abe157888c8ddb1cfc2b980648dcb0dd42a246dd8a7e2a5214ec5a3053919360ec86608c6f0ec41e187f88c3718e431989268bbf177c5e981f3172d03de11c80f7018d120624080648a5338ac29485bd0b760dd223cc6370c9911a62348479152112d625a86dc856b0ad430d469b957e1a6a22cc2bf0edd043e1c68766818b031408744138242104a044c08908b10d1e0098346837b06a4499415f837a057a290c1bb0a411b762d189488cdb10dc33640df81be23fa032c0650792227a15ac2c70569195652387628c7f204c14e44818c5e120439f462f8dda0f2432a86ec8a07140c23b84670f411126117808e853b112414e44278346109a21ac62f0c7d0ce619c843510c5169e25685a7151d18a630b86288d9f316c68983f11a0910260b38161009109fe205840904fd1af6184825c828f051c1ec4431886210cc45846ab8d561f7235dc799079223ba35cc82908ee209221ac43501211086210843510a11a6e3eb83c114791426284869a8d570ee41e487d88cb7293c1dc8a408a8b1514047465587721e722a2c0eb0a89194e36781de850f0a1c1bd464d93aa11ac4e7463f939e11a44de463788ce11d44ee462f88e6119c4df462b8286117216fce1f03ba25f416f80ea88ab03cc22a46298c3e189431483ae8bbb1dac1e087ca89df2d8c0fb8bf4868313bc50e82c9068116ce0ee80eb0bba074457681dd03b625f40758013002a16ca2efc1f103ee32ea231c00f003234fc0e543d98bbe118a1b7c36f07b212da2bec5130af911be042846e8c23003c3bb45e98e62231a2e3c5fb073d0dc612283708a2f1bac29d853d11a513fe32386eb0afe16146dc44f58bd21542276c6370d7113ae3cb83bb11c1137e37585e918b913560d2849e873713d41cd449585c60c32238c441000511260c784d48857189c24a4427834a067c3c0441f8cb61e1a186c30d112d103e1518878836706cc216842b11610e6e261851703890d0e1a182c30c210d0e3c282c50f250d06277888c867f0cfc13b826d17190cfe5d8826917390cee472863e831b002c1a24185831a061219cc42b012104c600a8130851b1d042134255856621ca10bc0eb0541073e1a181ce8237091408d4207997232cc1f68ca8830731fc5f78217195d043e10382388007000c087406185922602001cbc900c2000c12a841f03050a2641e884484ff0ce40234255800625d2119c893108e0acc41a40038006043a0e7c8b7067e0d0426f829e825b0b2451f410f979210a2077c2b1059227d2029c2b113ed000e5e480530006230201bc22904860b8c10584ff0411000e02980370dd6000c59080ef022615342a784c90d760d7c19d83110eae3502077c2290652073a001c245021e00dc590840f0076091401186eb00c2000c19481d50eaa08f456f400380c200ec029831100060a3c70082e30e29018e56e828e80a701842e28289006e191c37580610b8a16042c48dab08e2168c59083110aa211c42cf85810046113c44d84be806f018401b828900a6230401b80611642103c6628715099a0bc47014053806e0184144803700c2360459080530dce092c67e8243018607542c386eb050209440c3817f023e04b41a5405384aa014c590803700c2161c6c086eb039e0c4411985a100c6103c5ee85c7142e061c02a80ef0c92044c12582410d5625fa119c653112208ca12ac037051601820e7c2290db9053e43882b3114500de3168bc9006d04c6009814f092d00de2e2824500c204c40e782f105c60c541898037051e09fc149825508920a340dd803b003e01641cd444980c20a3c14a82450226132445c427f9c02103c460403780c2091413f844905de0bc409884eb006e044a275ca1703c2002c62c41cf8376171412280610e2a073c1cd84eb051e095401d84ec89d709fc6a08da8839f171438a82430462092c0308245026213ac147829504ae094c08987eb114e14bc32684a5039e023a275c4eb0e290a6e409829a89db1c54125824303aa0a4c06b862e8467212420d8232852f090c12580c3047108ce3c683c9119905160d5824a826333f411482e3025f0c5418982d91c222a9c119808f052e1fd2087c16b006f00dc35e810f019e035c0024081810202d2029c131025e051402944eb84fe11266a088c0883f1714590890306bd05160f98b82825b090406d4061883e04b40308449036e0d7c5e484eb0289112620f812d036e112411e82bf0ede0ca432a44eb847a1aba224c12d08920244152887d083e06dc11e8a2a883f04b4419841f0fd2112609686e2883f04b420f86e3057e236220fcbc90386282c09686e3057e0a9443e81b7083e08ec515441f8dc60afc1e4879288231bf471e422f845a2aba096c0610b8a1ac459086e51b022d1437385a3125a090c2388229045e04b412542b790020adc42d82ab10ad0ade161899c847f10b44d041eb877221d2096c679052608fa031c311120a2f72030c061025a20ca030c061025a0adc048841109da06dc3158bcd00c607c40f5823b12162cba15bc061025a112409686ba80c31ac409680610c5610a2030c6e30822)) (q (ReplayFast.packedGroup 6 0x1e0c37386c5141a0232023c06901a203640028307007a015c17782f1008e1bac324840100ce08ec0118bcf142e1bf437a83e106ba17145ab86d5028e262424781a680af011c01187e8808f0ac401e80050c92100411d830701b2034403380690046011c17882e305de120c02b81db01262f3c37e83d3051e26e42dd8725085a108c4fe4093800a0c1c11d803d0c92100406a80d9141a019c0ed835d1792023639284af0eb1022e1dc8938810f18ec09c405786ba1b9a023c005007a019c39a835d0562192418387830e4a1b9c11f403d81aa001406c80d100b6024c01e82f10e6a20cc18682e704760c1c0118047057e212c43488590a6e18e427481fd00ae13cc34f81930d221c440fc854b043230240978bfe80af07440f288b7190a022c105873910c1011e183802311b221540488887038607f402381d103da321404588bd0e72021c105404783fa070c279869f0d3a1a4434b81f90a92086a01ec093000a08ec0338069004600f446c8855108e237402b8887092a036406883070dd6008c46c823b10aa035442388dd00ae221c28a8047023214dc18286330a220b8c39a80911a4e070c172882d0136026404681ed0a961a645fa8c370e2e087c0aa815302f5023604681fb0436243c111408d811a165c45e836111aa025c351844c8133211c46e802311b21444458852f0131015e31980dc807b024c011803d11b60ee445f403d8c620afc04980050476008c01e82e305ca20cc425886910da207c29b84e90a961c4c38784db0bd100f631886eb0126001411d830701b2034403380690046041c1778057046613ac41b8831108a047c2e88537003e0314420859906061c9c01e8848818b001411d830701b20ca41ad80c480af001411d802300ae214c41588850eb622ea02bc6310566001411d851109d2015c42788210a6e152c389870f09b6220202bc511000a08ec02b884d103a1cdc20c83290841041e15f80231066212c434885900af144431c85370ba2015c2d8817681270b24371800505e2041c0ac823b0046057c04983b91505024e01180050476041c0ac82f102be25ac3198511012629d43ad899682bf26044cd8aa31bbe07f435686a1044a29fa0acc0050046057c0ac86e282bf1b8c00282e30772281a08fc0190362047c1a786610c2e194a0acc2e31411041e00281070dc60b8c17788f4820f0014371810702770bbc27541078dc60bc411d82ef020d04e629b851102f1041e011892511da20bc30d80dd83fa1744288817703e607b410d890f09e5031e17a81b6818b1c843534005800a008c32783b90681015e2e8863906061c44393854b0b6a17ba002c0d901a2019c01186eb048a090c002864101ba100415b8aef073a167423582eb052e03c42158264800b090c083822d00ae2f2400284d919ed0016034806701a2036437580570486041c11680c703f60914062801f000a0434078828f0ada1624536815f040a051c17d839f1ad61c9401482c302750316034806701a2036437580570486041c11680c7018a1d8417040c784861bac15b8139018e0be2083c0570dd6090c12280d501a2008c14b85410a86294c3628761080612bc32e40578dd60914034806701aa0364068802319fa041c0e48db5056e0784188828d095a138450b84c509ee015c3cc81f3008e056400f8533021a060c16580050e8d0b2e06a828b05960d7411042cb8046277c1f589ec82b31fdc2cb843702b1041e0118cfd0486075c08382e100d21bac03380d901a20b2c00f82f90ec2162406a832d06e60d1a170c35d0b89052601187fc820f01a4375806701b20344165801f0486075c0118cfd01aa12340a48107011a0b842f084cd0e0911ae375864101ba1e443ae82b688c70a043c74389896e269c06240dd8b461ffc4d2857f0b0a0d6c06e42eb848a0364068806700d2008c1ce858707120a5c1ea801f000a0a3c1758462827711ac20d8d6f110204ec461446b91a2232c09d888284af095c2d343b380462a2432783b306810f563fb846e8277174431a846b07aa04ea3c1cd81168a1e4227dc4c709f60e7a19dc021058a0cea27dc4fb0f051fb623e84d6818f00640068203018d1fae26483970a591f962648de88fbb33cc5e481f3191d1f5e2d187fe8fab0cac12846b3811e0e7c3598d528f9722dc3578ab68f7f0f1c3f7418d864a0c9c251818c8caf12ac25286b30cad05ce1d387e502e51eae4d382488eef1ddc02347a58e0a18320e7c1cf1bb91e76323879c834f2ca40d345b78b7216dc6614405823a10123d0c02300e11e762e085510b3a167c22744eb89d6239c1dc88e089d7008c275479980461cea224ca6d0891103e20788648f2f008c3ef88b3055a17d44f8479380e2000a3c6c95707921eaa3c3ca4914711e1618f84f88e732c3c64c43af8c0a17f428f83ae876f0edc53c408794ca049c04380468b871ce450b85c28513008c144477788160f823b7c2f304851dae65a8549196d1d9e2e289a50b291d1e078828e895f13dc0f681f3095d1a9e3538d408df317c437c89348c0311dc23a88e88bf318042fc8746879715241e54763899a320234aca19077228921bac1d115da0dd416ec6050bfa1fac1188544810f021c16e8695100918a631484168633116c2fe880e8417082410580130631187e30f8615104515c63ea83c10ae11c7606d80c30485) (q (ReplayFast.packedGroup 6 0x111c41940ab808a06a438e40458156028405380cf0dd606a401183291a4e0434022817102d62c8452981c703960bbc17484a502e60a5a086c71505de0c32055c0030142029c05580cf0dd606a43fd816b02e20ca41658d270a6604a4313817b05c2043425184dd04761d5c6ae82b70e2a0a3c17a82e91a4a09c209fc023169e008c16182ab10f5049614183dc824323e46a84119843a006a061c01b0f760eec4c9401b876e049409f83d1061e0c0435a870f0d6e1bdc0a683d507a6030c1e0863d00460ee4206811914ee22d42b48dc108fa378c20c89530c2629c450284130b42048419e831f003e028c101801a827f0f5409283d3018604fa180c2c30602232209fc02307820ee4206813f12190c3e1ef83b7024a008c1dc830f0f5a0ae445a430f861e24bc26243e183520014055871c87bf2e941db417f8876000a092c02307be0eda090c41502fe0494090831f0306007a1eac023076e0f541efc2c311890f561db82c3078a22721e8c3b7058620fa151c3d110ee0a8c43142d991a60b621e8c2b9055a26821dbc3b707a21dfc4c343d38772264a1e8c23b07a10ede44783b707a3008c34a43b7804608ec17882ef132a266447582e31252262c28883b7131e10cc2e88023132a14440cc87ec876f0014444800287631e7c1dd890c875f08c412440bd875e02f45a380d086b70ec45b142358e9a0d6c26e8235134e096c2f043b182ae2e5a0a3cbc301a2051c5c043af817a1b3c06883ed18a1046e303811a85af0d7416b434d869a07940f98cd4873f0e7c0f281f317fd0d361a68cc0873f2fd40f68be6848b09141ea439d848a10221ccc2450d650e5612284fa871309142244387848a0eba1c1c24514d50dce12286e485bb091416e42a1848a0a821b1c24512e10d86122852884ff091413f435b848a15121a7c2450b8d0d1e122868482f309140bc4217848a085a199c245100904c6122813081e309140784331848a187a194c24511310c861228790862f09144dc4309848a1b1a183c245062d0c16122859a860709144db417b848a05ea175c24512310b86122897c85b3091436842cb848a125a15ac2450ce90abe12284028003091400042a9848a0fda152c24507c90a4612283de850f09141e84271848a0e7a135c245070d09361228332847f09141984239848a0aa2112c245049904261228108832f09140cb410d848a0432024c245009103ee12280fa811f0914047422384621f9a10fc2451085086e1228910841709143bb4205840a1c2c2ec4205878e176206fc0df08da11dc23e8a9083fb09ac3ee41fb84ee03420fcc2310485078e270864c83931a6c01184be838b10c451a41bd87323122019c4d1006505be3c683c50f61011e122822905b2090c1898315008e085a0aac5b7165d04560aa840c82170ad415788bc81d306ec6d5853f0b4e0d9206ec647034102f606e83f507f20fbc683406b800a01aa016c391004f0dfc013824f17e9009e0bb837f071a307c0138c19072a0cb4006800f08ad009e1bf8027184e34bc01a809e804f009c5f2802d071a307c26181c102ee14341bf827b037a0fc4221832109ee1a0c346868b0ce61c0408584911489009e1bf8985004e306c1ae809f83e22dc2013c027181e00fc1bf8dc7071a307c4c28dcb02ee0e540748c0b1832128c1a48c27022a10641f481e3013e0d7c05e8bff05223642013c38d183e0dfc0bb89851b8e309c01f81151b960e5460c80e902de302c0718555094a0d641ab8b711836009c1f481c507ae110c14341c589861b7c36b868f0e3607240e240578cc6008c02b41e387fa0ffc60c8d8b094e372a08ac26704e2045460541c98a2629120d8c48715b905de0d88176837b09ec260855507e2183c36f86d70d1e1c6c2be868283630e0c0d8837f01aa2ef40f8824f194506c61c1838d19fe0dfc3bc4177872212ea00dc01b02ed064e00d8388808f0624023418b861226c20c2c47308d1056623a815880a301444e9413f800a04fa0c1c0050cf905ee0dd81bc82f313342f241778026165a0afc9b50a320eec2f54159834610b424f41558782238a0a9c3c10762244a0a3c3ed16f904e62c1813918760fbc658413987da0fe461841338772279a096c745087904761e288a080b7001401187df025a001401a805b023a2a1445b411d800a016c2d0843f0c921e5a02dc00500b6008c3ef82c31165016e00280230fbe016c09680230fbe047415885f4823b10e4373405b800a008c3ef815311f6066409c811d00b60af428c82f1028e196c0aa81330cee1bcc2b4415581fe0d8a0a9c005004605540a988b282ab008c00287df057a0bbc28c4153800a008c16187de827304e43c341478fbe06142128139878a0eda097c4eb0c0211f44bb411f8992154a08cc9630a2229da083c06508ea1cfa06ec3f50d9d03665e4828e81a32f2461d81f318d1031613487dc81372c6c65d409999d6309c1098cc2812f0f1c57340938a6618a2046c08d10d62372046c2c9056621fa034c24b048614fc11c40678b4a366202bc61d07860ec43d74047830e062c3fa403d89fa1faa002c067000a0c1c11d803d0c92011c1338057091a1bd40f187830b8e237a02bc005008e099c39a878b054a0af401e864908020d7437387230e49011e01e80050c92100403380d50476036402b82e3008e0d7432483070b8a) (ReplayFast.packedGroup 6 0x1ee43db402982ee345a012c24f005200ec0b5816902b6063c6fe86a51a5e129425384a9004a0ba414783a701e209940918241031e0bbc147829300d100a6127802880ef023c16a8238805302cc06a807b01ae033c011803b016a00a42448d2f015e02741c181150272051c07f81f518c50096040816b010201ec6fe84a51ac212a425384b9114a02d401d800702c605a40ad818f0416038403b8025197a346413d8c64804b020c050807d0049020e076813880fb015c0fd821504f6339a03bc16302d2056c0c7820b1ac201dc03e8139028e07d407a8d0d07f2315203ec38d02b6063c6b080a114ba29440418445075601f467a4083871a25740b480f304e6329c19982d50bda0bb417280a7010503ce10a86c080ef03cc03b80fd189e329413d8d0281fb11141c08a5c81e703d468783f918ad038621a85de8103229405a807b0076020408880b30046027402b8571091200a407e81fa815f37f4253812507c6102c05780f3056902d603d8c4c81632f041d58bba81431bec08c86668107203453183b514ed01f65d981f5192501ee03d8171016600ec03d816500f600ec69d8b3301ae033c2548d3d0416073c165801f010633a203dc07b028600ec6fe88a5094e12a405081bd01621dd42828daf00fa23e40a2820a8143050c06780d70142082c3ab407b807620ec05980b5155619bc06780d700fe11842828567041500965cb8c35004a32ac65f8cbb1942320c63e8c97063603842aa84d300f606d43a8415b860a05a41a340779a16056c5e3402b96c207d45f2400786ae36fc1ab80770056001c685818d0f9a2f1a0c6c04102b707d4657400786ae001a03bc357080e0632015c35700821cb40ad8325064e001c4c286a51a3a128c0058345080e01dc0158bef172632b41c880cb0a9228cc01187e280ef0d5c193800b064a128c1a2840700822614352815b1a3a001c39681ff005700ac0fa854903d22db45be8275174208641c88c7307362eaa015c02d183231545e28d0d019609ec0f3802b199a01dc6398cde83ff2e4c1aa8cac818b09dc06241fb988230d410a8c6483f301942178814837b00ec0de41cf849e2c820dfcd450b9a07fa0dcc5ff011d06a608880d0832715e4068419183ba0b845a685a8818f031c00087d705e60bd415b40c785e6031a0c5c0291202008c1dd879a82f707b463c415f99ce308c1098cbe82a717e422940a78316028405382e90322349c0dc412781be177a08bc5c10e0a168c2d440f587da0fbc06840ed84ea07ea04bc09702bd00661168239003208fc07840b78b0a15fc4d3892c8053054c3744009801217ec10e80b70c0608dc01485610b0a06fc4d386e7048502de10e85850ac20a0419782608053002422085610052180c3048009035206fc0c985fb087216b412a89a7024e008c14086ff039e1d3c07580f5016e0f8a004c0290326158414081750c0617ec0df8117056a033c14980ed1476002412187310a822cec34041178c12064c2b0828103f2098c08b800f00321a04304860702f507e601482e7000a17cc30181930bf6087411b81f90dfd08762b082810d0102de05b8da28353161422040298c0e00a20c9c2811bee0b9c15b4029843a0a043048561099a00a4131825f022e003c00c859302f734bc12683a8805313342b08281037e00a46d584cd18ba164a014c561050205ec12c81cd05ce0b44266821d0c0617ec0df819304aa164c1cc85a10caa088401487c28327158417384cd037e1eaa0bdc56105020984266821d0c12180c0df817b0752064c6d581a88327158417384cd037e1eac30485610502098426686030bf606fc0c9417b82f60a0417382d1099a15840ba86090c0617ec0df828304921cc40a684b7046e142c53e83768507133414086090c0617ec2b081bf1b56064e11b86570e9905ee17384cd03260a54149817a83270b9c26686030bf615840df819305460a442d5828309c90a8e0df8561099a12dc2fd860303260a041738609049236ac11b865683271cc40c9421d843a0b9c30188ce843b1584140821d0c22098a14bc0eb03bd0936301837c847f08ac104421d8ac20bd4000868082f715840df8255053e36ac1d7416781ee091a000c6070afe161410e800082c31bac6d5401d9a5e003c71940018b0e17ec151816702c238943208255046e0bb42c280010b4200741268bfb031e142c115823e80030bcc17685fb052e05ec12a82a30b0a2e1c0b381610c821684153858703de08dc6c180010ec60d7c002865500520882000c00116450a9e2c381ef054d0a8e151858704aa07bc14b82f3054f1464001800504950a8e14b85fb0c82161c12a81ef046e168417982a7005300a415c82a30836103a153c2ed1bee0bcc36d880911ee1524153417b852e0bcc0bd824b01aa000a14bc5fb0afe1614138821d8ede053610e814d134d08b61168aa6850736ac12442558c0617ec047416f82de0f1c3c641018202085a101c4bf0a4a19420e5c3bf0f7d06ce31b85d683531bac2a88363023d05ee45284fe82531574143411d8c0e104205fc8ab0ea606ca029c05305920952029c053116102ae29c8023078a193a022c05b0c5a02ac02281a9017e1c72060c4e10e3d02fe11d817d05c102ae0d480450156036c06080bf05e608ec0118bc91642014419184a3095a285c089811d06ce015c18f81e30b2a)))) (q (q (ReplayFast.packedGroup 6 0x66e5fb81f51849066654e8dd48327151c457415982b6110208cc4c90b1a046458a4093812610ea02cc28b02b10136026805906bd056630381590b2106261ac800281eb192c07a40eb806a03aa0c0c271000502f614582ae80cf019c05e417b994232f41c58bf282df181c15741038206064a0accaad0cfe1042093c58b061902ee009800d00d502be05783bb0175030e314843a817f20543e182c10f1102ee0938a188143380c21d8e350125021e6a980a080bf11d426b4055804a0d7a00dc01b1462103401181ca80371e2c00d80550586284a00dc9bd05e225744de805f14be006c1e487ee8037297c531801b05de010c04382e31405017e11e80c300461fbc05d805500be298c4de82ef0316010c05f819b1a52135207ac22f0aa103ce07980f4815b00bc056806a8297133c1428d34827706240c082a8824f0b1453a40af90160b143ed40a79c662c5a018c03100d60e74395409d8cda05ba002c0050046029c4d78a17013a0e841d2813b179202bc1f08126815f05f40578b20814f056437580a70c82027428f852700461da43af82d90662052c121415982b2029c0bd415982b202720bdc005000610ec0bd85fd0c0a027428f8527004616b46a088b7153e0c2417b82d3046905ee01180d2813b0274011877a82df10dc2e240af835a08ec150409d800a000c011852f0c161df4002816f0c82304c38280af09fa2854127817b013a177a0bdc023018e14ba057c0230a5e02bc0b78e2909920b620b7c0230a5e05bc178843b061216b438a416f804614bc05381b6828b1bac0a2415985e60f8209dc0230992229401e83a102fa170a04fc4ef03e6027a09ac6c306d1009e0138c2480c321140ce813512c204ec4b9847f02b2211407f806112f210740cc82f105c6260c4a1849f1ad236ca09dc17b09d504d6422806112f2108c09a816f130625cc16385730582252c49882e31286074c09d416f826a211416382c10346252a09ac13513061ccc0b781a385e224c209ac17b09d61ccc0308979108a108c0d1837f0c6a15a423e86ef0de21aa433d870f038a04d42df85d1059a074c39b8765059e1c3439485570af61c246a241c5928605bc171893082f71ccc177893102df0af44224159929601844bc877110890186422806102b201140b789730802190432489831b8a252a0acc159129605ec156893c82f705ec0ac82fb14ce0bfa0acc97309d605ec4c1847d0332056407f86f10cf636cc4a182e3033b0af4498417b89d60af4498817b126225cc0ce82ad1286299c49e417b85e2252a068c0d104ee05ea0dcc6cb01ca00d4026801e82c7158c0b182150432301a0dac6eb0c8e229427a40b5874602d2053c023014d035606a8d48810b021411f41b3899a29f20d8c31908b906be32087a48353149c1c3419184fe087a0c7c0d50605063650b8d9080e30d7402d807080ef159414a807682f709b413c8c2a82b7294c3ce406d80da07cc0bd4129825207cc0f68c28825330dc0f28c3c81a307f406841198ab604a208ac6eb098e2c0429883951c69036e062815b17f101f62d9819080db0db46614049809201aa02ac055091101a6011879280ab008c20f404180da014406c80410d4a07bc47c80db0c3214f429f81cf052e0d940058a8f1a5e0cb425380230a6a14fc03481d10d7a1a7c370811906ca06cc01088f9083210ec44a8ddd079a015403e83fb08ca36bc02140558a7e186447c829700aa00540f78023072606c451d8451035e040206dc0d900a21544025c64b00460cea020c02300a2012c06d8041038a10a206dc0db00db008c03640db8046014e1af804b806a014406c850903de01ac025804d053e014a028c11500a22d5c0c7405183920d740128115049e036459086eb00a2133469785810016003c68085090be6036c114811300ad036e0ed872f08c60942028c0d914a6317428481c906ba093c5908025031a128c02880db035a1e620c6ca5303921c141ae824f16420cb400583210c921e6208ac24f022a008c2b882bd091104560d481c9031a10dc1ae80d903de191c62e88f90942145c697801d022a003440b845b120e177a0d4c76d057a17720c6c1c90b8a13340b2c165000505a660c81f516d901b6003806d000503665e481690dd60364264818d031f3184001418d85ae2c8206cc4c913f2063402384c913f20a1c270854f0a9a22a4196800b03be0bac190823d052a046c06c8678831b153c2a684c90a36386410d41698a5e1424053879882cb136436441639842084c672415b84da2fa20a3c59f10bd05163208769011d04e625184ad0b3e1d9a092c55f12f5048e266856102c1046629f853d09e2140208acd2f0cca0034280820082172a542a840d382160ee431140ad8026002c06980d5015a012207ec23d05ca1f2a07ac773035103ce37c857481e30c1c29540eb809a01aa070c62f01fe1e22037c2810ac200242ca406b80d601ba053c05b05e236c40538b20815f12cc254852c802f002c00b8015155613e2053c6450376029c11d81ad05e617f41ba85b301d60a5c10b89b30dea2aac0be40a7814e02bc28f8508815f142412382310376191429384b71ace086c322824704620894179860b05ce0c4c098803d0a1d029e27084ab05b902862fb81b8810703145bd408181aa0a9203ec5af0da6175c2b983bb14b101ee1a481c880d3) (q (ReplayFast.packedGroup 6 0x340038c6f018610dc00e80f9049e06142ef40c581ee34bc008800d004a13346f4800718de371c06280430cbe030c21b801d030a03e60a18756818713347018e35018503de01c8360818b03141c88c6502562f52029c493099a014c6f4824f0086177a029c4cd0006016c6ff835900a50396072802307861e02078c0f7049e03c207bc47b00a103c624985de81cb0f0441540db807223e2047c0db0db608f406d80b30c8600e401182f105ce00242fd808f0e8603c40728209106620e425740f1847a036c004808f05e20b9c3e585fb0e8605fa047c03903de190c06d85fb05e21bac07d808f0a7a234c18640db85e2036a071c0390241036e18980db000601240c3803900461bac0dc81ef053e049a06dc23d00720b9c32181ef0b8210ec3e5830c8167038c06d8023074602ca077c0d50005038e0b880da81bb00e45f840db8c8600e40d080390c86008c47c876f1aa2139c0a8829701aa2c82062cbe302562dba05ec19b16e502c602d8055039102be0a4813f056204ca04fc0ef029d02661f781348127152402e403d807200f2041c0d104e2163a036c08300da02440db803903de01b40418bc90122008c32581ab01ca20cc1868389031e03f419b409180721d2a043c64700b1020e1ae87a080e300e426f406d80460bbc01c84df068601ae1dd834080d300e40f740678072317202fc64300b3008c01c88ce809b191c21f403f81ba00e601c803f01b100e603481c90a462f240ac8c8100de00e201fc525023e008c5e4804d06ba229404f803d007e0164264832d00be056c0338dcd00d602bc15f82ef02d901ae01f804d007a017c2648059065a056c1ae87030bbe019c6e6812f0762025423e82c90f29019e01f804d007a017c2648059065a056c1ae870300ce177c035806d07762062036c0590e0601341ae84750bbd01ae23a8a8280cf00fc026805f06ba2294035809f1642011c03385730aee25b440189cd012a0b1448a82ef143d019e4d480cb00ce1eba035c03f009a017c1ab835d00da01ac2da8bb707562ef2036c0b100d707c40fb873880cf07dc04c405f899201bc05e8038809b016402687030e4a12640d3404d809a0164035800280b30c7c06c403f81b600f601e820300b100f65e4803d0a120e8402c803f06ba00fc03282230c0e1c940d383f300d900fe31086190c4a2c841188372807b2f2402c8607007a0164284851f0dd613243af831f0a3e13242fe86050e9a031c585803f05e2034a01ec0590a120e8401e84c900be019c03280710106143c28185de81071bac0d48d9880e3019428f86eb0c0e0bd43af87c303521e2421d88111029019e02c803d0caa019402f85090a3e0e8445286eb09920d641ae80f100e2181c17a806680e318bc40a80650f12038405f81f918962f8462382c7012a0eac17887d880b32f24264892115421bac32a8071162a09c40378059007101c6264852f074201c41d283ad00ca1cfc083815f0af21f0c177808680e3120426483ad0a5e0e841d2815f00e20e8401a85de80e314bc1d08baf0dda20542e2835d0bbd00fe01c8749018a020c375803f00e2132404880d906ae1f0c28e815b0576024a048c0390992372c04180710f860e5c01c85c50e9222b403885250122044419c862b08f22aa2062c9cb0071020e01c8005139500e6041805f018a00e414780710a31017e02f808301b7149406c408380720a3c038808301b6038c06c84c90dd60d7401185c50122147422c81b90535038e0418039051e01c401180d902b60e941d085df013e038c06589a901ee0eec4e640f78be205b2071c7cf08ea1f1206dc08300720a3c0388023012d020e01c828f00e2146402fc039051e01c400287c28073132401c86eb00be00f41988607162a14bc55083ad04e20e841d2831f053a020c0c4812506be063407b8005048d020e02f80390c0e001458a80830802192403280878d5637143c440838072017c00282270c0e00e402f8005162a020c2008649143e28b41de87e08107017c01c80050a5e0e9401e831f162a1bac26483ad053a0e841988aa104e20624092835f031a059a02fc039000a1bac264854d01060d5c043811f022a046418f87530a9a153c0848115089e051c13885cb0742147415788a51bd61064375856d09921434023863f01b638cc00a81db047a069414684ed00be065206dc8a50bbe027c06d812f01c61d5404a84771019038e23a847d0761036e31582e91a49021e54d851b010d020e01c84c902ca1bac28e85250cfe046201cc0db010615342a7811b1be2181c0b78deb0cd6002c59082710b9615b4071823d0072076a071c0230a1a08142ef85cf093a13b206dc6070106153c2a681090dd631bc28e867f05b503162928dbe810713246d6860706622a840c08b1480e3020c068826700e20472041c07104ce04741338749115a01c4264808301b232041cb80050362019408380f90a0501e6062815480e31bac133854d0a9e01c4084817906e238f2038c26709920344456874901b2020c1bf8397074a036c062807104da330c6588ca70ab2038c2228079038a0f5c36c86cd06d60eac64e81f71c1a2e720e2c0c504ce03443a4807104da32c4456808307ce081c3f281f7067d05e62a7854d04ce05e2038cc8d01b20e8464581f7171a01c424c8c888347314c25e4049806a01220cec2450711) (ReplayFast.packedGroup 6 0x8f40858b20805701ac061402782ee0e14013401b844601da00bc0050c9608f40e4801d0d5e042c111853b00ae0154009820d00ea044a00ac44101c9003e00085c4801b00040d7870514a60512004c00d0012025a006c01505e2017a004c00d05e20022006c43708320014000864100120bcc04782e700ca15c406b8719001e005c006801a802f02bc044808b002e0cd42ea83cf0172112a00dc0d7012a0f24015886913ae04dc2028d58801f006c037400d800a000432084650c1a038c2ed810080030004001803d069d00066f58b4501ba16142bf86090b0e1d9c05385a302723604000800d006a34bc1d480fb1b3e003a000c587001a16140538001005e1afc03989c2807b15fc2c2814d02c20262015c01707922762004c641001100a601c80aa803b00e42a8401b8792018200ac2f10139004603088f3012a014a006c003179e05bc2e2800d007202dc03c809e801b0034008826104ba00e437e82e70139004605a8002801b039400680d9000602ec00880150962129c18f80cc802b000c18981750091004600180b504460c5403b400f8cd20262006c0390139002602c809c800f093c003800f0012086402b4009801e093c00380110c1200246e38005001a032c0fa8c671a2e33c40ab8014801b003c0088609099a37a40028dc717aa2e141c7801b001a0fbc5e34015871e09bc0c582f50051003e1278025099a37a400280bd049e00940088609099a37a4007838d0e81003e1278025000e004430484cd1bd2371c01587410036093c0128007099a37a41f78169001b006c028801103660bd402080e0800f00443048d2f001e00940028dc7000e2fcc5ef8bf717ea0e342a4805100360fbc5f781b31c66331417880410c45001e08280110c1213346f480251b8e0e44028801b000e032c5cb8b7706b60fbc0c5803d1725001e1c880110c061824697800d00f6001c00280151976325c2a4805d003a205c65040158722006c02880110c0617ec3048d2f001a01ec0038025000a371c00a8817003a152461b809b07de062c01e8cac802b0e4400a818b02ae026c6178093185900566d784670029041600880050c12041465e838f003504160028dc7187200443048cbd071e055c1f78051031632bc01ec2f503650016002803c81c3001407040bf800a02fa080c0050a0503ee002813a81431bac05040f9800a06f207bc005037d025e002809681e3001408340e5800a1e4a06bc0050d75034e0028788819f001421340c98dd60dba010c005004103160028150818700141a140c1800a1cfa05bc0050f8502d600286ca80cb001403240b18dd60d4a057c005020902ae3758d008153001432a40a78dd62fea051c0050ca1027e002881480e70014039409d800a092a04cc005048d022e00287bc811300143e3401f8dd6007a03ec0050f6901be00287a680b700143d94053800a1f4a022c0050f51010e00287d0805300143e04023800a1e8a00ec0050fe5005e00287c8802b1fc4002c04500460014030801505120ac40454015802a001400b823b0cba24bc02181d705f6011c3978253030e0d2c57286150969005e00a8005008606ec02d86af048606b43248447015e005c17e801d0be60a4c05b401d84a2257c1698216802f016c14087d500ad005600280430376016c001813d046620cc11d82f10d5e2f2402d81ad088210ec09786a71bba177c1ed80b50f0a124a002c05b0006005400b80050881005e021805b1792011c00a80030226035c0148053002e01bc11d81d5015606dc1d981830152007421d406f80b6000c12186af05ce0bc43e58088802f010c00a805b1792011c089802900a6035c001807d04861abc0ef82a10016005c1bf80891bba350471c856b05a605d40988455088211441a485df00de1ae40f881f7059209f461b83f91091022602d812c80fb06ec02d823b03aa0ecc17d80a90656145415a40538e2a08ec0ee40298376016c00184a30956138c26e80b100a631d40144053814602a427084ad03ae078c2b781750a4100a605880a3019e035c02d802301a6027c18a874503220d4c314401580b62f2402181bb0046011c0298311005206b411d831505c216cc5d181dd03b601f408b82df0b52061c0be8089094612ac2708a17002a005c14581530ba602741bf80a70bbe0d2403781f103ee1ce461b8cc1195a323404c8ca280df016c064880703e62e6c5c58b8f07962e42029c04300b606ec001806f125e014c17d872f0be62b5c01240539792011c0dd805b0476111c02986af050202dc089406f8b46010c02d8bc9008e06ec011806f035a08ec18a84470d5e0c5c08980af05fa02dc14982d505a6040205bc25115ae02c2057c5fb00121d0a037c5a305fe090c3ff85fb016d00a601480ae80a7008c060823b062a077418584b48087016c316402985860aac0f5813e803b07842d68660802300a424980f70086004426f82ef0e7500466378043086e00742de802906a2122c6978011001a13342ca88df02122d9c1ec4043805213342c6855d1c6a380c697800d06f20802014c02900a2014c2668dc7004a01bc32f85911c6a0bbc14c89e4805303e42668de90052031407880e48053010c6978011001a03dc1278025099a37a40038e031c6a296c014837b08be061c061402982f600a408781f517a903e62668dc7004a197c6f48d2f0022))) (q (ReplayFast.packedGroup 5 0xbc408881cd0fae294c13580408003001c00c80010875001e0068419019e00bc01b8a3708ea1bc433d870f008600e4003801d07760052021cc1d07720f24021400782ba03fc6d98006804310ec00cc039086e0b24010400d80460bbc172800d127608b418a81ab003200d406380490a0e020c00682ef05ca02140cb8da680930b94177800d12760c540d5820f0576006401a804701a205cc6b984370b76314c0ce400d85de0734011835d001a0122023cbc9008d01260028112808f0124023800501d6044a024c00d0b92000a020c28f01a200d201fc2bd007100ee006803b028201fc35f80028077000c07781ab010100a61e4803c803f0b8c01a400f85e200d2004c009001d004e00982b1003d00961778034801b008c01283a30052002c178800d007d00a601d835d005100ee012831d1ab900a601283a30076177a008c1930a2200a2003c007002100fe00380be807b001c030403b800e03c201cc00701a500de00380c0806b001c05b402f800e0192015c007015100a600389de804f001c4ac4023800e028a010c007013d007e00388d8803b001c0114017800e21ea00ac0071225004e00389fe80170274003c0070c86023c02c4007800e002c00f864b003a14ec29e823d01b6005c0018bc9063a0d5c338802101d216a436e81230ad6095c6ee825b0026056c00a40218c5a005e00f800b0c9600740348039009e2f24026835d004e005c010402792ea1c92010c02f007212ba00fc0870055005600a802f007210ec19b80f2802b008400a801f01b601b45e482430c9627ea010c01f000e002c06d806d063a0c7c323803f00e216a46958b20803f001c005831d003e00fc033815b0052048c2d3401f81b601b4001800700160c7418f8357087622dc6ee86a7090a03244ed83db03b2007a00ac23d0055004e00981d50421002e00a8bc90c8e021c11e8021022e00e4335800b021500863d08b20802f02ec07a4007806a00bc01c81c90082001c010801706ba009c2dc84ca802f00bc01c803b1792015c0898b21006e005a01dc03b151201c432c403b8076001e0488069000e128201dc0c3076a0d0201ac057179200d401d849b164100ee01a802f0072044a01ac0e7005e00e4257804f00ce012c00e402f805e01b406a402f805e06d40e38647003a294c09184cd01d22c82017c02f000600d40b8816b08e20d5c0178bc9000602cc01d80f9004a0c74052874500d2036c05088d7082e36bc0314035800611040018357016600d417c891f048600bc00180f9004a368c052874500d2036c058841706522b741158678806b00bc1778003021a03f421d402f818a2f2401c802b0c96) (q (ReplayFast.packedGroup 3 0x67c01c802f01fe36cc00f8044801b0014019803d0eb21dac0068023000200aa006c00301d600341338005015a07041a6839f03e60794261802d1a8e178c343868919961a4c38380f7198e1cf4005400d806200d405a800d002607cc13480ed00160b942318c44802709d401a400d806a070c3b98035016a07040f9826900160c54094801b1889001e00982c90566005a000c00b003210ec000803b001a0014023835d005e0b9c1718007002a0b440a58ba6802b000417382e3001a006401d8649005e0c4c00385bb000a011c0d1819d0bce123c06f86b102c5001e0888035006e040c01c4001801a001c32280010042) (ReplayFast.packedGroup 2 0x1f800d0016008c00080030066011c0028725069a00240038511001e0042003c027116e001a008c08d116e0662004c00b001219242008010801b004c00a800b0006039432484010019004e005800f00250056014805b059200e2009c02900fa002c20c802509d615a4378867b08fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21066 : (runProg 6 (evenMask 217) (s21066,get4 s21066 0) p21066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h98 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s21066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4881 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,Z5652,Z1048,Z1048⟩,⟨Z2203,Z6930,Z2203,Z2203⟩,Z3215⟩,⟨⟨(R u65 Z226 65),(R (R Z4995 u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1321 94),(R Z5836 u103 103),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2367,Z7197,Z2367,Z2367⟩,Z3458⟩,⟨⟨Z474,(R Z5157 u103 103),Z474,Z474⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6224 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7815 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3773⟩,⟨⟨(R u79 Z744 79),(R Z5415 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1926 40),Z6744,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z2995,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4909 u76 76),Z35,Z35⟩,⟨(R Z1150 u24 24),(R Z5732 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2248 48),Z7032,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3254 127)⟩,⟨⟨Z275,(R Z5018 u76 76),Z275,Z275⟩,⟨Z1393,Z5868,Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z7268,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩,⟨⟨(R u79 Z551 79),Z5184,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u98 Z1754 98),Z6420,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2790,Z3861⟩,⟨⟨(R u15 Z763 15),(R Z5514 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u98 Z1967 98),Z6773,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u127 Z3050 127),Z4763⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4946 u76 76) u86 86),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1228 88),(R Z5767 u103 103),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7078,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5036 u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1410 28),Z6036,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2546 49),(R Z7290 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3645⟩,⟨⟨(R u79 Z647 79),(R (R Z5356 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6628,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u127 Z2847 127),Z4030⟩,⟨⟨Z864,Z5556,Z864,Z864⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6862,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R (R Z3119 u92 92) u116 116),Z4817⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4971 u76 76) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1285,(R Z5800 u106 106),Z1285,Z1285⟩,⟨Z2345,Z7166,Z2345,Z2345⟩,Z3357⟩,⟨⟨(R u1 Z415 1),(R (R Z5080 u86 86) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,Z6148,Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z7481,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3710⟩,⟨⟨(R u94 Z703 94),(R Z5387 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,(R u113 Z2947 113),Z4370⟩,⟨⟨(R Z967 u84 84),Z5586,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6896,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3163 127),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4886 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z5705,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2218,(R Z6943 u116 116),Z2218,Z2218⟩,(R u94 Z3222 94)⟩,⟨⟨(R u65 Z238 65),(R Z5002 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1332 94),(R Z5841 u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2394,Z7222,Z2394,Z2394⟩,Z3491⟩,⟨⟨Z483,Z5162,Z483,Z483⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6244,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z7839,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3814⟩,⟨⟨(R u79 Z748 79),Z5429,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,Z6748,Z1933,Z1933⟩,Z3006,(R (R Z4743 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4916 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),(R Z5737 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2253 48),Z7037,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z286,(R (R Z5022 u76 76) u106 106),Z286,Z286⟩,⟨(R u28 Z1398 28),Z5960,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u113 Z2529 113),Z7278,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R (R Z5320 u86 86) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6572,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2800,Z3874⟩,⟨⟨(R u79 Z786 79),Z5530,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1974 u104 104),Z6784,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3061 127),(R Z4787 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4951 u76 76) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5776,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2302,(R Z7142 u116 116),Z2302,Z2302⟩,(R u127 Z3297 127)⟩,⟨⟨Z353,(R (R Z5041 u76 76) u106 106),Z353,Z353⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6080,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7305,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3661⟩,⟨⟨(R u79 Z658 79),(R Z5368 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,(R u40 Z2871 40),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5563 u103 103),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6873,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R (R Z3123 u92 92) u116 116),Z4821⟩⟩,⟨⟨⟨Z180,(R Z4976 u76 76),Z180,Z180⟩,⟨(R u28 Z1290 28),Z5808,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u48 Z2350 48),(R Z7171 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3380⟩,⟨⟨(R u65 Z440 65),(R Z5087 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1532 94),Z6164,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u20 Z2665 20),(R Z7486 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3739⟩,⟨⟨(R u94 Z711 94),(R (R Z5394 u86 86) u103 103),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1892,Z6722,Z1892,Z1892⟩,(R u113 Z2956 113),Z4490⟩,⟨⟨(R u20 Z974 20),(R Z5601 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2139,Z6904,Z2139,Z2139⟩,Z3175,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5717 u103 103),Z1075,Z1075⟩,⟨Z2237,Z7007,Z2237,Z2237⟩,(R u63 Z3233 63)⟩,⟨⟨Z250,(R Z5006 u76 76),Z250,Z250⟩,⟨Z1341,(R Z5846 u106 106),Z1341,Z1341⟩,⟨(R Z2399 u106 106),Z7257,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3510⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5167 u103 103),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6280,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2768,(R Z7843 u116 116),Z2768,Z2768⟩,Z3826⟩,⟨⟨(R u79 Z753 79),(R Z5473 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1940 40),Z6756,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3014 u106 106),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4937 u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),(R Z5754 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2259 48),Z7047,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z296 u86 86),(R Z5027 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6000,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u113 Z2534 113),Z7282,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3613⟩,⟨⟨(R u28 Z585 28),(R Z5337 u86 86),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1774,(R Z6592 u116 116),Z1774,Z1774⟩,(R Z2804 u86 86),Z3881⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5539,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6817,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,(R u28 Z3080 28),(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4960 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1260,(R (R Z5789 u103 103) u106 106),Z1260,Z1260⟩,⟨Z2328,Z7158,Z2328,Z2328⟩,Z3318⟩,⟨⟨(R u88 Z385 88),(R Z5046 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1478 94),Z6096,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z7390,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3670⟩,⟨⟨Z671,(R Z5373 u86 86),Z671,Z671⟩,⟨Z1827,Z6684,Z1827,Z1827⟩,(R (R Z2906 u104 104) u116 116),(R Z4074 u76 76)⟩,⟨⟨Z917,(R Z5569 u106 106),Z917,Z917⟩,⟨Z2095,Z6877,Z2095,Z2095⟩,(R u63 Z3128 63),(R Z4841 u103 103)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4981 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1297,(R (R Z5818 u103 103) u106 106),Z1297,Z1297⟩,⟨Z2358,Z7183,Z2358,Z2358⟩,Z3417⟩,⟨⟨(R u65 Z449 65),Z5113,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1539 94),Z6176,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2700,(R Z7630 u116 116),Z2700,Z2700⟩,Z3759⟩,⟨⟨(R u94 Z717 94),(R (R Z5398 u86 86) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1906,(R Z6728 u116 116),Z1906,Z1906⟩,Z2971,(R Z4590 u103 103)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z5609 u103 103),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2146,Z6912,Z2146,Z2146⟩,(R Z3200 u30 30),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4903,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5725 u103 103) u106 106),Z1095,Z1095⟩,⟨Z2242,(R Z7024 u116 116),Z2242,Z2242⟩,(R u127 Z3250 127)⟩,⟨⟨Z267,(R Z5011 u76 76),Z267,Z267⟩,⟨(R Z1388 u92 92),Z5855,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7262 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3534⟩,⟨⟨Z512,(R Z5175 u106 106),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6332,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,Z7851,Z2778,Z2778⟩,Z3832⟩,⟨⟨(R u15 Z759 15),(R Z5493 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1957 98),(R Z6761 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u63 Z3024 63),Z4754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4941 u76 76) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R Z5762 u103 103),Z1181,Z1181⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7051,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨Z300,(R (R Z5031 u76 76) u103 103),Z300,Z300⟩,⟨(R u28 Z1406 28),(R Z6020 u116 116),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2541,Z7286,Z2541,Z2541⟩,Z3619⟩,⟨⟨(R u15 Z630 15),(R (R Z5344 u86 86) u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,Z6612,Z1789,Z1789⟩,(R u63 Z2826 63),Z4006⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5549,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6854,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,(R u28 Z3091 28),(R Z4805 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4967 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,(R Z5795 u103 103),Z1273,Z1273⟩,⟨Z2341,Z7162,Z2341,Z2341⟩,Z3324⟩,⟨⟨(R u88 Z396 88),(R Z5054 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1482 94),Z6112,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2610 49),(R Z7458 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3701⟩,⟨⟨(R Z694 u30 30),(R Z5380 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u98 Z1848 98),Z6700,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u49 Z2932 49),(R Z4262 u86 86)⟩,⟨⟨Z963,Z5578,Z963,Z963⟩,⟨Z2121,(R Z6881 u116 116),Z2121,Z2121⟩,(R u127 Z3152 127),(R Z4851 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4985 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1304 28),(R Z5825 u103 103),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u48 Z2362 48),Z7187,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨Z459,Z5143,Z459,Z459⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6212,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2727 113),(R Z7794 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3763⟩,⟨⟨(R u15 Z738 15),(R Z5405 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6732,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2984,(R Z4637 u103 103)⟩,⟨⟨(R (R u20 Z993 20) u24 24),(R Z5629 u103 103),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2155,Z6916,Z2155,Z2155⟩,Z3209,(R (R Z4876 u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4882 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1063,(R Z5673 u106 106),Z1063,Z1063⟩,⟨Z2204,Z6937,Z2204,Z2204⟩,(R u94 Z3216 94)⟩,⟨⟨(R u65 Z227 65),(R Z4996 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R Z5837 u103 103),Z1322,Z1322⟩,⟨Z2382,Z7198,Z2382,Z2382⟩,Z3465⟩,⟨⟨Z475,(R Z5158 u106 106),Z475,Z475⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6228,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z7817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩,⟨⟨(R u79 Z745 79),(R Z5416 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1927 40),(R Z6745 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z2998,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4910 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1151 u24 24),(R Z5733 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 Z2249 48),Z7033,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u127 Z3255 127)⟩,⟨⟨Z277,(R Z5019 u76 76),Z277,Z277⟩,⟨(R u28 Z1395 28),Z5872,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u113 Z2525 113),(R Z7269 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3543⟩,⟨⟨(R u79 Z555 79),Z5186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u98 Z1757 98),Z6436,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2791,Z3866⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5515,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u98 Z1968 98),Z6774,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 Z3051 127),Z4765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4947 u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5768 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z7079 u116 116),Z2295,Z2295⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5037 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z6040,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u49 Z2548 49),(R Z7291 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3647⟩,⟨⟨(R u79 Z648 79),(R Z5360 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6656,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u127 Z2850 127),Z4038⟩,⟨⟨(R u20 Z875 20),Z5557,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6870,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,(R Z3120 u92 92),(R Z4818 u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4972 u76 76) u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1286,(R Z5801 u106 106),Z1286,Z1286⟩,⟨Z2347,(R Z7167 u116 116),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u1 Z426 1),(R (R Z5081 u86 86) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1527 94),Z6152,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2636 113),(R Z7483 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3718⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5390 u86 86) u103 103) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1873,Z6714,Z1873,Z1873⟩,(R u113 Z2952 113),Z4413⟩,⟨⟨Z969,Z5598,Z969,Z969⟩,⟨(R (R Z2134 u97 97) u106 106),Z6897,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3164 127),Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4887 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z5709 u103 103),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2219,(R Z6968 u116 116),Z2219,Z2219⟩,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z239 65),(R Z5003 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1333 94),(R Z5842 u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7223,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3493⟩,⟨⟨Z484,Z5164,Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6264,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,(R Z7840 u116 116),Z2750,Z2750⟩,Z3816⟩,⟨⟨(R u79 Z749 79),(R Z5447 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1934,Z6749,Z1934,Z1934⟩,Z3009,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4918 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z5750,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2254 48),Z7040,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u127 Z3260 127)⟩,⟨⟨Z288,(R Z5023 u76 76),Z288,Z288⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5964,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u113 Z2530 113),Z7279,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨(R u28 Z579 28),(R Z5329 u86 86),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6580,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R Z2801 u86 86),Z3875⟩,⟨⟨(R u79 Z787 79),Z5532,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1978 40),Z6787,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3062 127),(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4952 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5777,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2318 u47 47),Z7147,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u40 Z366 40),(R Z5042 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R u113 Z2574 113),(R Z7374 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3663⟩,⟨⟨(R u79 Z659 79),(R Z5370 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1824 40),Z6672,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2881 u24 24),(R Z4062 u76 76)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5564 u103 103),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z2053 40),Z6874,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3124,Z4823⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4977 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1291 28),Z5810,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u48 Z2351 48),Z7173,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3395⟩,⟨⟨(R u65 Z441 65),(R Z5095 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1533 94),Z6168,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u20 Z2666 20),(R Z7487 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3741⟩,⟨⟨(R u94 Z714 94),(R (R Z5395 u86 86) u103 103),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1893,Z6723,Z1893,Z1893⟩,(R u113 Z2958 113),Z4506⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z5605,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2140,Z6908,Z2140,Z2140⟩,Z3177,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4897,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R Z5718 u106 106),Z1082,Z1082⟩,⟨Z2238,Z7011,Z2238,Z2238⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z259,(R Z5007 u76 76),Z259,Z259⟩,⟨Z1381,(R Z5850 u106 106),Z1381,Z1381⟩,⟨(R (R Z2400 u106 106) u112 112),Z7259,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3517⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5169 u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6282 u116 116),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2773,Z7845,Z2773,Z2773⟩,Z3827⟩,⟨⟨(R u79 Z754 79),(R (R Z5481 u103 103) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,Z6758,Z1944,Z1944⟩,(R Z3015 u106 106),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4938 u76 76) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5758,Z1167,Z1167⟩,⟨(R u48 Z2260 48),Z7048,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z297 u86 86),(R Z5028 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6008,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u113 Z2536 113),Z7283,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z587,(R Z5338 u86 86),Z587,Z587⟩,⟨Z1783,Z6596,Z1783,Z1783⟩,(R Z2805 u86 86),Z3885⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5540,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2033 40),Z6850,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3085,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4963 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1262,(R Z5790 u103 103),Z1262,Z1262⟩,⟨Z2331,Z7159,Z2331,Z2331⟩,Z3319⟩,⟨⟨Z390,(R Z5048 u76 76),Z390,Z390⟩,⟨(R u94 Z1479 94),Z6100,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2597 49),(R Z7392 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3690⟩,⟨⟨Z676,(R (R Z5374 u86 86) u103 103),Z676,Z676⟩,⟨Z1828,Z6688,Z1828,Z1828⟩,Z2912,(R Z4078 u76 76)⟩,⟨⟨(R u20 Z923 20),(R Z5570 u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2096,(R Z6878 u116 116),Z2096,Z2096⟩,(R u63 Z3138 63),Z4846⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4982 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1298,(R (R Z5820 u103 103) u106 106),Z1298,Z1298⟩,⟨(R u48 Z2359 48),Z7184,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3418⟩,⟨⟨(R u65 Z450 65),Z5135,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1542 94),Z6184,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2706 49),(R Z7631 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨Z719,(R (R Z5400 u86 86) u106 106),Z719,Z719⟩,⟨Z1907,Z6729,Z1907,Z1907⟩,Z2977,(R Z4593 u106 106)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z5614,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2148,Z6913,Z2148,Z2148⟩,(R Z3201 u30 30),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4905 u76 76) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5729 u103 103),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u48 Z2243 48),(R Z7028 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3251 127)⟩,⟨⟨Z269,(R (R Z5013 u76 76) u103 103),Z269,Z269⟩,⟨(R Z1389 u92 92),Z5860,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z7263,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3536⟩,⟨⟨(R u15 Z518 15),(R Z5176 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6336,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2781,(R Z7852 u116 116),Z2781,Z2781⟩,Z3842⟩,⟨⟨(R u15 Z760 15),Z5506,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1958,Z6762,Z1958,Z1958⟩,(R u63 Z3037 63),Z4759⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4942 u76 76) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1216 88),(R Z5763 u103 103),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7052,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5033 u76 76) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1407 28),Z6024,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u49 Z2542 49),(R Z7287 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3620⟩,⟨⟨(R u15 Z634 15),(R (R Z5345 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,Z6616,Z1799,Z1799⟩,(R u127 Z2834 127),Z4014⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6855,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3100,(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4968 u76 76),Z141,Z141⟩,⟨Z1274,(R Z5796 u106 106),Z1274,Z1274⟩,⟨Z2342,Z7163,Z2342,Z2342⟩,Z3325⟩,⟨⟨(R Z401 u104 104),(R Z5055 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1483 94),Z6120,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2632 113),Z7459,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R Z695 u30 30),(R (R Z5382 u86 86) u103 103),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1853,(R Z6704 u116 116),Z1853,Z1853⟩,(R u113 Z2940 113),(R Z4306 u86 86)⟩,⟨⟨(R Z964 u84 84),Z5579,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,(R Z6882 u116 116),Z2122,Z2122⟩,(R u127 Z3153 127),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4988 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,(R Z5829 u103 103),Z1308,Z1308⟩,⟨(R u48 Z2363 48),Z7193,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z463,(R Z5149 u103 103),Z463,Z463⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6216,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2731 113),(R Z7795 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5409 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1922 u97 97),Z6733,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2989,(R Z4638 u103 103)⟩,⟨⟨Z1023,(R Z5630 u103 103),Z1023,Z1023⟩,⟨(R Z2157 u34 34),Z6917,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u94 Z3210 94),(R Z4877 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4883 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1064,(R (R Z5680 u103 103) u106 106),Z1064,Z1064⟩,⟨(R Z2212 u47 47),Z6941,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u65 Z232 65),(R Z4999 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R Z5838 u106 106),Z1323,Z1323⟩,⟨Z2383,(R Z7199 u116 116),Z2383,Z2383⟩,Z3467⟩,⟨⟨Z478,Z5159,Z478,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6232,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z7833,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3810⟩,⟨⟨(R u79 Z746 79),(R Z5417 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1928 40),Z6746,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3002,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4913 u76 76) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R Z5735 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2251,(R Z7034 u116 116),Z2251,Z2251⟩,(R u127 Z3257 127)⟩,⟨⟨Z282,(R Z5020 u76 76),Z282,Z282⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5922,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u113 Z2526 113),Z7270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨(R u79 Z556 79),Z5190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z6440 u116 116),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2793,Z3868⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5518,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u98 Z1969 98),(R Z6776 u116 116),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u127 Z3056 127),Z4767⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4949 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5771 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2300,(R Z7104 u116 116),Z2300,Z2300⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5039 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z6044,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u49 Z2550 49),Z7292,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3649⟩,⟨⟨(R u79 Z656 79),(R Z5363 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u97 97),Z6660,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2855 u103 103),Z4042⟩,⟨⟨Z889,(R (R Z5559 u103 103) u106 106),Z889,Z889⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6871 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R (R Z3121 u92 92) u116 116),(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4973 u76 76),Z163,Z163⟩,⟨Z1287,Z5804,Z1287,Z1287⟩,⟨Z2348,Z7168,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R u65 Z434 65),(R Z5083 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1529 94),Z6156,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2645 u116 116),Z7484,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3733⟩,⟨⟨Z706,(R (R Z5391 u86 86) u103 103),Z706,Z706⟩,⟨Z1880,Z6715,Z1880,Z1880⟩,(R u113 Z2953 113),Z4415⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5599,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2135 u97 97),(R Z6898 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3165 127),(R Z4860 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4888 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),Z5714,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,Z7004,Z2230,Z2230⟩,Z3224⟩,⟨⟨Z244,(R (R Z5004 u76 76) u103 103),Z244,Z244⟩,⟨Z1334,(R Z5844 u106 106),Z1334,Z1334⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7224 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3495⟩,⟨⟨(R Z506 u76 76),(R (R Z5165 u103 103) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z7841 u116 116),Z2753,Z2753⟩,Z3817⟩,⟨⟨(R u79 Z750 79),(R Z5457 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1938 40),Z6751,(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R Z3012 u106 106),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4919 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1159 88),Z5751,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2255 48),Z7044,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z294 u86 86),(R Z5024 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 Z1400 28),Z5968,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2531 113),(R Z7280 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3594⟩,⟨⟨Z580,(R (R Z5333 u86 86) u106 106),Z580,Z580⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6584,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R Z2802 u86 86),Z3879⟩,⟨⟨(R u79 Z792 79),Z5533,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1983 40),(R Z6790 u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u127 Z3063 127),(R Z4790 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4953 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z5786,Z1235,Z1235⟩,⟨(R Z2319 u47 47),(R Z7149 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3316 u112 112)⟩,⟨⟨(R Z374 u24 24),(R Z5044 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1470 u30 30),Z6088,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7385 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3665⟩,⟨⟨(R u79 Z660 79),(R Z5371 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1825 40),Z6676,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u88 Z2889 88),(R Z4066 u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z5565 u103 103),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2083,(R Z6875 u116 116),Z2083,Z2083⟩,(R u63 Z3125 63),Z4824⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4978 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u28 Z1292 28),Z5814,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u48 Z2352 48),Z7179,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3397⟩,⟨⟨(R u65 Z446 65),Z5100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1536 94),Z6170,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u20 Z2667 20),(R Z7624 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3756⟩,⟨⟨Z715,(R (R Z5396 u86 86) u103 103),Z715,Z715⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,Z2965,(R Z4522 u103 103)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z5606,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2142,Z6909,Z2142,Z2142⟩,Z3194,(R Z4868 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4901,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,Z5722,Z1083,Z1083⟩,⟨Z2240,Z7012,Z2240,Z2240⟩,(R u127 Z3248 127)⟩,⟨⟨Z261,(R Z5009 u76 76),Z261,Z261⟩,⟨Z1382,(R Z5851 u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3525⟩,⟨⟨(R Z510 u106 106),(R Z5171 u103 103),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6288,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2774,(R Z7846 u116 116),Z2774,Z2774⟩,Z3830⟩,⟨⟨(R u79 Z755 79),(R Z5491 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u98 Z1955 98),Z6759,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3016 u106 106),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4939 u76 76) u86 86),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1168,Z5759,Z1168,Z1168⟩,⟨(R u48 Z2261 48),Z7049,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5029 u76 76) u103 103) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u28 Z1404 28),Z6012,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2538 113),(R Z7284 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R Z5339 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,Z6600,Z1786,Z1786⟩,Z2806,Z3886⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2034 40),Z6851,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u28 Z3086 28),(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4964 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1264,(R Z5793 u103 103),Z1264,Z1264⟩,⟨Z2339,(R Z7160 u116 116),Z2339,Z2339⟩,Z3320⟩,⟨⟨(R u88 Z391 88),(R Z5049 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1480 94),Z6104,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2598 49),(R Z7395 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3691⟩,⟨⟨Z682,(R (R Z5375 u86 86) u106 106),Z682,Z682⟩,⟨(R u40 Z1837 40),(R Z6692 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u49 Z2920 49),(R (R Z4090 u76 76) u103 103)⟩,⟨⟨Z960,(R Z5571 u106 106),Z960,Z960⟩,⟨Z2107,Z6879,Z2107,Z2107⟩,(R u63 Z3140 63),Z4849⟩⟩,⟨⟨⟨Z194,(R (R Z4983 u76 76) u103 103),Z194,Z194⟩,⟨(R u28 Z1302 28),(R (R Z5821 u103 103) u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u48 Z2360 48),(R Z7185 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3420⟩,⟨⟨(R u65 Z452 65),Z5136,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1545 94),Z6200,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2707 49),(R Z7784 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3761⟩,⟨⟨(R u15 Z726 15),(R (R Z5401 u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1918 u97 97) u103 103),Z6730,(R (R Z1918 u97 97) u103 103),(R (R Z1918 u97 97) u103 103)⟩,Z2978,Z4610⟩,⟨⟨(R u20 Z986 20),Z5615,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2149,(R Z6914 u116 116),Z2149,Z2149⟩,(R Z3203 u30 30),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4906 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5730 u103 103),Z1129,Z1129⟩,⟨Z2246,Z7029,Z2246,Z2246⟩,(R u127 Z3252 127)⟩,⟨⟨Z270,(R (R Z5014 u76 76) u106 106),Z270,Z270⟩,⟨(R Z1390 u92 92),Z5862,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z7264,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3538⟩,⟨⟨(R u15 Z519 15),(R Z5177 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u98 Z1750 98),(R Z6340 u116 116),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2782,Z3847⟩,⟨⟨(R u15 Z761 15),Z5510,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1959,Z6763,Z1959,Z1959⟩,(R u127 Z3045 127),(R Z4760 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1217 88),(R Z5765 u103 103),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7065 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5034 u76 76) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6028,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u49 Z2543 49),Z7288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨(R u79 Z645 79),(R Z5349 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1800,(R Z6620 u116 116),Z1800,Z1800⟩,(R u127 Z2837 127),(R Z4018 u103 103)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5552 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2040 40),(R Z6860 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3109,Z4814⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4969 u76 76),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1282,(R Z5797 u106 106),Z1282,Z1282⟩,⟨Z2343,(R Z7164 u116 116),Z2343,Z2343⟩,Z3326⟩,⟨⟨Z406,(R Z5056 u76 76),Z406,Z406⟩,⟨Z1490,Z6136,Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z7467,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨(R Z696 u30 30),(R (R Z5383 u86 86) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u98 Z1859 98),(R Z6708 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 Z2943 113),Z4318⟩,⟨⟨(R Z965 u84 84),Z5580,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6883,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3154 127),Z4856⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4989 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1319 94),(R Z5831 u103 103),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u48 Z2364 48),Z7194,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨Z471,Z5152,Z471,Z471⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6220,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2732 113),Z7810,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3767⟩,⟨⟨(R u79 Z742 79),(R Z5410 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1923 u97 97) u103 103),Z6742,(R (R Z1923 u97 97) u103 103),(R (R Z1923 u97 97) u103 103)⟩,Z2990,(R Z4650 u106 106)⟩,⟨⟨Z1025,(R Z5632 u106 106),Z1025,Z1025⟩,⟨Z2189,Z6923,Z2189,Z2189⟩,(R u94 Z3212 94),(R Z4878 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4884 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R Z5685 u103 103),Z1065,Z1065⟩,⟨Z2217,Z6942,Z2217,Z2217⟩,(R u94 Z3221 94)⟩,⟨⟨(R u65 Z237 65),(R Z5000 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1331 94),(R Z5840 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2384,Z7219,Z2384,Z2384⟩,Z3488⟩,⟨⟨Z480,Z5160,Z480,Z480⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6236,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z7836,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩,⟨⟨(R u79 Z747 79),(R Z5424 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,Z6747,Z1932,Z1932⟩,Z3004,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4914 u76 76) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z5736 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2252,(R Z7035 u116 116),Z2252,Z2252⟩,(R u127 Z3258 127)⟩,⟨⟨Z284,(R (R Z5021 u76 76) u103 103),Z284,Z284⟩,⟨(R u28 Z1397 28),Z5956,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u113 Z2527 113),Z7271,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3560⟩,⟨⟨(R u79 Z557 79),Z5192,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z6448,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,Z2796,Z3873⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5519,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1970,Z6777,Z1970,Z1970⟩,(R u127 Z3057 127),(R Z4785 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4950 u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5772 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2301,Z7140,Z2301,Z2301⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5040 u76 76) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1413 28),Z6072,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2572 113),(R Z7304 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3651⟩,⟨⟨(R u79 Z657 79),(R (R Z5366 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6664 u116 116),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2859,Z4046⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5561 u103 103),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6872,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,(R (R Z3122 u92 92) u116 116),Z4820⟩⟩,⟨⟨⟨Z174,(R Z4974 u76 76),Z174,Z174⟩,⟨Z1288,Z5805,Z1288,Z1288⟩,⟨(R u48 Z2349 48),(R Z7170 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3378⟩,⟨⟨(R u65 Z437 65),(R Z5085 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1530 94),(R Z6160 u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u20 Z2656 20),Z7485,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3735⟩,⟨⟨(R u94 Z709 94),(R (R Z5392 u86 86) u103 103),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1891,Z6716,Z1891,Z1891⟩,(R u113 Z2955 113),Z4446⟩,⟨⟨(R u20 Z973 20),(R Z5600 u103 103),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2137,Z6901,Z2137,Z2137⟩,(R u127 Z3166 127),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),Z5715,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2236,(R Z7006 u116 116),Z2236,Z2236⟩,(R u63 Z3232 63)⟩,⟨⟨Z247,(R (R Z5005 u76 76) u106 106),Z247,Z247⟩,⟨(R Z1338 u92 92),(R Z5845 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7226,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3496⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5166 u103 103),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1606,Z6276,Z1606,Z1606⟩,⟨Z2762,Z7842,Z2762,Z2762⟩,Z3823⟩,⟨⟨(R u79 Z751 79),(R Z5466 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1939 40),Z6755,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3013,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4920 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),(R Z5753 u103 103),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2258,Z7045,Z2258,Z2258⟩,(R u127 Z3263 127)⟩,⟨⟨Z295,(R Z5026 u76 76),Z295,Z295⟩,⟨(R u28 Z1401 28),Z5996,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2533 113),Z7281,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3595⟩,⟨⟨(R u28 Z581 28),(R Z5335 u86 86),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,(R Z2803 u86 86),Z3880⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5536,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1984 40),Z6791,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3071,(R (R Z4791 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4954 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1259,Z5787,Z1259,Z1259⟩,⟨Z2326,Z7150,Z2326,Z2326⟩,Z3317⟩,⟨⟨(R u88 Z382 88),(R Z5045 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1471 u30 30),(R Z6092 u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2576 113),(R Z7389 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3668⟩,⟨⟨Z669,(R Z5372 u86 86),Z669,Z669⟩,⟨Z1826,(R Z6680 u116 116),Z1826,Z1826⟩,(R u88 Z2900 88),(R Z4070 u76 76)⟩,⟨⟨(R Z915 u86 86),(R Z5567 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2084,Z6876,Z2084,Z2084⟩,(R u63 Z3127 63),Z4825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4980 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1296,(R (R Z5817 u103 103) u106 106),Z1296,Z1296⟩,⟨Z2355,Z7180,Z2355,Z2355⟩,Z3412⟩,⟨⟨(R u65 Z447 65),Z5112,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1538 94),Z6172,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2668,Z7625,Z2668,Z2668⟩,Z3758⟩,⟨⟨(R u94 Z716 94),(R (R Z5397 u86 86) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1905,Z6727,Z1905,Z1905⟩,Z2968,Z4530⟩,⟨⟨(R u20 Z980 20),Z5607,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2143,Z6911,Z2143,Z2143⟩,(R Z3199 u30 30),(R Z4869 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4902,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1086,Z5723,Z1086,Z1086⟩,⟨Z2241,(R Z7013 u116 116),Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨Z263,(R Z5010 u76 76),Z263,Z263⟩,⟨Z1387,(R Z5852 u106 106),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7261,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3528⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5173 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2776,(R Z7849 u116 116),Z2776,Z2776⟩,Z3831⟩,⟨⟨(R u79 Z757 79),(R Z5492 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u98 Z1956 98),Z6760,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R Z3017 u106 106),(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4940 u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,(R (R Z5761 u103 103) u106 106),Z1174,Z1174⟩,⟨Z2276,(R Z7050 u116 116),Z2276,Z2276⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z299 u86 86),(R (R Z5030 u76 76) u103 103),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z6016,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7285,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3618⟩,⟨⟨(R u15 Z622 15),(R Z5341 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,Z6608,Z1788,Z1788⟩,(R u63 Z2815 63),Z4002⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6853 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R u28 Z3087 28),Z4804⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4966 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1265,(R Z5794 u103 103),Z1265,Z1265⟩,⟨Z2340,Z7161,Z2340,Z2340⟩,Z3321⟩,⟨⟨(R u88 Z393 88),(R Z5050 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1481 94),Z6108,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2607 49),(R Z7396 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3697⟩,⟨⟨Z689,(R Z5379 u86 86),Z689,Z689⟩,⟨(R u98 Z1846 98),Z6696,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u49 Z2921 49),(R Z4114 u76 76)⟩,⟨⟨Z961,Z5574,Z961,Z961⟩,⟨Z2108,Z6880,Z2108,Z2108⟩,(R u127 Z3151 127),Z4850⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4984 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1303 28),(R (R Z5822 u103 103) u106 106),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u48 Z2361 48),Z7186,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩,⟨⟨Z455,(R Z5141 u106 106),Z455,Z455⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6204,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2719 49),(R Z7788 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u15 Z732 15),(R (R Z5402 u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1919 u97 97) u103 103),Z6731,(R (R Z1919 u97 97) u103 103),(R (R Z1919 u97 97) u103 103)⟩,Z2981,(R (R Z4621 u103 103) u106 106)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z5623,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2152,Z6915,Z2152,Z2152⟩,Z3208,Z4875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4907 u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1141,(R Z5731 u103 103),Z1141,Z1141⟩,⟨(R u48 Z2247 48),(R Z7031 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 Z3253 127)⟩,⟨⟨Z272,(R Z5015 u76 76),Z272,Z272⟩,⟨(R Z1392 u92 92),Z5866,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7267,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3539⟩,⟨⟨(R u79 Z550 79),Z5178,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u98 Z1751 98),Z6344,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2787,Z3854⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5511,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1960,Z6764,Z1960,Z1960⟩,(R u127 Z3049 127),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1218 88),(R Z5766 u103 103),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7074,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5035 u76 76) u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6032,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u49 Z2545 49),Z7289,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3644⟩,⟨⟨(R u79 Z646 79),(R Z5350 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6624,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u127 Z2841 127),(R Z4022 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5554,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6861,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,(R Z3118 u116 116),Z4816⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4970 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1283,(R Z5799 u106 106),Z1283,Z1283⟩,⟨Z2344,Z7165,Z2344,Z2344⟩,Z3327⟩,⟨⟨(R u1 Z414 1),(R Z5074 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z6140,Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z7476 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3706⟩,⟨⟨(R Z697 u30 30),(R Z5385 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6712,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u113 Z2946 113),Z4362⟩,⟨⟨(R Z966 u84 84),Z5584,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6884,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3162 127),Z4857⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4990 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1320 94),(R Z5835 u103 103),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2366,Z7196,Z2366,Z2366⟩,Z3456⟩,⟨⟨Z472,Z5154,Z472,Z472⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z6222 u116 116),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2733 113),(R Z7812 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3771⟩,⟨⟨(R u79 Z743 79),(R Z5411 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,Z2992,(R Z4666 u106 106)⟩,⟨⟨Z1046,Z5650,Z1046,Z1046⟩,⟨Z2191,(R Z6929 u116 116),Z2191,Z2191⟩,Z3214,(R Z4880 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21066 ok21066)
